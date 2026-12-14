#!/usr/bin/env python3
"""
Plan & Peso - To-Do List & Personal Budget Tracker
===================================================
A complete web app in ONE Python file. Python builds every page, draws the
charts (as SVG) and handles every form and button. The page has no JavaScript.
Only the Python standard library is used, so there is nothing to pip install.

Run on your computer:
    python app.py
    -> opens http://localhost:8000 in your browser

Deploy on Vercel:
    Push this folder to GitHub, then import it on vercel.com.
    vercel.json tells Vercel to run this file. Vercel calls the `app` function below.

Where the data is kept:
    * On your computer: planpeso_data.json next to this file.
    * On Vercel: /tmp, which Vercel clears now and then (demo mode).
      To keep data for good, add the Upstash Redis integration on Vercel.
      It sets KV_REST_API_URL and KV_REST_API_TOKEN, and the app uses them.

Optional environment variables:
    PORT, USER_NAME, USER_TAGLINE, TZ_OFFSET_HOURS (default 8 = Philippine time),
    DATA_FILE, NO_BROWSER
"""

import calendar
import json
import math
import os
import re
import threading
import traceback
import urllib.request
import webbrowser
from datetime import date, datetime, timedelta, timezone
from html import escape
from http.cookies import SimpleCookie
from socketserver import ThreadingMixIn
from urllib.parse import parse_qs, quote, unquote, urlencode, urlparse
from wsgiref.simple_server import WSGIRequestHandler, WSGIServer, make_server

# ============================================================================
# 1. Settings
# ============================================================================
APP_NAME = "Plan & Peso"
USER_NAME = os.environ.get("USER_NAME", "Trishia")
USER_TAGLINE = os.environ.get("USER_TAGLINE", "3rd-year IT student · small business owner")
TZ = timezone(timedelta(hours=float(os.environ.get("TZ_OFFSET_HOURS", "8"))))
HERE = os.path.dirname(os.path.abspath(__file__))

ON_VERCEL = bool(os.environ.get("VERCEL"))
KV_URL = os.environ.get("KV_REST_API_URL") or os.environ.get("UPSTASH_REDIS_REST_URL")
KV_TOKEN = os.environ.get("KV_REST_API_TOKEN") or os.environ.get("UPSTASH_REDIS_REST_TOKEN")
KV_KEY = "planpeso:data"
DATA_FILE = os.environ.get("DATA_FILE") or (
    "/tmp/planpeso_data.json" if ON_VERCEL else os.path.join(HERE, "planpeso_data.json"))

EXPENSE_CATS = ["Food", "Transport", "School", "Business", "Gym", "Books", "Art supplies",
                "Hojicha & cafés", "Shopping", "Beauty & self-care", "Others"]
INCOME_CATS = ["Allowance", "Shop sales", "Other income"]
TASK_CATS = ["School", "Business", "Gym", "Reading", "Painting", "Hojicha",
             "Self-care", "Shopping", "Personal"]
PRIORITIES = ["High", "Medium", "Low"]
WISH_CATS = ["Shopping", "Beauty & self-care"]
DEFAULT_BUDGETS = {"Food": 2600, "Transport": 900, "School": 1100, "Business": 1800,
                   "Gym": 1300, "Books": 500, "Art supplies": 700, "Hojicha & cafés": 800,
                   "Shopping": 800, "Beauty & self-care": 800, "Others": 200}

# Colour of each spending category in the charts
CAT_COLOR = {"Food": "#D4913F", "Transport": "#4F7C96", "School": "#5C64AB", "Business": "#8A5A36",
             "Gym": "#5E7D4E", "Books": "#A35A7E", "Art supplies": "#C4664B",
             "Hojicha & cafés": "#A07A52", "Shopping": "#7F5CA8", "Beauty & self-care": "#C9577A",
             "Others": "#90867B"}
# Background and text colour of the small category labels
CHIP = {
    "School": ("#E7EAF6", "#34416E"), "Business": ("#F6E7D8", "#6E4220"), "Gym": ("#E2ECDF", "#3A5836"),
    "Reading": ("#F2E4EC", "#6E3656"), "Painting": ("#F7E2DC", "#82372A"), "Hojicha": ("#EFE3D6", "#6E4A2E"),
    "Personal": ("#ECE7E1", "#4F463E"), "Food": ("#F6EBD5", "#6B4E14"), "Transport": ("#E3ECF1", "#2F5266"),
    "Books": ("#F2E4EC", "#6E3656"), "Art supplies": ("#F7E2DC", "#82372A"),
    "Hojicha & cafés": ("#EFE3D6", "#6E4A2E"), "Others": ("#ECE7E1", "#4F463E"),
    "Shopping": ("#EDE4F2", "#56366E"), "Beauty & self-care": ("#F8E1E6", "#8A2D47"),
    "Self-care": ("#F8E1E6", "#8A2D47"),
}
PRI_COLOR = {"High": "#C4552C", "Medium": "#D39B36", "Low": "#A6988A"}

LOCK = threading.Lock()


class BadRequest(Exception):
    """Raised when the user sends something we can't save. The message is shown to them."""


# ============================================================================
# 2. Small helpers
# ============================================================================
def now():
    return datetime.now(TZ)


def today():
    return now().date()


def fmt_day(iso):
    if not iso:
        return "No date"
    d = date.fromisoformat(iso)
    return f"{d.strftime('%b')} {d.day}"


def money(value, field="Amount"):
    if str(value or "").strip() == "":
        raise BadRequest("Enter an amount greater than ₱0.")
    try:
        v = round(float(value), 2)
    except (TypeError, ValueError):
        raise BadRequest(f"{field} must be a number.")
    if v != v or v <= 0:  # v != v is True only for NaN
        raise BadRequest("Enter an amount greater than ₱0.")
    if v > 100_000_000:
        raise BadRequest(f"{field} is too large.")
    return v


def text(value, message, max_len=120, required=True):
    v = " ".join(str(value or "").split())
    if required and not v:
        raise BadRequest(message)
    return v[:max_len]


def iso_date(value, allow_empty=False):
    v = str(value or "").strip()
    if not v and allow_empty:
        return ""
    try:
        return date.fromisoformat(v).isoformat()
    except ValueError:
        raise BadRequest("Pick a valid date.")


def choice(value, options, field):
    if value not in options:
        raise BadRequest(f"Pick a valid {field}.")
    return value


# ============================================================================
# 3. Storage: all data is one JSON document
# ============================================================================
def kv(command):
    """Send one command to Upstash Redis over its REST API (used on Vercel)."""
    req = urllib.request.Request(
        KV_URL, data=json.dumps(command).encode("utf-8"), method="POST",
        headers={"Authorization": f"Bearer {KV_TOKEN}", "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=10) as res:
        return json.loads(res.read().decode("utf-8")).get("result")


def storage_mode():
    if KV_URL and KV_TOKEN:
        return "cloud"
    return "demo" if ON_VERCEL else "file"


def load():
    raw = None
    if storage_mode() == "cloud":
        raw = kv(["GET", KV_KEY])
    elif os.path.exists(DATA_FILE):
        with open(DATA_FILE, encoding="utf-8") as f:
            raw = f.read()
    data = None
    if raw:
        try:
            data = json.loads(raw)
        except ValueError:
            data = None
    if not isinstance(data, dict) or "tasks" not in data:
        data = seed_data()
        save(data)
    for cat, amount in DEFAULT_BUDGETS.items():
        data["budgets"].setdefault(cat, amount)
    return data


def save(data):
    raw = json.dumps(data, ensure_ascii=False)
    if storage_mode() == "cloud":
        kv(["SET", KV_KEY, raw])
        return
    folder = os.path.dirname(DATA_FILE)
    if folder:
        os.makedirs(folder, exist_ok=True)
    tmp = DATA_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(raw)
    os.replace(tmp, DATA_FILE)


def change(action):
    """Load the data, let `action` change it, then save. Returns what `action` returns."""
    with LOCK:
        data = load()
        result = action(data)
        save(data)
        return result


def add_item(data, collection, item):
    item["id"] = data["next_id"]
    data["next_id"] += 1
    data[collection].append(item)
    return item


def find_item(data, collection, item_id):
    for item in data[collection]:
        if item["id"] == item_id:
            return item
    raise BadRequest("That item no longer exists.")


def seed_data():
    """Sample data so the app isn't empty the first time it opens."""
    t = today()

    def d(n):
        return (t + timedelta(days=n)).isoformat()

    data = {"next_id": 1, "tasks": [], "txns": [], "budgets": dict(DEFAULT_BUDGETS),
            "habits": [], "wishes": [], "spots": []}
    for title, due, pri, cat, done in [
            ("Finish capstone proposal draft", 2, "High", "School", False),
            ("Fix login bug in Web Dev project", 1, "High", "School", False),
            ("Pack and ship today's orders", 0, "High", "Business", False),
            ("Post new products on the shop page", 1, "Medium", "Business", False),
            ("Leg day at the gym", 0, "Medium", "Gym", True),
            ("Read 30 pages before bed", 0, "Low", "Reading", False),
            ("Review for Networking quiz", -1, "Medium", "School", False),
            ("Finish watercolor sketch", 5, "Low", "Painting", False),
            ("Try a new hojicha spot this weekend", 6, "Low", "Hojicha", False),
            ("Restock packaging supplies", -1, "Medium", "Business", True),
            ("Skincare and face mask night", 0, "Low", "Self-care", False)]:
        add_item(data, "tasks", {"title": title, "due": d(due), "priority": pri, "cat": cat, "done": done})
    for desc, amount, kind, cat, day in [
            ("Monthly allowance", 7000, "income", "Allowance", -6),
            ("Gym membership", 1200, "expense", "Gym", -6),
            ("Groceries & baon", 950, "expense", "Food", -5),
            ("Jeep & LRT fare", 380, "expense", "Transport", -4),
            ("Packaging & shipping supplies", 1150, "expense", "Business", -4),
            ("Capstone printing", 450, "expense", "School", -3),
            ("Lip tint & sunscreen", 459, "expense", "Beauty & self-care", -3),
            ("New paperback novel", 420, "expense", "Books", -2),
            ("Watercolor paper & brushes", 560, "expense", "Art supplies", -2),
            ("Shop sales this week", 2600, "income", "Shop sales", -1),
            ("Hojicha latte at a new café", 185, "expense", "Hojicha & cafés", -1),
            ("Lunch with blockmates", 220, "expense", "Food", 0)]:
        add_item(data, "txns", {"desc": desc, "amount": amount, "type": kind, "cat": cat, "date": d(day)})
    for name, goal, days in [("Gym", 4, [-6, -4, -2, 0]), ("Reading", 5, [-6, -5, -3, -1]),
                             ("Painting", 2, [-5]), ("Skincare", 7, [-6, -5, -4, -2, -1, 0])]:
        add_item(data, "habits", {"name": name, "goal": goal, "log": [d(n) for n in days]})
    for name, price, cat, got in [("Cushion foundation", 499, "Beauty & self-care", False),
                                  ("Lip & cheek tint", 289, "Beauty & self-care", False),
                                  ("Wide-leg linen pants", 599, "Shopping", False),
                                  ("Tote bag for school", 450, "Shopping", True)]:
        add_item(data, "wishes", {"name": name, "price": price, "cat": cat, "got": got})
    for name, area, note, tried in [("The café near campus", "Near school", "Hojicha latte, less sweet", True),
                                    ("Japanese tea house", "Downtown", "Hojicha affogato", False),
                                    ("Weekend pop-up tea bar", "Weekend market", "Hojicha soft serve", False)]:
        add_item(data, "spots", {"name": name, "area": area, "note": note, "tried": tried})
    return data


# ============================================================================
# 4. Calculations: everything the pages show is worked out here
# ============================================================================
def build_state(data):
    t = today()
    t_iso = t.isoformat()
    month = t_iso[:7]
    hour = now().hour

    # --- Tasks --------------------------------------------------------------
    tasks = [dict(x) for x in data["tasks"]]
    for task in tasks:
        task["late"] = (not task["done"]) and bool(task["due"]) and task["due"] < t_iso
        if task["due"] == t_iso:
            task["due_label"] = "Due today"
        elif task["late"]:
            days = (t - date.fromisoformat(task["due"])).days
            task["due_label"] = f"Overdue · {days} day{'s' if days > 1 else ''}"
        elif task["due"]:
            days = (date.fromisoformat(task["due"]) - t).days
            task["due_label"] = "Due tomorrow" if days == 1 else f"Due {fmt_day(task['due'])}"
        else:
            task["due_label"] = "No due date"
    pri_rank = {p: i for i, p in enumerate(PRIORITIES)}
    tasks.sort(key=lambda x: (x["done"], x["due"] or "9999-99-99", pri_rank.get(x["priority"], 9), x["id"]))
    done_count = sum(1 for x in tasks if x["done"])

    # --- Money --------------------------------------------------------------
    txns = sorted((dict(x) for x in data["txns"]), key=lambda x: (x["date"], x["id"]), reverse=True)
    for x in txns:
        x["date_label"] = fmt_day(x["date"])
    income = sum(x["amount"] for x in txns if x["type"] == "income")
    expense = sum(x["amount"] for x in txns if x["type"] == "expense")
    month_income = sum(x["amount"] for x in txns if x["type"] == "income" and x["date"].startswith(month))

    budgets = data["budgets"]
    spent_by = {c: 0.0 for c in EXPENSE_CATS}
    for x in txns:
        if x["type"] == "expense" and x["date"].startswith(month):
            spent_by[x["cat"]] = spent_by.get(x["cat"], 0) + x["amount"]
    month_expense = sum(spent_by.values())
    budget_total = sum(budgets.get(c, 0) for c in EXPENSE_CATS)
    left = budget_total - month_expense
    ratio_all = month_expense / budget_total if budget_total else 0
    days_left = calendar.monthrange(t.year, t.month)[1] - t.day + 1  # today counts

    cat_rows = []
    for c in EXPENSE_CATS:
        spent, limit = spent_by.get(c, 0), budgets.get(c, 0)
        ratio = spent / limit if limit else (2 if spent > 0 else 0)
        cat_rows.append({
            "name": c, "spent": spent, "limit": limit, "over": spent > limit, "ratio": ratio,
            "pct": min(100, round(ratio * 100)),
            "pct_label": f"{round(ratio * 100)}% used" if limit else "No limit",
            "color": CAT_COLOR.get(c, "#90867B"),
        })

    # Spending for each of the last 7 days (for the bar chart)
    week_spend = []
    for i in range(6, -1, -1):
        d = (t - timedelta(days=i)).isoformat()
        amount = sum(x["amount"] for x in txns if x["type"] == "expense" and x["date"] == d)
        week_spend.append({"iso": d, "label": date.fromisoformat(d).strftime("%a"),
                           "amount": amount, "today": i == 0})

    # --- Habits (last 7 days ending today) ---------------------------------
    week = []
    for i in range(6, -1, -1):
        d = t - timedelta(days=i)
        week.append({"iso": d.isoformat(), "letter": d.strftime("%a"), "num": d.day,
                     "full": f"{d.strftime('%A, %B')} {d.day}", "today": i == 0})
    habits = []
    habit_done = habit_goal = 0
    for h in data["habits"]:
        logged = set(h["log"])
        on = [w["iso"] in logged for w in week]
        count = sum(on)
        habit_done += min(count, h["goal"])
        habit_goal += h["goal"]
        streak = 0
        d = t if t_iso in logged else t - timedelta(days=1)
        while d.isoformat() in logged:
            streak += 1
            d -= timedelta(days=1)
        habits.append({**h, "days": on, "count": count, "met": count >= h["goal"], "streak": streak})

    # --- Me time ------------------------------------------------------------
    wishes = sorted((dict(w) for w in data["wishes"]), key=lambda w: (w["got"], w["id"]))
    spots = sorted((dict(s) for s in data["spots"]), key=lambda s: (s["tried"], s["id"]))
    wish_total = sum(w["price"] for w in wishes if not w["got"])
    shop_left = sum(budgets.get(c, 0) - spent_by.get(c, 0) for c in WISH_CATS)
    hojicha_left = budgets.get("Hojicha & cafés", 0) - spent_by.get("Hojicha & cafés", 0)

    return {
        "user": USER_NAME, "tagline": USER_TAGLINE, "today": t_iso,
        "today_long": f"{t.strftime('%A, %B')} {t.day}, {t.year}",
        "month_label": t.strftime("%B %Y"),
        "greeting": "Good morning" if hour < 12 else "Good afternoon" if hour < 18 else "Good evening",
        "tasks": tasks, "txns": txns, "budgets": budgets, "habits": habits, "week": week,
        "wishes": wishes, "spots": spots, "week_spend": week_spend,
        "summary": {
            "task_count": len(tasks), "done_count": done_count,
            "task_pct": round(done_count / len(tasks) * 100) if tasks else 0,
            "due_today": sum(1 for x in tasks if not x["done"] and x["due"] == t_iso),
            "overdue": sum(1 for x in tasks if x["late"]),
            "income": income, "expense": expense, "balance": income - expense,
            "month_income": month_income, "month_expense": month_expense,
            "budget_total": budget_total, "left": left,
            "spent_pct": round(ratio_all * 100), "spent_bar": min(100, round(ratio_all * 100)),
            "days_left": days_left, "per_day": left / days_left if days_left > 0 else left,
            "cat_rows": cat_rows,
            "habit_done": habit_done, "habit_goal": habit_goal,
            "habit_pct": round(habit_done / habit_goal * 100) if habit_goal else 0,
            "wish_total": wish_total, "shop_left": shop_left, "hojicha_left": hojicha_left,
        },
    }


# ============================================================================
# 5. Actions: one function per form or button. Each returns the message shown.
# ============================================================================
def add_task(data, b):
    add_item(data, "tasks", {
        "title": text(b.get("title"), "Type a task name first."),
        "due": iso_date(b.get("due"), allow_empty=True),
        "priority": choice(b.get("priority"), PRIORITIES, "priority"),
        "cat": choice(b.get("cat"), TASK_CATS, "category"),
        "done": False})
    return "Task added"


def clear_done(data, b):
    before = len(data["tasks"])
    data["tasks"] = [x for x in data["tasks"] if not x["done"]]
    n = before - len(data["tasks"])
    return f"Removed {n} completed task{'s' if n != 1 else ''}" if n else "No completed tasks to clear"


def add_txn(data, b):
    kind = choice(b.get("type"), ["income", "expense"], "type")
    add_item(data, "txns", {
        "desc": text(b.get("desc"), "Add a short description."),
        "amount": money(b.get("amount")), "type": kind,
        "cat": choice(b.get("cat"), INCOME_CATS if kind == "income" else EXPENSE_CATS, "category"),
        "date": iso_date(b.get("date") or today().isoformat())})
    return "Income added" if kind == "income" else "Expense added"


def set_budget(data, b):
    cat = choice(b.get("cat"), EXPENSE_CATS, "category")
    raw = str(b.get("amount", "")).strip()
    try:
        data["budgets"][cat] = max(0.0, round(float(raw), 2)) if raw else 0.0
    except ValueError:
        raise BadRequest("Budget must be a number.")
    return f"{cat} limit saved"


def add_habit(data, b):
    try:
        goal = min(7, max(1, int(b.get("goal", 3))))
    except (TypeError, ValueError):
        goal = 3
    add_item(data, "habits", {"name": text(b.get("name"), "Name the habit first.", 40), "goal": goal, "log": []})
    return "Habit added"


def add_wish(data, b):
    name = text(b.get("name"), "What do you want to buy?")
    try:
        price = money(b.get("price"), "Price")
    except BadRequest:
        raise BadRequest("Add the price in pesos.")
    add_item(data, "wishes", {"name": name, "price": price,
                              "cat": choice(b.get("cat"), WISH_CATS, "type"), "got": False})
    return "Added to wishlist"


def add_spot(data, b):
    add_item(data, "spots", {"name": text(b.get("name"), "Add the name of the spot."),
                             "area": text(b.get("area"), "", 60, required=False),
                             "note": text(b.get("note"), "", 80, required=False), "tried": False})
    return "Spot added"


def reset_data(data, b):
    fresh = seed_data()
    data.clear()
    data.update(fresh)
    return "Sample data restored"


def toggle_item(data, table, item_id, b):
    item = find_item(data, table, item_id)
    if table == "habits":
        day = iso_date(b.get("day"))
        if day > today().isoformat():
            raise BadRequest("You can't log a day in the future.")
        if day in item["log"]:
            item["log"].remove(day)
        else:
            item["log"].append(day)
        return ""
    field = {"tasks": "done", "wishes": "got", "spots": "tried"}[table]
    item[field] = not item[field]
    if table == "tasks" and item["done"]:
        return "Nice! Task done"
    return ""


def delete_item(data, table, item_id, b):
    item = find_item(data, table, item_id)
    data[table].remove(item)
    return {"tasks": "Task", "txns": "Transaction", "habits": "Habit",
            "wishes": "Wishlist item", "spots": "Spot"}[table] + " deleted"


# POST path -> (function, the form that shows its error)
FORM_ROUTES = {
    "/tasks/add": (add_task, "tasks"), "/tasks/clear-done": (clear_done, "tasks"),
    "/txns/add": (add_txn, "txns"), "/budgets/set": (set_budget, "budgets"),
    "/habits/add": (add_habit, "habits"), "/wishes/add": (add_wish, "wishes"),
    "/spots/add": (add_spot, "spots"), "/reset": (reset_data, "home"),
}
ITEM_ROUTE = re.compile(r"/(tasks|txns|habits|wishes|spots)/(\d+)/(toggle|delete)")


# ============================================================================
# 6. HTML building blocks
# ============================================================================
def e(value):
    """Escape text so it is safe inside HTML."""
    return escape("" if value is None else str(value), quote=True)


def peso(n):
    return ("−₱" if n < 0 else "₱") + f"{abs(n):,.2f}"


def peso_s(n):
    v = round(n)
    return ("−₱" if v < 0 else "₱") + f"{abs(v):,}"


def plural(n, word):
    return f"{n} {word}{'' if n == 1 else 's'}"


def svg(paths, size=18, stroke=1.8):
    return (f'<svg aria-hidden="true" width="{size}" height="{size}" viewBox="0 0 24 24" fill="none" '
            f'stroke="currentColor" stroke-width="{stroke}" stroke-linecap="round" '
            f'stroke-linejoin="round">{paths}</svg>')


ICONS = {
    "home": svg('<path d="M3 11l9-7 9 7"/><path d="M5 10v10h14V10"/>', 20),
    "tasks": svg('<rect x="4" y="4" width="16" height="16" rx="4"/><path d="M8.5 12l2.5 2.5L16 9.5"/>', 20),
    "money": svg('<rect x="3" y="6" width="18" height="13" rx="3"/><path d="M3 10h18"/><path d="M16 15h2"/>', 20),
    "budgets": svg('<path d="M12 3v9h9"/><circle cx="12" cy="12" r="9"/>', 20),
    "me": svg('<path d="M5 9h12v4a6 6 0 0 1-6 6v0a6 6 0 0 1-6-6V9z"/><path d="M17 10h1.5a2.5 2.5 0 0 1 0 5H17"/>'
              '<path d="M9 3c-1 1.5 1 2.5 0 4M13 3c-1 1.5 1 2.5 0 4"/>', 20),
    "plus": svg('<path d="M12 5v14M5 12h14"/>', 16, 2.4),
    "trash": svg('<path d="M4 7h16M10 11v6M14 11v6M6 7l1 13h10l1-13M9 7V4h6v3"/>'),
    "x": svg('<path d="M6 6l12 12M18 6L6 18"/>', 16, 2),
    "check": svg('<path d="M5 12.5l4.5 4.5L19 7.5"/>', 14, 3),
    "cup": svg('<path d="M5 9h12v4a6 6 0 0 1-6 6v0a6 6 0 0 1-6-6V9z"/><path d="M17 10h1.5a2.5 2.5 0 0 1 0 5H17"/>', 20),
    "leaf": svg('<path d="M5 19c0-8 5-13 14-14-1 9-6 14-14 14z"/><path d="M5 19l7-7"/>', 20),
    "up": svg('<path d="M12 19V5M6 11l6-6 6 6"/>', 16, 2.2),
    "down": svg('<path d="M12 5v14M6 13l6 6 6-6"/>', 16, 2.2),
    "search": svg('<circle cx="11" cy="11" r="7"/><path d="M20 20l-3.5-3.5"/>', 18),
    "flame": svg('<path d="M12 3c1 4 5 5 5 10a5 5 0 0 1-10 0c0-3 2-4 2-7 1.5 1 3 2 3-3z"/>', 14, 2),
    "arrow": svg('<path d="M5 12h14M13 6l6 6-6 6"/>', 16, 2),
    "refresh": svg('<path d="M20 11a8 8 0 1 0-2.3 5.7"/><path d="M20 4v7h-7"/>', 16, 2),
    "cloud": svg('<path d="M7 18a5 5 0 1 1 1-9.9A6 6 0 0 1 19.5 10 4 4 0 0 1 18 18H7z"/>', 16, 2),
}
VIEWS = [("home", "/", "Home"), ("tasks", "/tasks", "To-do"), ("money", "/money", "Money"),
         ("budgets", "/budgets", "Budgets"), ("me", "/me", "Me time")]


def chip(cat, label=None, big=False):
    bg, fg = CHIP.get(cat, ("#ECE7E1", "#4F463E"))
    return f'<span class="chip{" big" if big else ""}" style="background:{bg};color:{fg}">{e(label or cat)}</span>'


def bar(pct, color="var(--accent)", cls=""):
    return f'<div class="bar {cls}"><i style="width:{pct}%;background:{color}"></i></div>'


def bar_color(row):
    return "var(--red)" if row["over"] else "var(--amber)" if row["ratio"] >= 0.8 else row.get("color", "var(--accent)")


def ring(pct, color="var(--accent)", size=56, label=""):
    """A small round progress ring drawn as SVG."""
    r = 22
    c = 2 * math.pi * r
    filled = c * max(0, min(100, pct)) / 100
    return (f'<div class="ring" style="width:{size}px;height:{size}px">'
            f'<svg viewBox="0 0 56 56" aria-hidden="true"><circle cx="28" cy="28" r="{r}" class="ring-track"/>'
            f'<circle cx="28" cy="28" r="{r}" fill="none" stroke="{color}" stroke-width="6" stroke-linecap="round" '
            f'stroke-dasharray="{filled:.1f} {c:.1f}" transform="rotate(-90 28 28)"/></svg>'
            f'<span>{label or str(pct) + "%"}</span></div>')


def donut(rows, center_big, center_small, size=180):
    """Spending-by-category donut chart drawn as SVG."""
    r = 54
    c = 2 * math.pi * r
    total = sum(x["spent"] for x in rows)
    parts, offset = [], 0.0
    for x in rows:
        length = c * x["spent"] / total if total else 0
        gap = 1.2 if len(rows) > 1 else 0
        parts.append(
            f'<circle cx="70" cy="70" r="{r}" fill="none" stroke="{x["color"]}" stroke-width="20" '
            f'stroke-dasharray="{max(0, length - gap):.2f} {c:.2f}" stroke-dashoffset="{-offset:.2f}">'
            f'<title>{e(x["name"])}: {peso(x["spent"])}</title></circle>')
        offset += length
    return (f'<div class="donut" style="width:{size}px;height:{size}px">'
            f'<svg viewBox="0 0 140 140" role="img" aria-label="Spending by category">'
            f'<circle cx="70" cy="70" r="{r}" fill="none" class="ring-track" stroke-width="20"/>'
            f'<g transform="rotate(-90 70 70)">{"".join(parts)}</g></svg>'
            f'<div class="donut-mid"><b>{center_big}</b><span>{center_small}</span></div></div>')


def week_chart(days):
    """Bar chart of spending in the last 7 days, drawn as SVG."""
    top = max([d["amount"] for d in days] + [1])
    w, h, bar_w, gap = 308, 150, 30, 14
    bars = []
    for i, d in enumerate(days):
        x = 8 + i * (bar_w + gap)
        bh = 0 if d["amount"] <= 0 else max(4, round(d["amount"] / top * 100))
        y = 112 - bh
        cls = "wk-bar today" if d["today"] else "wk-bar"
        amount = peso_s(d["amount"]) if d["amount"] else ""
        bars.append(
            f'<g><title>{e(d["label"])}: {peso(d["amount"])}</title>'
            f'<rect x="{x}" y="12" width="{bar_w}" height="100" rx="9" class="wk-track"/>'
            f'<rect x="{x}" y="{y}" width="{bar_w}" height="{bh}" rx="9" class="{cls}"/>'
            f'<text x="{x + bar_w / 2}" y="132" class="wk-lbl">{e(d["label"])}</text>'
            f'<text x="{x + bar_w / 2}" y="147" class="wk-amt">{amount}</text></g>')
    return f'<svg class="week" viewBox="0 0 {w} {h}" role="img" aria-label="Spending in the last 7 days">{"".join(bars)}</svg>'


def page_url(path, current, **changes):
    """A link to a page with some query values changed."""
    params = {k: v for k, v in current.items() if k != "focus"}
    params.update(changes)
    params = {k: v for k, v in params.items() if v not in (None, "")}
    return path + ("?" + urlencode(params) if params else "")


def options(items, selected):
    return "".join(f'<option value="{e(o)}"{" selected" if o == selected else ""}>{e(o)}</option>' for o in items)


def next_field(nxt):
    return f'<input type="hidden" name="next" value="{e(nxt)}">'


def post_button(action, nxt, inner, cls="", label="", pressed=None, extra=""):
    """A button that sends a POST to Python (toggle, delete...)."""
    attrs = f' class="{cls}"' if cls else ""
    if label:
        attrs += f' aria-label="{e(label)}" title="{e(label)}"'
    if pressed is not None:
        attrs += f' aria-pressed="{"true" if pressed else "false"}"'
    return (f'<form method="post" action="{action}" class="inline">{next_field(nxt)}{extra}'
            f'<button type="submit"{attrs}>{inner}</button></form>')


def pills(path, q, key, items):
    cur = q.get(key, "all")
    out = []
    for value, label, n in items:
        current = ' aria-current="true"' if cur == value else ""
        out.append(f'<a class="pill" href="{e(page_url(path, q, **{key: value}))}"{current}>'
                   f'{label}<span class="count">{n}</span></a>')
    return f'<div class="pills" role="group">{"".join(out)}</div>'


def section(title, body, action="", cls="", sub=""):
    head_sub = f'<span class="muted small">{sub}</span>' if sub else ""
    return (f'<section class="card {cls}"><div class="sec-h"><div><h2>{title}</h2>{head_sub}</div>{action}</div>'
            f'{body}</section>')


def empty(message, icon="leaf"):
    return f'<div class="empty"><span class="empty-ic">{ICONS[icon]}</span><p>{message}</p></div>'


class FormCtx:
    """Brings back the error and the typed values of one form after a redirect."""

    def __init__(self, flash, name):
        mine = flash.get("form") == name
        self.error = flash.get("err", "") if mine else ""
        self.values = flash.get("vals", {}) if mine else {}

    def val(self, name, default=""):
        return e(self.values.get(name, default))

    def pick(self, name, default):
        return self.values.get(name, default)

    def err(self):
        return f'<p class="err" role="alert">{e(self.error)}</p>' if self.error else ""


def task_row(t, nxt, full):
    check = post_button(f'/tasks/{t["id"]}/toggle', nxt, f'<span class="box">{ICONS["check"]}</span>', "chk",
                        f'Mark “{t["title"]}” as {"not done" if t["done"] else "done"}', t["done"])
    pri = ""
    if full:
        pri = (f'<span class="pri"><span class="dot" style="background:{PRI_COLOR.get(t["priority"])}"></span>'
               f'{e(t["priority"])}</span>')
    delete = post_button(f'/tasks/{t["id"]}/delete', nxt, ICONS["trash"], "icon-btn",
                         f'Delete “{t["title"]}”') if full else ""
    due_cls = " late" if t["late"] else " soon" if t["due_label"] == "Due today" and not t["done"] else ""
    return (f'<div class="row task{" is-done" if t["done"] else ""}">{check}<div class="grow">'
            f'<div class="t">{e(t["title"])}</div>'
            f'<div class="meta">{chip(t["cat"])}{pri}<span class="due{due_cls}">{e(t["due_label"])}</span></div>'
            f'</div>{delete}</div>')


def txn_row(x, nxt, full):
    inc = x["type"] == "income"
    delete = post_button(f'/txns/{x["id"]}/delete', nxt, ICONS["trash"], "icon-btn",
                         f'Delete “{x["desc"]}”') if full else ""
    return (f'<div class="row tx"><div class="tx-ic {"in" if inc else "out"}">{ICONS["down" if inc else "up"]}</div>'
            f'<div class="grow"><div class="t">{e(x["desc"])}</div>'
            f'<div class="meta">{e(x["cat"])} · {e(x["date_label"])}</div></div>'
            f'<div class="amt {"pos" if inc else "neg"}">{"+" if inc else "−"}{peso(x["amount"])}</div>{delete}</div>')


def hojicha_text(n):
    return f"{peso_s(n)} left for hojicha this month" if n >= 0 else f"Hojicha budget over by {peso_s(-n)}"


def legend(rows):
    total = sum(r["spent"] for r in rows) or 1
    return "".join(
        f'<div class="lg"><span class="dot" style="background:{r["color"]}"></span>'
        f'<span class="grow">{e(r["name"])}</span><span class="muted">{round(r["spent"] / total * 100)}%</span>'
        f'<b>{peso_s(r["spent"])}</b></div>' for r in rows)


# ============================================================================
# 7. Pages: each function returns the HTML inside the main area
# ============================================================================
def page_home(st, q, flash, nxt):
    s = st["summary"]
    up = [t for t in st["tasks"] if not t["done"]][:5]
    spent_rows = sorted([r for r in s["cat_rows"] if r["spent"] > 0], key=lambda r: -r["spent"])
    next_spot = next((x for x in st["spots"] if not x["tried"]), None)

    bits = [f"<b>{plural(s['due_today'], 'task')}</b> due today"]
    if s["overdue"]:
        bits.append(f"<b class='warn'>{s['overdue']} overdue</b>")
    left_txt = (f"<b>{peso_s(s['left'])}</b> left to spend this month" if s["left"] >= 0
                else f"<b class='warn'>{peso_s(-s['left'])} over budget</b> this month")
    summary_line = ", ".join(bits) + " and " + left_txt + "."

    up_html = "".join(task_row(t, nxt, False) for t in up) or empty("All caught up. Time for a hojicha break.")
    if spent_rows:
        spend_html = (f'<div class="donut-wrap">{donut(spent_rows, peso_s(s["month_expense"]), "spent")}'
                      f'<div class="legend">{legend(spent_rows[:6])}</div></div>')
    else:
        spend_html = empty("No expenses yet this month.", "money")
    txn_html = "".join(txn_row(x, nxt, False) for x in st["txns"][:5]) or empty("No transactions yet.", "money")
    habit_html = "".join(
        f'<div class="habit-mini"><span class="t">{e(h["name"])}</span>'
        f'<div class="mini-dots" aria-hidden="true">{"".join("<i class=on></i>" if on else "<i></i>" for on in h["days"])}</div>'
        f'<span class="muted small nowrap">{h["count"]}/{h["goal"]}</span></div>' for h in st["habits"]) \
        or '<p class="muted">No habits yet.</p>'
    spot_html = ""
    if next_spot:
        where = " · ".join(v for v in (next_spot["area"], next_spot["note"]) if v)
        spot_html = (f'<a class="note" href="/me"><small>Next hojicha spot</small><b>{e(next_spot["name"])}</b>'
                     f'<span>{e(where)}</span><span class="note-foot">{hojicha_text(s["hojicha_left"])}</span></a>')
    week_total = sum(d["amount"] for d in st["week_spend"])
    budget_ring_color = "var(--red)" if s["left"] < 0 else "#E7C39C"

    return f"""
<section class="hero">
  <div class="hero-main">
    <p class="hero-date">{e(st["today_long"])}</p>
    <h1>{e(st["greeting"])}, <em>{e(st["user"])}</em></h1>
    <p class="hero-sum">{summary_line}</p>
    <div class="actions">
      <a class="btn light" href="/tasks?focus=1">{ICONS["plus"]}New task</a>
      <a class="btn glass" href="/money?type=expense&amp;focus=1">{ICONS["plus"]}Add expense</a>
    </div>
  </div>
  <div class="hero-side">
    {ring(s["spent_bar"], budget_ring_color, 112, f'{s["spent_pct"]}%<small>used</small>')}
    <div><span class="hero-k">Budget left</span><b class="hero-v">{peso_s(s["left"])}</b>
      <span class="hero-k">of {peso_s(s["budget_total"])} · {plural(s["days_left"], "day")} to go</span></div>
  </div>
</section>

<div class="stats">
  <a class="stat" href="/money"><span class="lbl">Balance</span><b class="big">{peso_s(s["balance"])}</b>
    <span class="sub"><span class="pos">+{peso_s(s["income"])}</span> · <span class="neg">−{peso_s(s["expense"])}</span></span></a>
  <a class="stat row-stat" href="/tasks">{ring(s["task_pct"], "var(--accent)")}<div><span class="lbl">Tasks done</span>
    <b class="big">{s["done_count"]}<small>/{s["task_count"]}</small></b></div></a>
  <a class="stat row-stat" href="/me">{ring(s["habit_pct"], "var(--matcha)")}<div><span class="lbl">Habits this week</span>
    <b class="big">{s["habit_done"]}<small>/{s["habit_goal"]}</small></b></div></a>
  <a class="stat" href="/budgets"><span class="lbl">Daily allowance</span><b class="big">{peso_s(max(0, s["per_day"]))}</b>
    <span class="sub">safe to spend per day</span></a>
</div>

<div class="cols">
  {section("Up next", up_html, '<a class="link" href="/tasks">See all ' + ICONS["arrow"] + '</a>')}
  {section("Where the money goes", spend_html, '<a class="link" href="/budgets">Budgets ' + ICONS["arrow"] + '</a>', sub=e(st["month_label"]))}
</div>
<div class="cols">
  {section("Last 7 days", week_chart(st["week_spend"]), "", sub=f"{peso_s(week_total)} spent")}
  {section("Recent transactions", txn_html, '<a class="link" href="/money">See all ' + ICONS["arrow"] + '</a>', "wide")}
</div>
{section("Me time", '<div class="me-grid"><div class="stack">' + habit_html + '</div>' + spot_html + '</div>', '<a class="link" href="/me">Open ' + ICONS["arrow"] + '</a>')}
"""


def page_tasks(st, q, flash, nxt):
    s = st["summary"]
    f = FormCtx(flash, "tasks")
    filt = q.get("filter", "all")
    search = q.get("q", "").strip()
    needle = search.lower()
    tasks = [t for t in st["tasks"] if not needle or needle in t["title"].lower() or needle in t["cat"].lower()]
    active = [t for t in tasks if not t["done"]]
    done = [t for t in tasks if t["done"]]
    groups = []
    if filt in ("all", "active"):
        groups += [("Overdue", [t for t in active if t["late"]], "late"),
                   ("Today", [t for t in active if t["due"] == st["today"]], ""),
                   ("Upcoming", [t for t in active if t["due"] and t["due"] > st["today"]], ""),
                   ("No due date", [t for t in active if not t["due"]], "")]
    if filt in ("all", "done"):
        groups.append(("Done", done, "done"))
    blocks = []
    for name, items, cls in groups:
        if items:
            rows = "".join(task_row(t, nxt, True) for t in items)
            blocks.append(f'<div class="group"><h3 class="group-h {cls}">{name}<span class="count">{len(items)}</span></h3>'
                          f'<div class="card list">{rows}</div></div>')
    if not blocks:
        blocks.append(f'<div class="card">{empty("No tasks match “" + e(search) + "”." if search else "Nothing here. Add a task above.", "tasks")}</div>')
    focus = " autofocus" if q.get("focus") or f.error else ""
    clear_search = f'<a class="link muted-link" href="{e(page_url("/tasks", q, q=""))}">Clear</a>' if search else ""
    return f"""
<header class="page-h">
  <div><h1>To-do <em>list</em></h1><p class="muted">{s["done_count"]} of {s["task_count"]} done · {plural(s["due_today"], "task")} due today</p></div>
  {ring(s["task_pct"], "var(--accent)", 64)}
</header>
<form class="f card" method="post" action="/tasks/add">{next_field(nxt)}
  <label class="fld w3"><span>New task</span><input name="title" value="{f.val("title")}" placeholder="e.g. Finish capstone chapter 2" maxlength="120" required{focus}></label>
  <label class="fld"><span>Due date</span><input type="date" name="due" value="{f.val("due", st["today"])}"></label>
  <label class="fld"><span>Priority</span><select name="priority">{options(PRIORITIES, f.pick("priority", "Medium"))}</select></label>
  <label class="fld"><span>Category</span><select name="cat">{options(TASK_CATS, f.pick("cat", "School"))}</select></label>
  <button type="submit" class="btn">{ICONS["plus"]}Add task</button>
  {f.err()}
</form>
<div class="toolbar">
  {pills("/tasks", q, "filter", [("all", "All", s["task_count"]), ("active", "Active", s["task_count"] - s["done_count"]), ("done", "Done", s["done_count"])])}
  <form class="search" method="get" action="/tasks" role="search">
    <input type="hidden" name="filter" value="{e(filt)}">
    <label class="search-box">{ICONS["search"]}<input name="q" value="{e(search)}" placeholder="Search tasks" aria-label="Search tasks"></label>
    {clear_search}
  </form>
  {post_button("/tasks/clear-done", nxt, "Clear completed", "link muted-link")}
</div>
{"".join(blocks)}"""


def page_money(st, q, flash, nxt):
    s = st["summary"]
    f = FormCtx(flash, "txns")
    kind = f.pick("type", q.get("type", "expense"))
    kind = kind if kind in ("income", "expense") else "expense"
    inc = kind == "income"
    filt = q.get("filter", "all")
    shown = [x for x in st["txns"] if filt == "all" or x["type"] == filt]
    n_in = sum(1 for x in st["txns"] if x["type"] == "income")

    # group the list by date so it reads like a bank statement
    by_day = []
    for x in shown:
        if not by_day or by_day[-1][0] != x["date"]:
            by_day.append((x["date"], []))
        by_day[-1][1].append(x)
    day_blocks = []
    for day, items in by_day:
        net = sum(x["amount"] if x["type"] == "income" else -x["amount"] for x in items)
        label = "Today" if day == st["today"] else date.fromisoformat(day).strftime("%A, %b ") + str(date.fromisoformat(day).day)
        day_blocks.append(f'<div class="group"><h3 class="group-h">{label}<span class="{"pos" if net >= 0 else "neg"}">'
                          f'{"+" if net >= 0 else "−"}{peso(abs(net))}</span></h3>'
                          f'<div class="card list">{"".join(txn_row(x, nxt, True) for x in items)}</div></div>')
    rows = "".join(day_blocks) or f'<div class="card">{empty("No transactions yet.", "money")}</div>'
    cats = INCOME_CATS if inc else EXPENSE_CATS
    focus = " autofocus" if q.get("focus") or f.error else ""
    return f"""
<header class="page-h"><div><h1>Money <em>in &amp; out</em></h1><p class="muted">{e(st["month_label"])}</p></div></header>
<div class="stats three">
  <div class="stat"><span class="lbl">Income this month</span><b class="big pos">{peso(s["month_income"])}</b></div>
  <div class="stat"><span class="lbl">Spent this month</span><b class="big neg">{peso(s["month_expense"])}</b></div>
  <div class="stat dark"><span class="lbl">Balance (all time)</span><b class="big">{peso(s["balance"])}</b></div>
</div>
<form class="f card" method="post" action="/txns/add">{next_field(nxt)}
  <input type="hidden" name="type" value="{kind}">
  <div class="seg" role="group" aria-label="Type">
    <a href="{e(page_url("/money", q, type="expense"))}"{"" if inc else ' aria-current="true"'}>{ICONS["up"]}Expense</a>
    <a href="{e(page_url("/money", q, type="income"))}"{' aria-current="true"' if inc else ""}>{ICONS["down"]}Income</a>
  </div>
  <label class="fld w3"><span>Description</span><input name="desc" value="{f.val("desc")}" placeholder="{"e.g. Shop sales, allowance" if inc else "e.g. Hojicha latte, lip tint, jeep fare"}" maxlength="120" required{focus}></label>
  <label class="fld"><span>Amount (₱)</span><input type="number" name="amount" value="{f.val("amount")}" inputmode="decimal" min="0.01" step="0.01" placeholder="0.00" required></label>
  <label class="fld"><span>Category</span><select name="cat">{options(cats, f.pick("cat", cats[0]))}</select></label>
  <label class="fld"><span>Date</span><input type="date" name="date" value="{f.val("date", st["today"])}"></label>
  <button type="submit" class="btn">{ICONS["plus"]}{"Add income" if inc else "Add expense"}</button>
  {f.err()}
</form>
<div class="toolbar">{pills("/money", q, "filter", [("all", "All", len(st["txns"])), ("income", "Income", n_in), ("expense", "Expenses", len(st["txns"]) - n_in)])}</div>
{rows}"""


def page_budgets(st, q, flash, nxt):
    s = st["summary"]
    f = FormCtx(flash, "budgets")
    pace = (f'{plural(s["days_left"], "day")} left · about <b>{peso_s(s["per_day"])}</b> a day'
            if s["left"] >= 0 else f'Over budget by <b>{peso(-s["left"])}</b>')
    spent_rows = sorted([r for r in s["cat_rows"] if r["spent"] > 0], key=lambda r: -r["spent"])
    cards = []
    for c in sorted(s["cat_rows"], key=lambda r: -r["ratio"]):
        status = (f'<span class="neg b small nowrap">Over by {peso_s(c["spent"] - c["limit"])}</span>' if c["over"]
                  else f'<span class="muted small b nowrap">{peso_s(c["limit"] - c["spent"])} left</span>')
        cards.append(f"""
  <div class="card bcard">
    <div class="spread"><span class="cat-name"><span class="dot lg-dot" style="background:{c["color"]}"></span>{e(c["name"])}</span>
      <span class="badge {"bad" if c["over"] else "warn" if c["ratio"] >= 0.8 else ""}">{e(c["pct_label"])}</span></div>
    <div class="spread"><b class="mid">{peso_s(c["spent"])}</b><span class="muted small">of {peso_s(c["limit"])}</span></div>
    {bar(c["pct"], bar_color(c), "thick")}
    <div class="spread">{status}
      <form method="post" action="/budgets/set" class="limit">{next_field(nxt)}<input type="hidden" name="cat" value="{e(c["name"])}">
        <label>₱<input type="number" name="amount" min="0" step="50" value="{c["limit"]:g}" aria-label="{e(c["name"])} monthly limit in pesos"></label>
        <button type="submit" class="mini-btn">Save</button></form></div>
  </div>""")
    chart = donut(spent_rows, f'{s["spent_pct"]}%', "used", 170) if spent_rows else ""
    return f"""
<header class="page-h"><div><h1>Monthly <em>budget</em></h1><p class="muted">{e(st["month_label"])} · change a limit and press Save</p></div></header>
{f.err()}
<section class="hero budget-hero">
  <div class="hero-main">
    <span class="hero-k">Left to spend</span>
    <b class="huge">{peso(s["left"])}</b>
    <div class="hero-split">
      <div><span class="hero-k">Spent</span><b>{peso(s["month_expense"])}</b></div>
      <div><span class="hero-k">Monthly budget</span><b>{peso(s["budget_total"])}</b></div>
    </div>
    <div class="bar hero-bar"><i style="width:{s["spent_bar"]}%;background:{"var(--red)" if s["left"] < 0 else "#E7C39C"}"></i></div>
    <p class="hero-sum">{s["spent_pct"]}% used · {pace}</p>
  </div>
  <div class="hero-chart">{chart}</div>
</section>
<div class="budgets">{"".join(cards)}</div>"""


def page_me(st, q, flash, nxt):
    s = st["summary"]
    fh, fs, fw = FormCtx(flash, "habits"), FormCtx(flash, "spots"), FormCtx(flash, "wishes")
    general_err = f'<p class="err" role="alert">{e(flash["err"])}</p>' if flash.get("form") == "me" else ""

    habit_blocks = []
    for h in st["habits"]:
        badge = ('<span class="badge ok">Goal met</span>' if h["met"]
                 else f'<span class="badge">{h["goal"] - h["count"]} to go</span>')
        streak = f'<span class="streak">{ICONS["flame"]}{h["streak"]}</span>' if h["streak"] >= 2 else ""
        days = "".join(
            post_button(f'/habits/{h["id"]}/toggle', nxt, f'<small>{w["letter"]}</small><b>{w["num"]}</b>',
                        "day today" if w["today"] else "day", f'{h["name"]} on {w["full"]}', h["days"][i],
                        f'<input type="hidden" name="day" value="{w["iso"]}">')
            for i, w in enumerate(st["week"]))
        remove = post_button(f'/habits/{h["id"]}/delete', nxt, ICONS["x"], "icon-btn sm", f'Remove habit {h["name"]}')
        habit_blocks.append(
            f'<div class="habit"><div class="spread"><span class="habit-name">{e(h["name"])}'
            f'<span class="muted small"> · {h["count"]}/{h["goal"]} this week</span></span>'
            f'<div class="spread tight">{streak}{badge}{remove}</div></div><div class="days">{days}</div></div>')
    habits_html = "".join(habit_blocks) or '<p class="muted">No habits yet. Add one below.</p>'

    tried = sum(1 for x in st["spots"] if x["tried"])
    sf = q.get("spots", "all")
    spots = [x for x in st["spots"] if sf == "all" or (sf == "totry" and not x["tried"]) or (sf == "tried" and x["tried"])]
    spot_rows = []
    for x in spots:
        meta = " · ".join(v for v in (x["area"], ("Must try: " + x["note"]) if x["note"] else "") if v)
        toggle = post_button(f'/spots/{x["id"]}/toggle', nxt, ("✓ Tried" if x["tried"] else "Want to try"), "pill ok", pressed=x["tried"])
        delete = post_button(f'/spots/{x["id"]}/delete', nxt, ICONS["trash"], "icon-btn", f'Delete {x["name"]}')
        spot_rows.append(
            f'<div class="row item"><div class="item-main"><div class="tx-ic cup">{ICONS["cup"]}</div>'
            f'<div class="grow"><div class="t">{e(x["name"])}</div><div class="meta">{e(meta)}</div></div></div>'
            f'<div class="item-actions">{toggle}{delete}</div></div>')
    spots_html = "".join(spot_rows) or empty("No spots here yet.", "cup")

    fits = s["wish_total"] <= s["shop_left"]
    shop = (f'{peso_s(s["shop_left"])} left in Shopping + Beauty' if s["shop_left"] >= 0
            else f'Shopping + Beauty over by {peso_s(-s["shop_left"])}')
    wish_rows = []
    for w in st["wishes"]:
        toggle = post_button(f'/wishes/{w["id"]}/toggle', nxt, ("✓ Got it" if w["got"] else "Want"), "pill ok", pressed=w["got"])
        delete = post_button(f'/wishes/{w["id"]}/delete', nxt, ICONS["trash"], "icon-btn", f'Delete {w["name"]}')
        wish_rows.append(
            f'<div class="row item{" is-done" if w["got"] else ""}"><div class="grow"><div class="t">{e(w["name"])}</div>'
            f'<div class="meta">{chip(w["cat"], "Shopping" if w["cat"] == "Shopping" else "Beauty")}<b class="price">{peso_s(w["price"])}</b></div></div>'
            f'<div class="item-actions">{toggle}{delete}</div></div>')
    wishes_html = "".join(wish_rows) or empty("Your wishlist is empty.", "leaf")

    return f"""
<header class="page-h"><div><h1>Me <em>time</em></h1><p class="muted">Gym, reading, painting, skincare, your wishlist and your hojicha hunt</p></div>
  {ring(s["habit_pct"], "var(--matcha)", 64)}</header>
{general_err}
<section class="card">
  <div class="sec-h"><div><h2>Habits</h2><span class="muted small">Last 7 days · tap a day to log it</span></div></div>
  <div class="stack">{habits_html}</div>
  <form class="f divider" method="post" action="/habits/add">{next_field(nxt)}
    <label class="fld w3"><span>New habit</span><input name="name" value="{fh.val("name")}" placeholder="e.g. Code practice, Journaling" maxlength="40" required></label>
    <label class="fld"><span>Times a week</span><select name="goal">{options([str(i) for i in range(1, 8)], fh.pick("goal", "3"))}</select></label>
    <button type="submit" class="btn ghost">{ICONS["plus"]}Add habit</button>
    {fh.err()}
  </form>
</section>
<div class="cols">
<section class="card">
  <div class="sec-h"><div><h2>Hojicha spots</h2><span class="muted small">{hojicha_text(s["hojicha_left"])}</span></div></div>
  <form class="f" method="post" action="/spots/add">{next_field(nxt)}
    <label class="fld w2"><span>Café or spot</span><input name="name" value="{fs.val("name")}" placeholder="Name of the place" maxlength="120" required></label>
    <label class="fld"><span>Where</span><input name="area" value="{fs.val("area")}" placeholder="Area or city" maxlength="60"></label>
    <label class="fld w2"><span>Must try</span><input name="note" value="{fs.val("note")}" placeholder="e.g. Hojicha latte" maxlength="80"></label>
    <button type="submit" class="btn">{ICONS["plus"]}Add spot</button>
    {fs.err()}
  </form>
  <div class="toolbar">{pills("/me", q, "spots", [("all", "All", len(st["spots"])), ("totry", "Want to try", len(st["spots"]) - tried), ("tried", "Tried", tried)])}</div>
  <div>{spots_html}</div>
</section>
<section class="card">
  <div class="sec-h"><div><h2>Wishlist</h2><span class="muted small">{peso_s(s["wish_total"])} still wanted · {shop}</span></div>
    <span class="badge {"ok" if fits else "bad"}">{"Fits your budget" if fits else "Over your budget"}</span></div>
  <form class="f" method="post" action="/wishes/add">{next_field(nxt)}
    <label class="fld w3"><span>Item</span><input name="name" value="{fw.val("name")}" placeholder="e.g. Mascara, new dress" maxlength="120" required></label>
    <label class="fld"><span>Price (₱)</span><input type="number" name="price" value="{fw.val("price")}" inputmode="decimal" min="1" step="1" placeholder="0" required></label>
    <label class="fld"><span>Type</span><select name="cat">{options(WISH_CATS, fw.pick("cat", "Shopping"))}</select></label>
    <button type="submit" class="btn">{ICONS["plus"]}Add</button>
    {fw.err()}
  </form>
  <div>{wishes_html}</div>
</section>
</div>"""


PAGES = {"/": ("home", page_home), "/tasks": ("tasks", page_tasks), "/money": ("money", page_money),
         "/budgets": ("budgets", page_budgets), "/me": ("me", page_me)}

FAVICON = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32"><circle cx="16" cy="16" r="16" fill="#7B4B2A"/>'
           '<path d="M9 23c0-8 5-13 14-14-1 9-6 14-14 14zM9 23l7-7" fill="none" stroke="#FFF8F1" stroke-width="2" '
           'stroke-linecap="round" stroke-linejoin="round"/></svg>')


def layout(st, view, body, message):
    nav = "".join(
        f'<a href="{href}"{" aria-current=" + chr(34) + "page" + chr(34) if view == key else ""}>{ICONS[key]}<span>{label}</span></a>'
        for key, href, label in VIEWS)
    initials = "".join(w[0] for w in st["user"].split())[:2].upper()
    title = next(label for key, _, label in VIEWS if key == view)
    toast = f'<div class="toast" role="status">{ICONS["check"]}{e(message)}</div>' if message else ""
    mode = storage_mode()
    mode_note = {
        "file": f'{ICONS["cloud"]}Saved on this computer',
        "cloud": f'{ICONS["cloud"]}Saved in the cloud',
        "demo": f'{ICONS["cloud"]}Demo mode: data may reset',
    }[mode]
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<meta name="theme-color" content="#7B4B2A">
<title>{e(title)} · {e(APP_NAME)}</title>
<link rel="icon" href="/favicon.svg" type="image/svg+xml">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Plus+Jakarta+Sans:wght@400;500;600;700;800&amp;family=Fraunces:ital,opsz,wght@0,9..144,600;1,9..144,500;1,9..144,600&amp;display=swap" rel="stylesheet">
<style>{CSS}</style>
</head>
<body>
<div class="layout">
  <aside>
    <a class="brand" href="/"><span class="logo">{ICONS["leaf"]}</span><b>{e(APP_NAME)}</b></a>
    <nav aria-label="Main">{nav}</nav>
    <div class="side-foot">
      <div class="me-card"><span class="avatar">{e(initials)}</span><div><b>{e(st["user"])}</b><span>{e(st["tagline"])}</span></div></div>
      <p class="mode mode-{mode}">{mode_note}</p>
      <details class="reset"><summary>{ICONS["refresh"]}Reset sample data</summary>
        <p>This replaces all your tasks, money and habits with the sample data.</p>
        <form method="post" action="/reset">{next_field("/")}<button type="submit" class="mini-btn danger">Yes, reset everything</button></form>
      </details>
    </div>
  </aside>
  <main>
    <div class="topbar"><a class="brand" href="/"><span class="logo">{ICONS["leaf"]}</span><b>{e(APP_NAME)}</b></a><span class="avatar">{e(initials)}</span></div>
    <div class="page">{body}</div>
    <footer class="foot">{e(APP_NAME)} · made with Python</footer>
  </main>
</div>
{toast}
</body>
</html>"""


CSS = """
:root{
  --bg:#F5F1EB;--panel:#FFFDF9;--panel2:#FAF6F0;--ink:#221B16;--muted:#6E6157;--soft:#54473E;
  --line:#EAE1D6;--line2:#F2ECE3;--accent:#7B4B2A;--accent-ink:#FFF8F1;--accent-soft:#F2E5D8;
  --matcha:#5E7D4E;--matcha-soft:#E3EDDB;--red:#B4502A;--red-soft:#F9E3D9;--amber:#C98E25;--amber-soft:#FBEFD5;
  --track:#EFE7DC;--input:#FFFFFF;--hero1:#3A271C;--hero2:#6A4127;
  --shadow:0 1px 2px rgba(60,40,20,.05),0 10px 30px -12px rgba(60,40,20,.14);--radius:22px;
}
@media (prefers-color-scheme:dark){:root{
  --bg:#15110F;--panel:#201A17;--panel2:#1A1513;--ink:#F4EDE5;--muted:#B0A194;--soft:#D0C3B6;
  --line:#352C26;--line2:#2B2420;--accent:#D9A273;--accent-ink:#22160D;--accent-soft:#3A2A1E;
  --matcha:#9CC38A;--matcha-soft:#25301F;--red:#F08B67;--red-soft:#3D2219;--amber:#E8B85C;--amber-soft:#3A2E17;
  --track:#2F2722;--input:#191412;--hero1:#2B1E17;--hero2:#4B2F1D;--shadow:0 1px 2px rgba(0,0,0,.3);
}}
*{box-sizing:border-box}
html{-webkit-text-size-adjust:100%}
body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 'Plus Jakarta Sans',system-ui,-apple-system,'Segoe UI',sans-serif;-webkit-font-smoothing:antialiased}
a{color:inherit}
svg{flex:none}
.layout{display:grid;grid-template-columns:248px minmax(0,1fr);min-height:100vh}
aside{position:sticky;top:0;height:100vh;padding:22px 14px;background:var(--panel2);border-right:1px solid var(--line);display:flex;flex-direction:column;gap:26px}
.brand{display:flex;align-items:center;gap:10px;text-decoration:none;padding:0 8px}
.brand b{font:600 21px/1 Fraunces,Georgia,serif;letter-spacing:-.01em}
.logo{width:36px;height:36px;border-radius:12px;background:var(--accent);color:var(--accent-ink);display:grid;place-items:center;box-shadow:0 6px 14px -6px var(--accent)}
nav{display:flex;flex-direction:column;gap:4px}
nav a{height:46px;display:flex;align-items:center;gap:12px;padding:0 14px;border-radius:14px;color:var(--soft);font-weight:600;font-size:14.5px;text-decoration:none;transition:background .15s,color .15s}
nav a:hover{background:var(--accent-soft);color:var(--ink)}
nav a[aria-current=page]{background:var(--panel);color:var(--accent);box-shadow:var(--shadow)}
.side-foot{margin-top:auto;display:flex;flex-direction:column;gap:12px}
.me-card{display:flex;align-items:center;gap:10px;padding:12px;border-radius:16px;background:var(--panel);border:1px solid var(--line)}
.me-card b{display:block;font-size:14px}.me-card span{display:block;font-size:12px;color:var(--muted);line-height:1.3}
.avatar{width:38px;height:38px;flex:none;border-radius:50%;background:var(--accent-soft);color:var(--accent);font-size:13px;font-weight:800;display:grid;place-items:center}
.mode{margin:0;display:flex;align-items:center;gap:6px;font-size:12px;color:var(--muted);padding:0 6px}
.mode-demo{color:var(--amber)}
.reset{font-size:12.5px;color:var(--muted);padding:0 6px}
.reset summary{cursor:pointer;display:flex;align-items:center;gap:6px;list-style:none;font-weight:600}
.reset summary::-webkit-details-marker{display:none}
.reset p{margin:8px 0}
main{min-width:0;padding:28px clamp(16px,3.2vw,44px) 28px}
.topbar{display:none}
.page{max-width:1140px;margin:0 auto;display:flex;flex-direction:column;gap:22px}
.foot{max-width:1140px;margin:34px auto 0;color:var(--muted);font-size:12px;text-align:center}
h1{margin:0;font:600 clamp(28px,3.6vw,40px)/1.08 Fraunces,Georgia,serif;letter-spacing:-.02em}
h1 em{font-style:italic;color:var(--accent);font-weight:500}
h2{margin:0;font:600 19px/1.25 Fraunces,Georgia,serif;letter-spacing:-.01em}
h3{margin:0}
p{margin:0}
.muted{color:var(--muted)}
.small{font-size:13px}
.b{font-weight:700}
.nowrap{white-space:nowrap}
.pos{color:var(--matcha)}.neg{color:var(--red)}
.spread{display:flex;align-items:center;justify-content:space-between;gap:12px}
.spread.tight{gap:6px}
.stack{display:flex;flex-direction:column;gap:14px}
.page-h{display:flex;align-items:center;justify-content:space-between;gap:16px}
.page-h .muted{margin-top:6px;font-size:14px}
/* hero */
.hero{position:relative;overflow:hidden;border-radius:28px;padding:clamp(22px,3.4vw,34px);color:#FBF3EA;background:radial-gradient(120% 140% at 100% 0%,var(--hero2) 0%,var(--hero1) 60%);display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:24px;box-shadow:var(--shadow)}
.hero::after{content:"";position:absolute;right:-60px;bottom:-80px;width:260px;height:260px;border-radius:50%;background:rgba(255,236,214,.06)}
.hero-main{flex:1 1 360px;display:flex;flex-direction:column;gap:10px;position:relative;z-index:1}
.hero h1{color:#FFF8F0}.hero h1 em{color:#F2C9A0}
.hero-date{font-size:13px;font-weight:600;color:#E6CDB4;letter-spacing:.02em}
.hero-sum{color:#EBDCCD;font-size:15px;max-width:52ch}
.hero-sum b{color:#FFF8F0}.hero-sum .warn{color:#FFB596}
.hero-side{display:flex;align-items:center;gap:18px;position:relative;z-index:1;background:rgba(255,248,240,.07);border:1px solid rgba(255,248,240,.12);border-radius:22px;padding:16px 20px}
.hero-k{display:block;font-size:12.5px;color:#DCC6B1;font-weight:600}
.hero-v{display:block;font:600 30px/1.15 Fraunces,Georgia,serif;color:#FFF8F0;margin:2px 0}
.hero .ring span{color:#FFF8F0}
.hero .ring-track{stroke:rgba(255,248,240,.14)}
.huge{font:600 clamp(34px,5vw,48px)/1.05 Fraunces,Georgia,serif;color:#FFF8F0}
.hero-split{display:flex;gap:28px;flex-wrap:wrap}
.hero-split b{display:block;font-size:17px;color:#FFF8F0}
.hero-bar{background:rgba(255,248,240,.14);height:10px}
.hero-chart{position:relative;z-index:1}
.hero .donut-mid b{color:#FFF8F0}.hero .donut-mid span{color:#DCC6B1}
.actions{display:flex;flex-wrap:wrap;gap:10px;margin-top:6px}
/* buttons */
.btn{height:44px;padding:0 18px;border:0;border-radius:14px;background:var(--accent);color:var(--accent-ink);font:inherit;font-weight:700;font-size:14.5px;cursor:pointer;display:inline-flex;align-items:center;justify-content:center;gap:8px;flex:0 0 auto;text-decoration:none;transition:transform .12s,filter .15s;box-shadow:0 8px 18px -10px var(--accent)}
.btn:hover{filter:brightness(1.07)}.btn:active{transform:translateY(1px)}
.btn.ghost{background:var(--panel);border:1px solid var(--line);color:var(--ink);box-shadow:none}
.btn.light{background:#FFF8F0;color:#3A271C;box-shadow:none}
.btn.glass{background:rgba(255,248,240,.12);color:#FFF8F0;border:1px solid rgba(255,248,240,.2);box-shadow:none}
.link{height:36px;padding:0 4px;border:0;background:transparent;color:var(--accent);font:inherit;font-size:13.5px;font-weight:700;cursor:pointer;display:inline-flex;align-items:center;gap:4px;text-decoration:none;white-space:nowrap}
.link:hover{text-decoration:underline}
.link.muted-link{color:var(--muted)}
.mini-btn{height:38px;padding:0 14px;border:1px solid var(--line);border-radius:12px;background:var(--panel);color:var(--ink);font:inherit;font-size:13px;font-weight:700;cursor:pointer}
.mini-btn:hover{border-color:var(--accent);color:var(--accent)}
.mini-btn.danger{color:var(--red);border-color:var(--red-soft);background:var(--red-soft)}
/* stats */
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:14px}
.stats.three{grid-template-columns:repeat(auto-fit,minmax(180px,1fr))}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:var(--radius);padding:18px;display:flex;flex-direction:column;gap:4px;text-decoration:none;box-shadow:var(--shadow);transition:transform .15s}
a.stat:hover{transform:translateY(-2px)}
.stat.row-stat{flex-direction:row;align-items:center;gap:14px}
.stat.dark{background:var(--ink);color:var(--bg);border-color:var(--ink)}
.stat.dark .lbl{color:var(--line)}
.lbl{font-size:13px;font-weight:600;color:var(--muted)}
.big{font:600 26px/1.2 Fraunces,Georgia,serif;letter-spacing:-.01em}
.big small{font-size:16px;color:var(--muted);font-weight:500}
.sub{font-size:13px;color:var(--muted)}
.mid{font:600 20px/1.2 Fraunces,Georgia,serif}
/* rings & charts */
.ring{position:relative;display:grid;place-items:center;flex:none}
.ring svg{position:absolute;inset:0;width:100%;height:100%}
.ring span{position:relative;font-size:12.5px;font-weight:800;text-align:center;line-height:1.1}
.ring span small{display:block;font-size:11px;font-weight:600;opacity:.75}
.ring-track{fill:none;stroke:var(--track);stroke-width:6}
.donut .ring-track{stroke-width:20}
.donut{position:relative;flex:none}
.donut svg{width:100%;height:100%}
.donut-mid{position:absolute;inset:0;display:flex;flex-direction:column;align-items:center;justify-content:center}
.donut-mid b{font:600 22px/1.1 Fraunces,Georgia,serif}
.donut-mid span{font-size:12px;color:var(--muted);font-weight:600}
.donut-wrap{display:flex;flex-wrap:wrap;align-items:center;gap:22px}
.legend{flex:1 1 180px;display:flex;flex-direction:column;gap:8px}
.lg{display:flex;align-items:center;gap:8px;font-size:13.5px}
.lg b{font-weight:700;min-width:64px;text-align:right}
.week{width:100%;height:auto;max-height:190px}
.wk-track{fill:var(--line2)}
.wk-bar{fill:var(--accent);opacity:.55}
.wk-bar.today{opacity:1}
.wk-lbl{font-size:11px;font-weight:700;fill:var(--muted);text-anchor:middle;font-family:inherit}
.wk-amt{font-size:10px;fill:var(--muted);text-anchor:middle;font-family:inherit}
.bar{height:7px;border-radius:99px;background:var(--track);overflow:hidden}
.bar.thick{height:9px}
.bar>i{display:block;height:100%;border-radius:inherit}
/* cards & lists */
.cols{display:flex;flex-wrap:wrap;gap:18px;align-items:flex-start}
.cols>*{flex:1 1 340px;min-width:0}
.cols>.wide{flex:1.6 1 380px}
.card{background:var(--panel);border:1px solid var(--line);border-radius:var(--radius);padding:clamp(16px,2.4vw,24px);box-shadow:var(--shadow)}
.card.list{padding:2px clamp(10px,1.8vw,16px)}
.sec-h{display:flex;align-items:flex-start;justify-content:space-between;gap:10px;margin-bottom:12px;flex-wrap:wrap}
.sec-h .small{display:block;margin-top:2px}
.row{display:flex;align-items:center;gap:8px;border-top:1px solid var(--line2);padding:7px 0}
.card .row:first-of-type{border-top:0}
.card.list .row{border-top:1px solid var(--line2)}
.card.list .row:first-child{border-top:0}
.row.tx{gap:12px;padding:10px 0}
.row.item{flex-wrap:wrap;gap:10px;padding:12px 0}
.item-main{display:flex;align-items:center;gap:12px;flex:1 1 220px;min-width:0}
.item-actions{display:flex;align-items:center;gap:6px;margin-left:auto}
.grow{flex:1 1 auto;min-width:0}
.t{font-weight:600;overflow-wrap:anywhere}
.is-done .t{color:var(--muted);text-decoration:line-through;text-decoration-color:var(--muted)}
.meta{display:flex;flex-wrap:wrap;align-items:center;gap:8px;font-size:12.5px;color:var(--muted);margin-top:2px}
.due.late{color:var(--red);font-weight:700}.due.soon{color:var(--amber);font-weight:700}
.pri{display:inline-flex;align-items:center;gap:5px}
.chip{padding:2px 9px;border-radius:99px;font-weight:700;font-size:11.5px;white-space:nowrap}
.chip.big{font-size:13px;padding:3px 11px}
.dot{width:8px;height:8px;border-radius:50%;display:inline-block;flex:none}
.lg-dot{width:10px;height:10px}
.price{color:var(--ink)}
form.inline{display:inline-flex;margin:0}
.chk{width:44px;height:44px;flex:none;border:0;background:transparent;padding:0;display:grid;place-items:center;cursor:pointer}
.chk .box{width:22px;height:22px;border:2px solid var(--muted);border-radius:7px;background:var(--input);color:transparent;display:grid;place-items:center;transition:all .15s}
.chk:hover .box{border-color:var(--accent);color:var(--accent)}
.chk[aria-pressed=true] .box{background:var(--matcha);border-color:var(--matcha);color:#fff}
.icon-btn{width:40px;height:40px;flex:none;border:0;border-radius:12px;background:transparent;color:var(--muted);cursor:pointer;display:grid;place-items:center;padding:0;opacity:.75}
.icon-btn.sm{width:34px;height:34px}
.icon-btn:hover{background:var(--red-soft);color:var(--red);opacity:1}
.tx-ic{width:40px;height:40px;flex:none;border-radius:13px;display:grid;place-items:center}
.tx-ic.in{background:var(--matcha-soft);color:var(--matcha)}
.tx-ic.out{background:var(--red-soft);color:var(--red)}
.tx-ic.cup{background:var(--accent-soft);color:var(--accent)}
.amt{font-weight:800;white-space:nowrap;font-size:14.5px}
.amt.pos{color:var(--matcha)}.amt.neg{color:var(--ink)}
.group{display:flex;flex-direction:column;gap:8px}
.group-h{display:flex;align-items:center;justify-content:space-between;gap:8px;font-size:12px;font-weight:800;text-transform:uppercase;letter-spacing:.07em;color:var(--muted);padding:0 6px}
.group-h.late{color:var(--red)}
.group-h .count{margin-left:6px;margin-right:auto}
.count{display:inline-grid;place-items:center;min-width:22px;height:20px;padding:0 6px;border-radius:99px;background:var(--track);color:var(--soft);font-size:11.5px;font-weight:800;margin-left:6px;letter-spacing:0}
.empty{display:flex;flex-direction:column;align-items:center;gap:10px;padding:26px 10px;text-align:center;color:var(--muted)}
.empty-ic{width:48px;height:48px;border-radius:16px;background:var(--accent-soft);color:var(--accent);display:grid;place-items:center}
/* forms */
form.f{display:flex;flex-wrap:wrap;align-items:flex-end;gap:12px;margin:0}
form.f.divider{border-top:1px solid var(--line2);padding-top:18px;margin-top:18px}
.card form.f + .toolbar{margin-top:16px}
.fld{display:flex;flex-direction:column;gap:6px;flex:1 1 140px}
.fld.w3{flex:3 1 220px}.fld.w2{flex:2 1 170px}
.fld span{font-size:12.5px;font-weight:700;color:var(--soft)}
input,select{height:44px;width:100%;padding:0 13px;border:1.5px solid var(--line);border-radius:13px;background:var(--input);color:var(--ink);font:inherit;font-size:14.5px;transition:border-color .15s,box-shadow .15s}
input:hover,select:hover{border-color:var(--muted)}
input:focus,select:focus{outline:none;border-color:var(--accent);box-shadow:0 0 0 4px var(--accent-soft)}
button:focus-visible,a:focus-visible,summary:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
.err{flex-basis:100%;color:var(--red);background:var(--red-soft);border-radius:12px;padding:9px 12px;font-size:13px;font-weight:700}
.toolbar{display:flex;flex-wrap:wrap;align-items:center;gap:10px}
.toolbar .search{margin-left:auto}
.search{display:flex;align-items:center;gap:6px}
.search-box{display:flex;align-items:center;gap:8px;height:42px;padding:0 12px;border:1.5px solid var(--line);border-radius:13px;background:var(--panel);color:var(--muted)}
.search-box:focus-within{border-color:var(--accent);box-shadow:0 0 0 4px var(--accent-soft)}
.search-box input{border:0;height:38px;padding:0;background:transparent;width:180px;box-shadow:none}
.search-box input:focus{box-shadow:none}
.pills{display:flex;flex-wrap:wrap;gap:6px;padding:4px;background:var(--track);border-radius:15px}
.pill{height:36px;padding:0 12px;border:0;border-radius:11px;background:transparent;color:var(--soft);font:inherit;font-size:13.5px;font-weight:700;cursor:pointer;display:inline-flex;align-items:center;text-decoration:none}
.pill:hover{color:var(--ink)}
.pill[aria-current=true]{background:var(--panel);color:var(--ink);box-shadow:var(--shadow)}
.pill.ok{background:var(--panel);border:1.5px solid var(--line);height:36px}
.pill.ok[aria-pressed=true]{background:var(--matcha-soft);border-color:transparent;color:var(--matcha)}
.seg{flex:1 1 100%;display:flex;gap:6px;padding:4px;background:var(--track);border-radius:15px}
.seg a{flex:1 1 0;height:40px;border-radius:11px;color:var(--soft);font-size:14px;font-weight:700;display:flex;align-items:center;justify-content:center;gap:6px;text-decoration:none}
.seg a[aria-current=true]{background:var(--panel);color:var(--ink);box-shadow:var(--shadow)}
/* budgets */
.budget-hero .hero-main{gap:12px}
.budgets{display:grid;grid-template-columns:repeat(auto-fill,minmax(min(100%,270px),1fr));gap:14px}
.bcard{display:flex;flex-direction:column;gap:12px}
.cat-name{display:flex;align-items:center;gap:8px;font-weight:700}
form.limit{display:flex;align-items:center;gap:6px;margin:0}
form.limit label{display:flex;align-items:center;gap:4px;font-size:13px;font-weight:700;color:var(--muted)}
form.limit input{width:88px;height:38px;padding:0 8px;font-size:14px}
.badge{padding:3px 10px;border-radius:99px;font-size:12px;font-weight:800;background:var(--track);color:var(--soft);white-space:nowrap}
.badge.ok{background:var(--matcha-soft);color:var(--matcha)}
.badge.bad{background:var(--red-soft);color:var(--red)}
.badge.warn{background:var(--amber-soft);color:var(--amber)}
/* habits */
.habit{display:flex;flex-direction:column;gap:10px}
.habit-name{font-weight:800;font-size:15.5px}
.streak{display:inline-flex;align-items:center;gap:3px;font-size:12.5px;font-weight:800;color:var(--amber)}
.days{display:grid;grid-template-columns:repeat(7,minmax(0,1fr));gap:6px}
.days form.inline{display:block}
.day{width:100%;height:54px;border:2px solid transparent;border-radius:15px;background:var(--track);color:var(--soft);font:inherit;cursor:pointer;display:flex;flex-direction:column;align-items:center;justify-content:center;padding:0;transition:transform .12s}
.day:hover{transform:translateY(-1px);border-color:var(--line)}
.day small{font-size:10.5px;font-weight:700;text-transform:uppercase;letter-spacing:.04em}.day b{font-size:16px}
.day.today{border-color:var(--accent)}
.day[aria-pressed=true]{background:var(--matcha);color:#fff}
.habit-mini{display:flex;align-items:center;gap:10px}
.habit-mini .t{flex:0 0 78px;font-size:14px}
.mini-dots{flex:1 1 auto;display:flex;gap:6px}
.mini-dots i{width:14px;height:14px;border-radius:5px;background:var(--track)}
.mini-dots i.on{background:var(--matcha)}
.me-grid{display:flex;flex-wrap:wrap;gap:18px;align-items:stretch}
.me-grid>.stack{flex:2 1 300px}
.note{flex:1 1 220px;background:var(--accent-soft);border-radius:18px;padding:16px;display:flex;flex-direction:column;gap:3px;font-size:13px;color:var(--soft);text-decoration:none}
.note small{font-size:11px;font-weight:800;letter-spacing:.08em;text-transform:uppercase;color:var(--accent)}
.note b{font:600 19px/1.25 Fraunces,Georgia,serif;color:var(--ink)}
.note-foot{margin-top:auto;padding-top:8px;font-weight:700;color:var(--accent)}
/* toast */
.toast{position:fixed;left:50%;bottom:24px;transform:translateX(-50%);display:flex;align-items:center;gap:8px;background:var(--ink);color:var(--bg);padding:11px 18px 11px 14px;border-radius:14px;font-weight:700;font-size:14px;box-shadow:0 12px 30px -10px rgba(0,0,0,.4);pointer-events:none;animation:toast 3.2s ease forwards;z-index:50}
.toast svg{color:var(--matcha)}
@keyframes toast{0%{opacity:0;transform:translate(-50%,10px)}8%,78%{opacity:1;transform:translate(-50%,0)}100%{opacity:0;visibility:hidden}}
/* phones */
@media (max-width:860px){
  .layout{display:block}
  aside{position:fixed;z-index:40;top:auto;bottom:0;left:0;right:0;height:auto;padding:6px 8px calc(6px + env(safe-area-inset-bottom));border-right:0;border-top:1px solid var(--line);background:var(--panel);flex-direction:row}
  aside>.brand,.side-foot{display:none}
  nav{flex-direction:row;width:100%;gap:2px}
  nav a{flex:1 1 0;flex-direction:column;justify-content:center;height:56px;gap:2px;padding:0;font-size:11px;border-radius:14px}
  nav a[aria-current=page]{box-shadow:none;background:var(--accent-soft)}
  main{padding:14px 14px 96px}
  .topbar{display:flex;align-items:center;justify-content:space-between;margin-bottom:14px}
  .topbar .brand{padding:0}
  .hero-side{width:100%}
  .stats,.stats.three{grid-template-columns:1fr 1fr;gap:10px}
  .stat{padding:14px}
  .stat.row-stat{flex-direction:column;align-items:flex-start;gap:8px}
  .stat.row-stat .ring{width:44px!important;height:44px!important}
  .big{font-size:22px}
  .toolbar .search{margin-left:0;width:100%}
  .search-box{flex:1}.search-box input{width:100%}
  .toast{bottom:84px}
  .day{height:48px;border-radius:12px}
}
"""


# ============================================================================
# 8. Web server (WSGI). Vercel calls `app`; `python app.py` runs it locally.
# ============================================================================
def safe_next(value):
    """Only allow redirects back to one of our own pages."""
    v = str(value or "/")
    return v if v.startswith("/") and not v.startswith("//") and urlparse(v).path in PAGES else "/"


def read_flash(environ):
    cookie = SimpleCookie(environ.get("HTTP_COOKIE", ""))
    if "flash" not in cookie:
        return {}
    try:
        data = json.loads(unquote(cookie["flash"].value))
        return data if isinstance(data, dict) else {}
    except ValueError:
        return {}


def flash_cookie(flash):
    value = quote(json.dumps(flash, ensure_ascii=False)[:3000])
    secure = "; Secure" if ON_VERCEL else ""
    return ("Set-Cookie", f"flash={value}; Path=/; Max-Age=60; HttpOnly; SameSite=Lax{secure}")


def html_response(status, body, headers=()):
    data = body.encode("utf-8")
    return status, [("Content-Type", "text/html; charset=utf-8"), ("Content-Length", str(len(data))),
                    ("Cache-Control", "no-store"), *headers], data


def redirect(location, flash=None):
    headers = [("Location", location), ("Content-Length", "0"), ("Cache-Control", "no-store")]
    if flash:
        headers.append(flash_cookie(flash))
    return "303 See Other", headers, b""


NOT_FOUND = ('<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width">'
             '<title>Not found</title><body style="font-family:system-ui;padding:40px">'
             '<h1>Page not found</h1><p><a href="/">Go back home</a></p>')


def handle_get(environ):
    path = environ.get("PATH_INFO") or "/"
    if path == "/healthz":
        return "200 OK", [("Content-Type", "text/plain")], b"ok"
    if path == "/favicon.svg":
        return "200 OK", [("Content-Type", "image/svg+xml"), ("Cache-Control", "max-age=86400")], FAVICON.encode()
    if path not in PAGES:
        return html_response("404 Not Found", NOT_FOUND)
    q = {k: v[0] for k, v in parse_qs(environ.get("QUERY_STRING", "")).items()}
    flash = read_flash(environ)
    view, render = PAGES[path]
    with LOCK:
        st = build_state(load())
    nxt = path + ("?" + environ["QUERY_STRING"] if environ.get("QUERY_STRING") else "")
    body = render(st, q, flash, nxt)
    clear = [("Set-Cookie", "flash=; Path=/; Max-Age=0")] if flash else []
    return html_response("200 OK", layout(st, view, body, flash.get("msg", "")), clear)


def handle_post(environ):
    path = environ.get("PATH_INFO") or "/"
    try:
        length = min(int(environ.get("CONTENT_LENGTH") or 0), 1_000_000)
    except ValueError:
        length = 0
    raw = environ["wsgi.input"].read(length).decode("utf-8", "replace") if length else ""
    b = {k: v[0] for k, v in parse_qs(raw, keep_blank_values=True).items()}
    nxt = safe_next(b.pop("next", "/"))
    form = "me"
    try:
        m = ITEM_ROUTE.fullmatch(path)
        if path in FORM_ROUTES:
            action, form = FORM_ROUTES[path]
            msg = change(lambda data: action(data, b))
        elif m:
            table, item_id, verb = m.group(1), int(m.group(2)), m.group(3)
            form = {"tasks": "tasks", "txns": "txns"}.get(table, "me")
            fn = delete_item if verb == "delete" else toggle_item
            msg = change(lambda data: fn(data, table, item_id, b))
        else:
            return html_response("404 Not Found", NOT_FOUND)
        return redirect(nxt, {"msg": msg} if msg else None)
    except BadRequest as ex:
        return redirect(nxt, {"form": form, "err": str(ex), "vals": b})


def app(environ, start_response):
    """The whole web app. Every request from the browser comes through here."""
    method = environ.get("REQUEST_METHOD", "GET")
    try:
        if method in ("GET", "HEAD"):
            status, headers, body = handle_get(environ)
        elif method == "POST":
            status, headers, body = handle_post(environ)
        else:
            status, headers, body = "405 Method Not Allowed", [("Content-Type", "text/plain")], b"Method not allowed"
    except Exception:
        traceback.print_exc()
        status, headers, body = html_response(
            "500 Internal Server Error",
            '<!doctype html><meta charset="utf-8"><body style="font-family:system-ui;padding:40px">'
            '<h1>Something went wrong</h1><p>Please go back and try again. <a href="/">Home</a></p>')
    start_response(status, headers)
    return [b"" if method == "HEAD" else body]


class ThreadedServer(ThreadingMixIn, WSGIServer):
    daemon_threads = True


class QuietHandler(WSGIRequestHandler):
    def log_message(self, fmt, *args):  # only print errors
        if len(args) > 1 and str(args[1])[:1] in "45":
            super().log_message(fmt, *args)


def main():
    port = int(os.environ.get("PORT", "8000"))
    host = os.environ.get("HOST", "0.0.0.0")
    with LOCK:
        load()  # creates the data file with sample data on first run
    server = make_server(host, port, app, server_class=ThreadedServer, handler_class=QuietHandler)
    url = f"http://localhost:{port}"
    print(f"{APP_NAME} is running at {url}  (press Ctrl+C to stop)")
    print(f"Data file: {DATA_FILE}")
    if "PORT" not in os.environ and not os.environ.get("NO_BROWSER"):
        threading.Timer(1.0, lambda: webbrowser.open(url)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
