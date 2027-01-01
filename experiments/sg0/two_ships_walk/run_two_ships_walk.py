"""Two Ships Walk runner: at most 30 sequential DeepSeek calls via OpenRouter.

Operator-side research script, modelled on ../regge_walk/run_walk.py
(Expedition I). It does not import or modify the sg0 engine, verification
rules or historical records. One call per round, no retries, no
adjudicating model. Key is read from the repo .env (git-ignored) and is
never printed or written.

STATUS: NOT RUN. Live transport for sg0 is deliberately unavailable and
no spend was authorized when this scaffold was landed (2027-01-01).
Running it is an operator decision: set a budget, then run from this
folder with `python run_two_ships_walk.py`.
"""
import json
import re
import time
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ROUNDS = HERE / "expedition_i"
SPEC = HERE / "walk_spec.md"
MODEL = "deepseek/deepseek-v4.1-flash-1214"
MAX_CALLS = 30
BUDGET_USD = 0.0  # operator must lift this before any call is made
MAX_TOKENS = 393216
PRICE_PER_TOKEN_UPPER = 0.25e-6
LEDGER_CAP = 6000

HEADER = """You are playing the Anomalon Symbol Game.

EXPERIMENT: TWO SHIPS WALK (autonomous, bounded, AuthorityEffect: None)

Purpose: one combined record of clock readings, transported spin and
Bell outcomes, joined on one trial-ID schedule, and the question whether
any such record separates the flat-space and fixed-circuit explanations
from every classical-carrier account. Do not presuppose the answer.
Fences: no quantum carrier may be posited; Hilbert space is bookkeeping,
not a place; holonomy is not curvature; imported structure is a priced
Term, never a derivation; exact rationals only in finite checks; ships
carry no people.

OUTPUT FORMAT: free-form mathematics first, then end the reply with
exactly one fenced ```json block (the RECORD) with keys:
 "round": round id,
 "selected_lift": {"name","obstruction","structure","retained",
   "obligation","cost","assumptions":[...]} or null,
 "alternative_lifts": [{"name","why_not_selected"}],
 "new_terms": [str],
 "claims": [{"id","status","text"}] with status in
   PROVED, CHECKED, ASSUMED, CONJECTURE, UNRESOLVED,
 "countermodels": [str],
 "operads": [{"name","scope","evidence","open_obligations"}],
 "antibodies": [{"name","scope","evidence","open_obligations"}],
 "move_class": one of obstruction_removal, structure_construction,
   neither, ambiguous,
 "move_class_note": str,
 "ledger_line": one line, at most 300 characters,
 "open_obligations": [str],
 "next_prompt": next step's task text, at most 2500 characters. Where
   it conflicts with the phase goal in walk_spec.md, the phase goal
   governs and the conflict is recorded as an antibody instance.
"""


def step_tasks():
    """Parse the TS-NNN tasks out of walk_spec.md (Phase sections)."""
    text = SPEC.read_text()
    tasks = {}
    for m in re.finditer(r"- \*\*(TS-\d{3})\.\*\* (.*?)(?=\n- \*\*TS-|\n## |\Z)",
                         text, re.S):
        tasks[m.group(1)] = " ".join(m.group(2).split())
    seed = re.search(r"\*\*Seed record \(given to TS-001 verbatim\)\.\*\* (.*?)\n\n",
                     text, re.S)
    if seed and "TS-001" in tasks:
        tasks["TS-001"] = ("SEED RECORD: " + " ".join(seed.group(1).split())
                           + "\n\n" + tasks["TS-001"])
    return tasks


def load_key():
    env = ROOT / ".env"
    for line in env.read_text().splitlines():
        if line.startswith("OPENROUTER_API_KEY="):
            return line.split("=", 1)[1].strip()
    raise SystemExit("OPENROUTER_API_KEY not found in repo .env")


def call(key, prompt):
    body = json.dumps({
        "model": MODEL,
        "messages": [{"role": "user", "content": prompt}],
        "max_tokens": MAX_TOKENS,
        "reasoning": {"effort": "high"},
    }).encode()
    req = urllib.request.Request(
        "https://openrouter.ai/api/v1/chat/completions", data=body,
        headers={"Authorization": f"Bearer {key}",
                 "Content-Type": "application/json"})
    with urllib.request.urlopen(req) as resp:
        return json.loads(resp.read())


def main():
    if BUDGET_USD <= 0:
        raise SystemExit("BUDGET_USD is 0: operator must set a spend limit "
                         "before this walk runs. Nothing was called.")
    tasks = step_tasks()
    if len(tasks) != 30:
        raise SystemExit(f"walk_spec.md yielded {len(tasks)} tasks, need 30")
    key = load_key()
    ROUNDS.mkdir(exist_ok=True)
    ledger, spent, rounds = [], 0.0, []
    carried_prompt = None
    for n in range(1, MAX_CALLS + 1):
        rid = f"TS-{n:03d}"
        task = carried_prompt or tasks[rid]
        carried = ("COMPACT LEDGER (full records preserved on disk, "
                   "not resent):\n" + "\n".join(ledger))[-LEDGER_CAP:]
        if n == 1:
            carried = "COMPACT LEDGER: (empty: first round)"
        prompt = f"{HEADER}\n---\n{carried}\n---\nROUND {rid}\n\n{task}"
        out_dir = ROUNDS / rid
        out_dir.mkdir(exist_ok=True)
        (out_dir / "prompt.txt").write_text(prompt)
        t0 = time.time()
        try:
            raw = call(key, prompt)
        except Exception as exc:  # transport error: stop, no retry
            (out_dir / "error.txt").write_text(str(exc))
            break
        (out_dir / "raw.json").write_text(
            json.dumps(raw, indent=1, ensure_ascii=False))
        content = raw["choices"][0]["message"]["content"]
        (out_dir / "response.md").write_text(content)
        usage = raw.get("usage", {})
        cost = (usage.get("total_tokens", 0)) * PRICE_PER_TOKEN_UPPER
        spent += cost
        record, move_class = None, None
        m = re.findall(r"```json\n(.*?)```", content, re.S)
        if m:
            try:
                record = json.loads(m[-1])
                move_class = record.get("move_class")
                (out_dir / "record.json").write_text(
                    json.dumps(record, indent=1, ensure_ascii=False))
                ledger.append(record.get("ledger_line", "")[:300])
                carried_prompt = record.get("next_prompt")
            except json.JSONDecodeError:
                record = None
        row = {"round": rid,
               "finish": raw["choices"][0].get("finish_reason"),
               "prompt_tokens": usage.get("prompt_tokens"),
               "completion_tokens": usage.get("completion_tokens"),
               "reasoning_tokens": (usage.get("completion_tokens_details")
                                    or {}).get("reasoning_tokens"),
               "cost_upper_usd": cost,
               "latency_s": round(time.time() - t0, 1),
               "record_parsed": record is not None,
               "move_class": move_class,
               "lift": ((record or {}).get("selected_lift") or {}).get("name")}
        (out_dir / "usage.json").write_text(
            json.dumps(row, indent=1, ensure_ascii=False))
        rounds.append(row)
        if spent > BUDGET_USD or row["finish"] != "stop" or record is None:
            break
    (HERE / "summary.json").write_text(json.dumps(
        {"model": MODEL, "spent_usd_upper": spent, "rounds": rounds},
        indent=1, ensure_ascii=False))


if __name__ == "__main__":
    main()
