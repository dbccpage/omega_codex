"""Regge Walk runner: at most 30 sequential DeepSeek calls via OpenRouter.

Operator-side research script. It does not import or modify the sg0 engine,
verification rules or historical records. One call per round, no retries,
no adjudicating model. Key is read from the repo .env (git-ignored) and is
never printed or written.
"""
import json
import re
import sys
import time
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parents[4] / "regge_walk"
ROOT = HERE.parents[2]
ROUNDS = HERE / "rounds"
MODEL = "deepseek/deepseek-v4.1-flash-1214"
MAX_CALLS = 30
BUDGET_USD = 100.0  # operator lifted the USD 0.20 cap on request; max_tokens is still bounded
MAX_TOKENS = 393216  # model max_completion_tokens per OpenRouter /models
PRICE_PER_TOKEN_UPPER = 0.25e-6
RESUME_FROM = 7
LEDGER_CAP = 6000

HEADER = """You are playing the Anomalon Symbol Game.

EXPERIMENT: REGGE WALK (autonomous, bounded, AuthorityEffect: None)

Purpose: investigate the emergence of geometric, algebraic and eventually physical structures from witnessed distinctions and explicitly declared comparison records. Do not presuppose the destination.
Do not assume: ambient space or time, Euclidean geometry, metric, manifold, dimension of physical space, curvature, connection, Hilbert space, gauge group, quantum mechanics, general relativity. A finite symbolic encoding is a presentation of records, not evidence of an ontological container.

RULES:
1. Attempt to resolve a witnessed obstruction using existing structure.
2. If existing structure is inadequate, propose 2-4 alternative structural lifts, compare their mathematical costs and retained distinctions, and select the least sufficient justified lift. Record every newly introduced assumption.
3. A selected lift is not automatically a derived result. Mark it SELECTED-LIFT and state its verification obligation. You may execute a lift you selected in this round and report what follows, but never silently.
Every lift contains: obstruction, additional structure, retained distinctions, verification obligation, mathematical cost, external assumptions introduced.
Do not confuse: consistency with physical truth, algebraic curvature with geometric curvature, a closed cycle with a filled face, a gauge transformation with an arbitrary change of presentation, a mathematical analogy with a physical derivation.
You may not modify the engine, its verification rules, or historical records. No Lean; use symbolic reasoning, finite examples and exact Python. Classify claims: PROVED, CHECKED, ASSUMED, CONJECTURE, UNRESOLVED.

R1/R2 CLASSIFICATION TEST: investigate whether every legitimate progress operation reduces to R1 (remove an obstruction) or R2 (build structure). Actively seek counterexamples; do not make it true by definition. Each round give move_class in {obstruction_removal, structure_construction, neither, ambiguous}. An operation in neither class is a candidate additional rule. If the classes collapse into each other, explain why.

LONG-HORIZON: discrete geometry, curvature, transport, connections, symmetry, gauge structure. Investigate whether U(1), SU(2), SU(3) emerge naturally; do not introduce them merely because they are targets. Reaching names or representations is not a derivation of physical theory. Failure to reach the destination is an acceptable result; a justified new obstruction is an acquisition.
Mine reusable operads and antibodies; state scope, evidence, unresolved obligations. Never declare one universally valid from a limited successful application.

OUTPUT FORMAT: free-form mathematics first, then end the reply with exactly one fenced ```json block (the RECORD) with keys:
 "round": round id,
 "selected_lift": {"name","obstruction","structure","retained","obligation","cost","assumptions":[...]} or null,
 "alternative_lifts": [{"name","why_not_selected"}],
 "new_terms": [str],
 "claims": [{"id","status","text"}],
 "countermodels": [str],
 "operads": [{"name","scope","evidence","open_obligations"}],
 "antibodies": [{"name","scope","evidence","open_obligations"}],
 "move_class": one of the four values,
 "move_class_note": str,
 "ledger_line": one line, at most 300 characters, summarising this round,
 "open_obligations": [str],
 "next_prompt": the next-generation symbolic prompt (self-contained task text for the next round; it will be sent together with this fixed header and the compact ledger; at most 2500 characters).
"""

RW001_TASK = """RW-001: FROM COMPARISON LOOP TO GEOMETRIC OBSTRUCTION

INITIAL RECORDS:
Three distinguishable marks: A B C
Three directed rational comparison records: AB = 1, BC = 1, CA = 1
Supplied mathematical terms, not derived physical laws: reversal changes the comparison sign; consecutive comparisons admit addition.
No metric, geometric surface, embedding or physical interpretation is supplied.

TASK 1: Determine exactly what follows from these records. Separate witnessed distinctions, supplied algebraic terms, derived invariants and unresolved interpretations.
TASK 2: Investigate the obstruction to expressing all three comparison records as differences of local potentials c(x,y) = s(y) - s(x). Is the obstruction invariant under changes of potential? Give an exact finite certificate.
TASK 3: Is the obstruction sufficient to establish geometric curvature? Construct distinguishable completions that preserve the records but support different interpretations. Do not import a geometric carrier merely to obtain a desired result.
TASK 4: Identify the next genuinely necessary distinction. Propose alternative lifts; determine which structure is necessary for which demand; reject unnecessary structure.
TASK 5: Return strongest derived result, explicit obstruction, small Python certificate, lift menu, recommended lift with justification, at most one new operad, at most one new antibody, and the next-generation prompt.
"""


def key() -> str:
    for line in (ROOT / ".env").read_text(encoding="utf-8").splitlines():
        if line.startswith("OPENROUTER_API_KEY="):
            return line.split("=", 1)[1].strip().strip('"')
    raise SystemExit("no OPENROUTER_API_KEY")


def call(api_key: str, prompt: str, max_tokens: int):
    body = json.dumps({
        "model": MODEL,
        "messages": [{"role": "user", "content": prompt}],
        "max_tokens": max_tokens,
        "reasoning": {"effort": "high"},
        "usage": {"include": True},
    }).encode()
    req = urllib.request.Request(
        "https://openrouter.ai/api/v1/chat/completions", data=body,
        headers={"Authorization": f"Bearer {api_key}", "Content-Type": "application/json"})
    t0 = time.time()
    with urllib.request.urlopen(req, timeout=900) as r:
        raw = json.loads(r.read())
    return raw, time.time() - t0


def parse_record(text: str):
    blocks = re.findall(r"```json\s*(\{.*?\})\s*```", text, flags=re.S)
    for b in reversed(blocks):
        try:
            return json.loads(b)
        except json.JSONDecodeError:
            continue
    return None


def ledger_text(ledger: list) -> str:
    lines = []
    for e in ledger:
        lines.append(f"{e['round']} [{e.get('move_class','?')}] lift={e.get('lift','-')}: {e['line']} (full: rounds/{e['round']}/)")
    text = "\n".join(lines)
    if len(text) > LEDGER_CAP:
        text = "(older lines truncated; see rounds/)\n" + text[-LEDGER_CAP:]
    return text


def main():
    ROUNDS.mkdir(exist_ok=True)
    api_key = key()
    ledger, operads, antibodies, obligations = [], {}, {}, []
    task = RW001_TASK
    spent, bad = 0.0, 0
    summary = []
    start = 1
    if RESUME_FROM > 1:
        old = json.loads((HERE / "summary.json").read_text(encoding="utf-8"))
        prior = [r for r in old["rounds"] if r.get("cost") is not None and int(r["round"][3:]) < RESUME_FROM]
        summary = list(prior)
        spent = sum(float(r["cost"]) for r in old["rounds"] if r.get("cost") is not None)
        trunc = ROUNDS / f"RW-{RESUME_FROM:03d}"
        if trunc.exists():
            trunc.rename(ROUNDS / f"RW-{RESUME_FROM:03d}_length_truncated_run1")
        for k in range(1, RESUME_FROM):
            rec = json.loads((ROUNDS / f"RW-{k:03d}" / "record.json").read_text(encoding="utf-8"))
            ledger.append({"round": f"RW-{k:03d}", "line": str(rec.get("ledger_line", ""))[:300],
                           "move_class": rec.get("move_class"), "lift": (rec.get("selected_lift") or {}).get("name")})
            for o in rec.get("operads") or []:
                operads[str(o.get("name"))] = {x: str(o.get(x))[:200] for x in ("name", "scope", "open_obligations")} | {"from": f"RW-{k:03d}"}
            for a in rec.get("antibodies") or []:
                antibodies[str(a.get("name"))] = {x: str(a.get(x))[:200] for x in ("name", "scope", "open_obligations")} | {"from": f"RW-{k:03d}"}
            obligations.extend(str(x)[:200] for x in rec.get("open_obligations") or [])
            task = str(rec["next_prompt"])[:2500]
        start = RESUME_FROM
    for n in range(start, MAX_CALLS + 1):
        rid = f"RW-{n:03d}"
        carried = (
            "COMPACT LEDGER (full records preserved on disk, not resent):\n" + (ledger_text(ledger) or "(empty: first round)")
            + "\n\nOPERADS SO FAR (scope-limited, none universal): " + json.dumps(list(operads.values()))[:1800]
            + "\n\nANTIBODIES SO FAR (scope-limited, none universal): " + json.dumps(list(antibodies.values()))[:1800]
            + "\n\nOPEN OBLIGATIONS: " + json.dumps(obligations[-12:])[:1500]
        ) if ledger else "COMPACT LEDGER: (empty: first round)"
        prompt = f"{HEADER}\n---\n{carried}\n---\nROUND {rid}\n\n{task}"
        d = ROUNDS / rid
        d.mkdir(exist_ok=True)
        (d / "prompt.txt").write_text(prompt, encoding="utf-8")
        try:
            raw, lat = call(api_key, prompt, max(1000, min(MAX_TOKENS, int((BUDGET_USD - spent) / PRICE_PER_TOKEN_UPPER))))
        except Exception as exc:  # no retry
            (d / "error.txt").write_text(repr(exc)[:2000], encoding="utf-8")
            summary.append({"round": rid, "stop": f"transport error {type(exc).__name__}"})
            print(rid, "transport error", type(exc).__name__)
            break
        (d / "raw.json").write_text(json.dumps(raw, indent=1, ensure_ascii=False), encoding="utf-8")
        ch = raw["choices"][0]
        text = ch["message"].get("content") or ""
        (d / "response.md").write_text(text, encoding="utf-8")
        u = raw.get("usage", {})
        cost = float(u.get("cost") or 0)
        spent += cost
        rec = parse_record(text)
        if rec:
            (d / "record.json").write_text(json.dumps(rec, indent=1, ensure_ascii=False), encoding="utf-8")
        row = {"round": rid, "finish": ch.get("finish_reason"), "prompt_tokens": u.get("prompt_tokens"),
               "completion_tokens": u.get("completion_tokens"),
               "reasoning_tokens": (u.get("completion_tokens_details") or {}).get("reasoning_tokens"),
               "cost": cost, "latency_s": round(lat, 1), "record_parsed": bool(rec),
               "move_class": rec.get("move_class") if rec else None,
               "lift": ((rec.get("selected_lift") or {}).get("name") if rec else None)}
        summary.append(row)
        (d / "usage.json").write_text(json.dumps(row, indent=1), encoding="utf-8")
        print(row, f"spent={spent:.4f}", flush=True)
        if not rec or not rec.get("next_prompt"):
            bad += 1
            if bad >= 2 or ch.get("finish_reason") != "stop":
                summary.append({"round": rid, "stop": "no parsable RECORD/next_prompt; cannot continue coherently"})
                break
            ledger.append({"round": rid, "line": "(no parsable record; previous task repeated)", "move_class": "ambiguous"})
            continue
        bad = 0
        ledger.append({"round": rid, "line": str(rec.get("ledger_line", ""))[:300],
                       "move_class": rec.get("move_class"), "lift": row["lift"]})
        for o in rec.get("operads") or []:
            operads[str(o.get("name"))] = {k: str(o.get(k))[:200] for k in ("name", "scope", "open_obligations")} | {"from": rid}
        for a in rec.get("antibodies") or []:
            antibodies[str(a.get("name"))] = {k: str(a.get(k))[:200] for k in ("name", "scope", "open_obligations")} | {"from": rid}
        obligations.extend(str(x)[:200] for x in rec.get("open_obligations") or [])
        task = str(rec["next_prompt"])[:2500]
        if spent >= BUDGET_USD:
            summary.append({"round": rid, "stop": f"budget cap reached ({spent:.4f})"})
            break
    (HERE / "summary.json").write_text(json.dumps({"model": MODEL, "spent_usd": round(spent, 6), "rounds": summary,
                                                   "ledger": ledger, "operads": operads, "antibodies": antibodies},
                                                  indent=1, ensure_ascii=False), encoding="utf-8")
    print("done; spent", round(spent, 4))


if __name__ == "__main__":
    sys.exit(main())
