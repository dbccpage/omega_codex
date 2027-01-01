"""Expedition II runner (RW-031..RW-040). Operator-side research script; AuthorityEffect: None.

Per walk: (1) research call producing narrative + RECORD json + CHECKER python (+ optional lean text);
(2) host executes the CHECKER under a static import/builtin allowlist (not an OS sandbox), stripped env,
temp cwd, timeout, and stores a receipt; (3) an independent evaluator call that does not see the research
narrative, only the structured record, the checker source and the host receipt.
No automatic retries. Lean is not executed. Key read from repo .env, never printed or stored.
"""
import ast
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUT = HERE / "walks"
MODEL = "deepseek/deepseek-v4.1-flash-1214"
MAX_TOKENS = 393216
PRICE_UPPER = 0.25e-6
BUDGET_USD = 5.0
CHECK_TIMEOUT = 90
ALLOWED_IMPORTS = {"itertools", "math", "fractions", "collections", "functools", "json", "sys", "typing",
                   "dataclasses", "random", "string", "re", "sympy", "numpy", "operator", "copy", "heapq"}
BANNED_NAMES = {"open", "exec", "eval", "compile", "__import__", "input", "breakpoint", "globals", "locals",
                "getattr", "setattr", "delattr", "vars", "memoryview"}

DIRECTIVE = (HERE / "directive.md").read_text(encoding="utf-8")

HOST_RULES = """HOST RULES (from the operator's runner, binding on this run):
- You are one research model. You may narrate the retinue seats, but nothing you say certifies itself. A separate evaluator call will judge your RECORD and CHECKER; the host executes your CHECKER and issues the only receipt.
- Lean is NOT executed in this run. Any Lean text you provide is UNEXECUTED and can never be CHECKED.
- Write finite abelian/cyclic groups only as Z/n (cyclic), Z^n (free of rank n) or Z; never as Z<n>. Refer to earlier claims by id instead of restating group data.
- Keep the reply self-contained. The carried state below is all you know of earlier walks; it is compact, and full records are stored outside this prompt.
"""

FORMAT = """OUTPUT FORMAT. Write the mathematics and the fifteen required items in prose first. Then provide, in this order:
1) Exactly one fenced ```python block whose first line is `# CHECKER`. It must be a self-contained finite checker using only these imports: itertools, math, fractions, collections, functools, json, sys, typing, dataclasses, random, string, re, sympy, numpy, operator, copy, heapq. No file, network, subprocess or dynamic-code use (open, eval, exec, getattr and similar are rejected). It must finish within 60 seconds, print one line `CHECK <claim_id>: PASS` or `CHECK <claim_id>: FAIL` per claim it tests, and exit nonzero if any check fails. A checker that cannot fail is worthless; include at least one negative control that should fail.
2) Optionally one fenced ```lean block (unexecuted).
3) Finally exactly one fenced ```json block (the RECORD) with keys:
 "walk": id, "demand": str, "existing_representation": str,
 "branch_A": {"summary": str, "succeeds": "yes"|"no"|"unresolved", "why": str},
 "branch_B": {"lost_distinction": str, "separating_witness": {"s": str, "t": str, "q_equal": str, "demand_differs": str}, "structure": str, "comparison_maps": str, "preserved_demands": [str], "newly_satisfied_demands": [str], "assumptions": [str], "information_lost": str, "succeeds": "yes"|"no"|"unresolved"},
 "preferred_branch": "A"|"B"|"neither"|"undecided", "preferred_reason": str,
 "seats_invoked": [{"seat": str, "finding": str}],
 "claims": [{"id": str, "status": one of PROVED CHECKED ASSUMED CONJECTURE REFUTED OPEN, "text": str, "checker_covers": bool}],
 "imports_declared": [str]  (structures you used that were supplied, not derived),
 "operads": [{"name","scope","evidence","open_obligations"}], "antibodies": [{"name","scope","evidence","open_obligations"}],
 "residuals": [str], "next_frontier": str,
 "ledger_line": at most 400 characters, with no free-text group notation other than Z/n, Z^n, Z.
"""

EVAL_HEADER = """You are an independent evaluator for a finite-mathematics research walk. You did not write the research text and you see none of its narrative. You see only: the demand, the structured RECORD, the checker source, and the host's execution receipt.
Judge strictly. Do not reward rhetoric. AuthorityEffect: None.
Decide:
- whether Branch B's separating witness really satisfies q(s)=q(t) and d(s)!=d(t) for the stated demand (check the arithmetic yourself where you can);
- whether Branch B is justified, Branch A suffices, both succeed, or neither (the directive: if both succeed prefer the less structurally demanding unless another admitted demand separates them);
- for each claim, the status you assign. PROVED requires a valid argument visible in the RECORD; CHECKED requires that the checker covers the claim AND the receipt is EXECUTED_PASS AND the checker is non-trivial; otherwise ASSUMED/CONJECTURE/OPEN; REFUTED if the record or receipt contradicts it;
- whether the checker is trivial (cannot fail, tests only tautologies, or the negative control is missing);
- violations of these antibodies: AB-BASIN, AB-NOVELTY, AB-IMPORT, AB-DEMAND-DRIFT, AB-FAKE-ESCAPE, AB-NECESSITY, AB-UNDERDETERMINATION, AB-UNIFICATION.
Reply with a short justification, then exactly one fenced ```json block:
{"separating_witness_valid": true|false|"unresolved", "branch_verdict": "A_suffices"|"B_justified"|"both_succeed"|"neither"|"unresolved", "preferred_branch": "A"|"B"|"neither"|"undecided",
 "claims": [{"id": str, "assigned_status": str, "reason": str}],
 "checker_assessment": "non_trivial"|"trivial"|"partial"|"absent"|"failed",
 "antibody_violations": [{"id": str, "reason": str}],
 "additional_residuals": [str], "summary": at most 300 characters}
"""


def key() -> str:
    for line in (ROOT / ".env").read_text(encoding="utf-8").splitlines():
        if line.startswith("OPENROUTER_API_KEY="):
            return line.split("=", 1)[1].strip().strip('"')
    raise SystemExit("no OPENROUTER_API_KEY")


def call(api_key: str, prompt: str, max_tokens: int):
    body = json.dumps({"model": MODEL, "messages": [{"role": "user", "content": prompt}],
                       "max_tokens": max_tokens, "reasoning": {"effort": "high"},
                       "usage": {"include": True}}).encode()
    req = urllib.request.Request("https://openrouter.ai/api/v1/chat/completions", data=body,
                                 headers={"Authorization": f"Bearer {api_key}", "Content-Type": "application/json"})
    t0 = time.time()
    with urllib.request.urlopen(req, timeout=1800) as r:
        raw = json.loads(r.read())
    return raw, time.time() - t0


def fenced(text: str, lang: str):
    return re.findall(rf"```{lang}\s*\n(.*?)```", text, flags=re.S)


def parse_record(text: str):
    for b in reversed(fenced(text, "json")):
        try:
            return json.loads(b)
        except json.JSONDecodeError:
            continue
    return None


def extract_checker(text: str):
    for b in fenced(text, "python"):
        if b.lstrip().startswith("# CHECKER"):
            return b
    return None


def static_scan(src: str):
    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        return f"SYNTAX_ERROR: {exc}"
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] not in ALLOWED_IMPORTS:
                    return f"REJECTED_IMPORT: {a.name}"
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                return f"REJECTED_IMPORT: {node.module}"
        elif isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            return f"REJECTED_NAME: {node.id}"
        elif isinstance(node, ast.Attribute) and node.attr.startswith("__"):
            return f"REJECTED_DUNDER_ATTRIBUTE: {node.attr}"
    return None


def run_checker(src):
    if src is None:
        return {"status": "NO_CHECKER"}
    sha = hashlib.sha256(src.encode()).hexdigest()
    bad = static_scan(src)
    if bad:
        return {"status": "REJECTED_BY_HOST_SCAN", "detail": bad, "sha256": sha}
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "checker.py"
        p.write_text(src, encoding="utf-8")
        env = {"PATH": os.environ.get("PATH", ""), "SYSTEMROOT": os.environ.get("SYSTEMROOT", ""), "PYTHONIOENCODING": "utf-8"}
        t0 = time.time()
        try:
            r = subprocess.run([sys.executable, "-I", str(p)], cwd=td, env=env, capture_output=True,
                               text=True, timeout=CHECK_TIMEOUT, encoding="utf-8", errors="replace")
        except subprocess.TimeoutExpired:
            return {"status": "TIMEOUT", "sha256": sha, "seconds": CHECK_TIMEOUT}
    out = r.stdout
    passes = re.findall(r"^CHECK (\S+): PASS", out, flags=re.M)
    fails = re.findall(r"^CHECK (\S+): FAIL", out, flags=re.M)
    status = "EXECUTED_PASS" if r.returncode == 0 and passes and not fails else "EXECUTED_FAIL"
    return {"status": status, "exit_code": r.returncode, "sha256": sha, "seconds": round(time.time() - t0, 2),
            "pass_ids": passes, "fail_ids": fails, "stdout": out[-4000:], "stderr": r.stderr[-1500:],
            "python": sys.version.split()[0], "note": "static allowlist scan plus stripped env; not an OS sandbox"}


def specs():
    text = DIRECTIVE
    start = text.index("## IV. Walk sequence")
    end = text.index("## V. Woland's retinue")
    seq = text[start:end]
    parts = re.split(r"(?m)^### (RW-0\d\d) — ", seq)
    d = {}
    for i in range(1, len(parts), 2):
        d[parts[i]] = f"{parts[i]} — " + parts[i + 1].strip()
    common = text[:start] + text[end:]
    return common, d


def inherited_digest():
    s = json.loads((HERE.parent / "summary.json").read_text(encoding="utf-8"))
    lines = [f"{e['round']}: {e['line']}" for e in s["ledger"]]
    caveats = (
        "CAVEATS ON THE INHERITED STATE (recorded by the operator, not by the earlier model): none of RW-001..RW-030 was host-verified; "
        "the move-class labels were self-graded by the model; the ledger line for RW-006 wrote the group Z^3 as Z3 and several lines used bare Z<n> for Z/n (Z<n> must be read as Z/n unless stated); "
        "RW-018..RW-030 refer to numeric data c1..c8 and a value E that were never defined in the carried ledger, so those rounds are not reproducible from the ledger; "
        "no round introduced transport between different marks, angle data, a second carrier or any geometry; U(1), SU(2), SU(3) were not derived; "
        "the walk stayed in integral cellular homology, then finite abelian cokernel classification."
    )
    core = ("Strongest inherited content (model claims): records AB=BC=CA=1 over Q have cycle sum 3, so no potential s with c(x,y)=s(y)-s(x) exists; "
            "a Z-cover realizes a potential with monodromy; a formal face attached to the cycle has defect 3 and is not a metric/curvature claim; "
            "raw versus primitive (gcd-normalized) defects differ; reduction mod m can hide primitive classes; Smith normal form of the face matrix does not by itself determine the cokernel after added columns. "
            "Representation used so far: a 1-complex of marks and directed rational/integer comparison records with cycle sums and integral cellular (co)homology of attached faces.")
    return core + "\n\n" + caveats + "\n\nINHERITED LEDGER LINES:\n" + "\n".join(lines)


def state_text(state):
    verified = state["verified"][-40:]
    t = "EXPEDITION STATE (evaluator-assigned statuses only; full records in walks/RW-NNN/):\n"
    t += "\n".join(f"{w['walk']}: verdict={w['verdict']} checker={w['checker']} | {w['summary']}" for w in state["walks"]) or "(no expedition walks yet)"
    t += "\nVERIFIED/ASSIGNED CLAIMS:\n" + ("\n".join(verified) or "(none)")
    t += "\nOPEN RESIDUALS:\n" + ("\n".join(state["residuals"][-20:]) or "(none)")
    t += "\nOPERADS: " + "; ".join(state["operads"][-30:]) + "\nANTIBODIES: " + "; ".join(state["antibodies"][-30:])
    t += "\nFRONTIER PROPOSED BY PREVIOUS WALK: " + state["frontier"]
    return t[:9000]


def main():
    OUT.mkdir(exist_ok=True)
    common, walks = specs()
    digest = inherited_digest()
    api_key = key()
    state = {"walks": [], "verified": [], "residuals": [], "operads": [], "antibodies": [], "frontier": "(none; start with RW-031 as specified)"}
    spent, bad = 0.0, 0
    summary = []
    for n in range(31, 41):
        wid = f"RW-{n:03d}"
        d = OUT / wid
        d.mkdir(exist_ok=True)
        done = d / "eval.json"
        if done.exists():
            rec = json.loads((d / "record.json").read_text(encoding="utf-8"))
            ev = json.loads(done.read_text(encoding="utf-8"))
            rc = json.loads((d / "receipt.json").read_text(encoding="utf-8"))
            u = json.loads((d / "usage.json").read_text(encoding="utf-8"))
            spent += sum(x.get("cost", 0) for x in u.get("calls", []))
            summary.append(u)
        else:
            prompt = "\n\n".join([common, HOST_RULES, "INHERITED STATE FROM RW-001..RW-030:\n" + digest, state_text(state),
                                  "CURRENT WALK SPECIFICATION:\n" + walks[wid], FORMAT])
            (d / "prompt_main.txt").write_text(prompt, encoding="utf-8")
            calls = []
            try:
                raw, lat = call(api_key, prompt, max(2000, min(MAX_TOKENS, int((BUDGET_USD - spent) / PRICE_UPPER))))
            except Exception as exc:
                (d / "error.txt").write_text(repr(exc)[:2000], encoding="utf-8")
                summary.append({"walk": wid, "stop": f"transport error {type(exc).__name__}"})
                break
            (d / "raw_main.json").write_text(json.dumps(raw, indent=1, ensure_ascii=False), encoding="utf-8")
            text = raw["choices"][0]["message"].get("content") or ""
            (d / "response_main.md").write_text(text, encoding="utf-8")
            u1 = raw.get("usage", {})
            calls.append({"call": "research", "finish": raw["choices"][0].get("finish_reason"), "cost": float(u1.get("cost") or 0),
                          "prompt_tokens": u1.get("prompt_tokens"), "completion_tokens": u1.get("completion_tokens"),
                          "reasoning_tokens": (u1.get("completion_tokens_details") or {}).get("reasoning_tokens"), "latency_s": round(lat, 1)})
            spent += calls[-1]["cost"]
            rec = parse_record(text)
            src = extract_checker(text)
            lean = fenced(text, "lean")
            if src:
                (d / "checker.py").write_text(src, encoding="utf-8")
            if lean:
                (d / "unexecuted.lean").write_text("\n".join(lean), encoding="utf-8")
            rc = run_checker(src)
            rc["lean"] = "UNEXECUTED" if lean else "NONE_PROVIDED"
            (d / "receipt.json").write_text(json.dumps(rc, indent=1), encoding="utf-8")
            if rec:
                (d / "record.json").write_text(json.dumps(rec, indent=1, ensure_ascii=False), encoding="utf-8")
            if not rec:
                bad += 1
                (d / "record.json").write_text("{}", encoding="utf-8")
                (d / "eval.json").write_text(json.dumps({"skipped": "no parsable RECORD", "branch_verdict": "unresolved", "claims": [], "summary": "research reply had no parsable RECORD"}), encoding="utf-8")
                u = {"walk": wid, "calls": calls, "record_parsed": False, "checker": rc["status"]}
                (d / "usage.json").write_text(json.dumps(u, indent=1), encoding="utf-8")
                summary.append(u)
                print(wid, "no record", flush=True)
                state["walks"].append({"walk": wid, "verdict": "no_record", "checker": rc["status"], "summary": "no parsable RECORD; finish=" + str(calls[0]["finish"])})
                if bad >= 2 or calls[0]["finish"] != "stop":
                    summary.append({"walk": wid, "stop": "two failures or truncated"})
                    break
                continue
            bad = 0
            ev_prompt = "\n\n".join([EVAL_HEADER, "WALK SPEC:\n" + walks[wid], "RECORD:\n" + json.dumps(rec, ensure_ascii=False)[:30000],
                                     "CHECKER SOURCE:\n" + (src or "(none)"), "HOST RECEIPT:\n" + json.dumps(rc, ensure_ascii=False)[:6000]])
            (d / "prompt_eval.txt").write_text(ev_prompt, encoding="utf-8")
            try:
                raw2, lat2 = call(api_key, ev_prompt, max(2000, min(MAX_TOKENS, int((BUDGET_USD - spent) / PRICE_UPPER))))
            except Exception as exc:
                (d / "error_eval.txt").write_text(repr(exc)[:2000], encoding="utf-8")
                summary.append({"walk": wid, "stop": f"eval transport error {type(exc).__name__}"})
                break
            (d / "raw_eval.json").write_text(json.dumps(raw2, indent=1, ensure_ascii=False), encoding="utf-8")
            t2 = raw2["choices"][0]["message"].get("content") or ""
            (d / "response_eval.md").write_text(t2, encoding="utf-8")
            u2 = raw2.get("usage", {})
            calls.append({"call": "evaluator", "finish": raw2["choices"][0].get("finish_reason"), "cost": float(u2.get("cost") or 0),
                          "prompt_tokens": u2.get("prompt_tokens"), "completion_tokens": u2.get("completion_tokens"),
                          "reasoning_tokens": (u2.get("completion_tokens_details") or {}).get("reasoning_tokens"), "latency_s": round(lat2, 1)})
            spent += calls[-1]["cost"]
            ev = parse_record(t2) or {"branch_verdict": "unresolved", "claims": [], "summary": "evaluator reply had no parsable verdict",
                                      "checker_assessment": "absent"}
            for c in ev.get("claims", []):
                if c.get("assigned_status") == "CHECKED" and rc["status"] != "EXECUTED_PASS":
                    c["assigned_status"] = "OPEN"
                    c["reason"] = "host downgrade: CHECKED requires EXECUTED_PASS receipt. " + str(c.get("reason", ""))
            (d / "eval.json").write_text(json.dumps(ev, indent=1, ensure_ascii=False), encoding="utf-8")
            u = {"walk": wid, "calls": calls, "record_parsed": True, "checker": rc["status"], "branch_verdict": ev.get("branch_verdict"),
                 "separating_witness_valid": ev.get("separating_witness_valid"), "checker_assessment": ev.get("checker_assessment")}
            (d / "usage.json").write_text(json.dumps(u, indent=1), encoding="utf-8")
            summary.append(u)
            print(wid, u["checker"], u["branch_verdict"], f"spent={spent:.3f}", flush=True)
        lid = {c["id"]: c for c in rec.get("claims", [])} if rec else {}
        state["walks"].append({"walk": wid, "verdict": ev.get("branch_verdict"), "checker": rc["status"],
                               "summary": (str(rec.get("ledger_line", ""))[:400] + " || EVAL: " + str(ev.get("summary", ""))[:300]) if rec else ev.get("summary", "")})
        for c in ev.get("claims", []):
            t = str(lid.get(c.get("id"), {}).get("text", ""))[:160]
            state["verified"].append(f"{wid}.{c.get('id')} [{c.get('assigned_status')}] {t}")
        state["residuals"].extend(str(x)[:200] for x in (rec.get("residuals", []) if rec else []) + ev.get("additional_residuals", []))
        state["operads"].extend(str(o.get("name")) for o in (rec.get("operads", []) if rec else []))
        state["antibodies"].extend(str(o.get("name")) for o in (rec.get("antibodies", []) if rec else []))
        if rec and rec.get("next_frontier"):
            state["frontier"] = str(rec["next_frontier"])[:1200]
    (HERE / "summary.json").write_text(json.dumps({"model": MODEL, "spent_usd": round(spent, 5), "walks": summary, "state": state},
                                                  indent=1, ensure_ascii=False), encoding="utf-8")
    print("done; spent", round(spent, 4))


if __name__ == "__main__":
    sys.exit(main())

