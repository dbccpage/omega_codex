"""A/B/C context experiment on the local llama.cpp server only.

Conditions (same model, same output budget, same problems):
  A  demand alone
  B  demand + operad context pack
  C  demand + operad context pack + antibody context pack

Transport: http://127.0.0.1:9931 only. No paid provider, no retries, no
reasoning. Each call records a receipt with SHA-256 of the prompt and reply.
Ground truth is brute force over a finite set, so verification is exact.

Usage (from this folder):
  python abc_local.py --cycle --out ./abc_cycle_001
  python abc_local.py --rounds 5 --out ./abc_rounds_001
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path

URL = "http://127.0.0.1:9931/v1/chat/completions"
MODEL = "mradermacher/QVikhr-3-4B-Instruction-GGUF:Q3_K_S"
MAX_TOKENS = 384          # fixed output budget, identical for A, B and C
TIMEOUT = 180             # seconds per call
TEMPERATURE = 0.0

# Finite demand instances: all x in Z/nZ with x^k == x (mod n).
PROBLEMS = [
    {"id": "P1", "n": 7, "k": 3},
    {"id": "P2", "n": 9, "k": 3},
    {"id": "P3", "n": 10, "k": 5},
    {"id": "P4", "n": 12, "k": 3},
    {"id": "P5", "n": 8, "k": 3},
]

OPERAD_PACK = """Operad context (finite-residue checks).
- A check is a composition of a named operation with typed inputs and one output.
- Residue operation: reduce(x, n) = x mod n, values in {0, ..., n-1}.
- Power operation: pow(x, k, n) = x^k mod n, composed after reduce.
- Equality operation: eq(a, b, n) holds iff a mod n == b mod n.
- A solution set is the set of inputs whose composed check holds over the whole domain.
- Composition order matters: reduce before pow gives the same residue as pow before reduce for integers.
"""

ANTIBODY_PACK = """Antibody context (previously refuted patterns; do not repeat them).
- Antibody A1: listing only nonzero inputs. Zero is a domain element and must be tested.
- Antibody A2: testing only small integers without reducing mod n. Residues must be taken in {0,...,n-1}.
- Antibody A3: claiming a solution because x^k equals x as integers. Only congruence mod n counts.
- Antibody A4: stopping the domain scan early. Every element of {0,...,n-1} must be checked.
"""


def truth(n: int, k: int) -> list[int]:
    return [x for x in range(n) if pow(x, k, n) == x % n]


def demand(p: dict) -> str:
    return (f"Find every integer x with 0 <= x <= {p['n'] - 1} such that x^{p['k']} ≡ x (mod {p['n']}). "
            "Think briefly, then end with one final line exactly of the form:\n"
            "ANSWER: [comma-separated list of x]\n"
            "Give no other text on that line.")


def build_prompt(cond: str, p: dict) -> str:
    parts = []
    if cond in ("B", "C"):
        parts.append(OPERAD_PACK)
    if cond == "C":
        parts.append(ANTIBODY_PACK)
    parts.append(demand(p))
    return "\n".join(parts) + " /no_think"


# Brackets are optional: the model answers "ANSWER: 0,1,6" as often as "ANSWER: [0,1,6]".
ANSWER_RE = re.compile(r"ANSWER:[ \t]*\[?([0-9, \t]*)\]?[ \t]*$", re.M)


def parse(text: str) -> list[int] | None:
    text = re.sub(r"<think>.*?</think>", "", text, flags=re.S)
    matches = ANSWER_RE.findall(text)
    if not matches:
        return None
    body = matches[-1].strip()
    if body == "":
        return []
    try:
        return sorted(int(t.strip()) for t in body.split(",") if t.strip())
    except ValueError:
        return None


def sha(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def call(prompt: str) -> dict:
    body = {
        "model": MODEL,
        "messages": [{"role": "user", "content": prompt}],
        "max_tokens": MAX_TOKENS,
        "temperature": TEMPERATURE,
        "chat_template_kwargs": {"enable_thinking": False},
    }
    req = urllib.request.Request(URL, data=json.dumps(body).encode("utf-8"),
                                 headers={"Content-Type": "application/json"}, method="POST")
    start = time.perf_counter()
    try:
        with urllib.request.urlopen(req, timeout=TIMEOUT) as r:
            raw = json.loads(r.read().decode("utf-8"))
        err = None
    except (urllib.error.URLError, TimeoutError, OSError, ValueError) as e:
        raw, err = None, type(e).__name__
    return {"raw": raw, "error": err, "seconds": round(time.perf_counter() - start, 2)}


def run_one(out: Path, cond: str, p: dict, ledger: Path) -> dict:
    prompt = build_prompt(cond, p)
    want = truth(p["n"], p["k"])
    got = call(prompt)
    row = {"at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "cond": cond, "problem": p["id"],
           "n": p["n"], "k": p["k"], "prompt_sha256": sha(prompt), "truth": want,
           "max_tokens": MAX_TOKENS, "seconds": got["seconds"]}
    if got["error"]:
        row.update(status="TRANSPORT_FAILED", error=got["error"], reply_sha256=None, reply=None)
    else:
        choice = got["raw"]["choices"][0]
        text = choice["message"]["content"] or ""
        usage = got["raw"].get("usage") or {}
        row.update(reply=text, reply_sha256=sha(text), finish=choice.get("finish_reason"),
                   tokens_in=usage.get("prompt_tokens"), tokens_out=usage.get("completion_tokens"))
        answer = parse(text)
        if choice.get("finish_reason") == "length":
            row["status"] = "LENGTH_CUT"
        elif answer is None:
            row["status"] = "MALFORMED"
        elif answer == want:
            row.update(status="VERIFIED", answer=answer)
        else:
            row.update(status="WRONG", answer=answer)
    with open(ledger, "a", encoding="utf-8", newline="\n") as f:
        f.write(json.dumps(row, ensure_ascii=False) + "\n")
        f.flush()
        os.fsync(f.fileno())
    return row


def verify_receipts(ledger: Path) -> dict:
    """Replay: recompute the reply hash and re-check each answer against brute force."""
    bad, n = [], 0
    for line in ledger.read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        n += 1
        if r.get("reply") is not None and sha(r["reply"]) != r["reply_sha256"]:
            bad.append((r["cond"], r["problem"], "reply hash mismatch"))
        if r["status"] == "VERIFIED" and r["answer"] != truth(r["n"], r["k"]):
            bad.append((r["cond"], r["problem"], "verified answer does not replay"))
        if sha(build_prompt(r["cond"], {"id": r["problem"], "n": r["n"], "k": r["k"]})) != r["prompt_sha256"]:
            bad.append((r["cond"], r["problem"], "prompt hash mismatch"))
    return {"rows": n, "replay_failures": bad}


def summarize(ledger: Path) -> dict:
    rows = [json.loads(l) for l in ledger.read_text(encoding="utf-8").splitlines()]
    out = {}
    for c in ("A", "B", "C"):
        rs = [r for r in rows if r["cond"] == c]
        if not rs:
            continue
        lat = sorted(r["seconds"] for r in rs)
        out[c] = {
            "calls": len(rs),
            "verified": sum(r["status"] == "VERIFIED" for r in rs),
            "failed": sum(r["status"] != "VERIFIED" for r in rs),
            "statuses": {s: sum(r["status"] == s for r in rs) for s in sorted({r["status"] for r in rs})},
            "median_latency_s": lat[len(lat) // 2],
            "mean_tokens_out": round(sum((r.get("tokens_out") or 0) for r in rs) / len(rs), 1),
            "mean_tokens_in": round(sum((r.get("tokens_in") or 0) for r in rs) / len(rs), 1),
        }
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cycle", action="store_true", help="one problem, condition A, then replay")
    ap.add_argument("--rounds", type=int, default=0, help="run A, B, C on this many problems")
    ap.add_argument("--out", required=True)
    a = ap.parse_args(argv)
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    ledger = out / "receipts.jsonl"
    if a.cycle:
        row = run_one(out, "A", PROBLEMS[0], ledger)
        print(json.dumps({k: row[k] for k in ("cond", "problem", "status", "seconds", "tokens_out")}))
    if a.rounds:
        for p in PROBLEMS[:a.rounds]:
            for c in ("A", "B", "C"):
                row = run_one(out, c, p, ledger)
                print(json.dumps({k: row.get(k) for k in ("cond", "problem", "status", "seconds", "tokens_out")}),
                      flush=True)
    rep = verify_receipts(ledger)
    summ = summarize(ledger)
    (out / "summary.json").write_text(json.dumps({"replay": rep, "summary": summ}, indent=2), encoding="utf-8")
    print(json.dumps({"replay": rep, "summary": summ}, indent=2))
    return 0 if not rep["replay_failures"] else 1


if __name__ == "__main__":
    sys.exit(main())
