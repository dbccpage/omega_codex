#!/usr/bin/env python3
"""Sample several code answers per prompt and record what differs between them.

usage: ladder_run.py gen|choices PROMPT_DIR OUT_DIR [--k 8] [--cap-usd 5]
       ladder_run.py check|test OUT_DIR CRATE_DIR

gen      k answers per prompt at temperature 1 (paid)
choices  one closed-choice reading of each answer's design at temperature 0 (paid)
check    `cargo check` each answer in a scratch crate; never runs model code
test     run the known-answer tests (--tests FILE.rs, Section 9.1 of paper.md) against answers that compile (needs the API in ladder_spec.md);
         this runs model-written code, so it uses `unshare -rn` (no network) and an empty environment

CRATE_DIR holds a Cargo.toml for a package `l` depending on nalgebra 0.33.

AuthorityEffect: None.
"""
import json, os, re, subprocess, sys, threading, time, urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

MODEL = "deepseek/deepseek-v4.1-flash-1214"
MAX_TOKENS = 32000
PRICE = {"prompt": 0.5, "completion": 2.0, "request": 0}  # most accepted, $ per million
QUESTIONS = {
    "points": ("What are the points of the topological space?",
               ["28 density-matrix bins", "samples or charts of the named topic", "indices chosen by the caller", "no space of points", "other"]),
    "cover": ("How is the open cover built?",
              ["threshold computed from the data", "hard-coded constant", "supplied by the caller", "no cover", "other"]),
    "field": ("What are the cochain values?", ["Z2", "real numbers", "complex numbers", "integers", "no cochains", "other"]),
    "coboundary": ("How is the coboundary implemented?",
                   ["exact signed or mod-2 sum over simplex faces", "a numeric difference or norm instead", "a stub", "absent"]),
    "obstruction": ("How is the obstruction decided?",
                    ["rank of H1 from the coboundary matrices", "a number compared with a tolerance or threshold", "a flag or enum with no cohomology", "absent"]),
    "lie": ("What do the Lie algebra generators do?",
            ["transform the data and change the result", "only checked among themselves, e.g. commutators", "built or named but unused", "absent"]),
    "size": ("What matrix size do the generators have?", ["2", "3", "28", "chosen by the caller", "other", "no generators"]),
    "topic": ("Does the code depend on the named mathematical topic?",
              ["yes, a definition specific to the topic does real work", "only names and comments mention it", "no"]),
}

lock = threading.Lock()


def chat(prompt, temperature, max_tokens, out_dir, cap, effort=None):
    ledger = out_dir / "spend.txt"
    worst = max_tokens * PRICE["completion"] / 1e6
    with lock:
        spent = sum(float(x) for x in ledger.read_text().split()) if ledger.exists() else 0.0
        if spent + chat.held + worst > cap:
            raise RuntimeError(f"cap: spent {spent:.3f}, held {chat.held:.3f}, call up to {worst:.3f}, cap {cap}")
        chat.held += worst
    cost = worst  # kept if the call fails without a reported cost
    try:
        body = {"model": MODEL, "messages": [{"role": "user", "content": prompt}], "temperature": temperature,
                "max_tokens": max_tokens, "provider": {"max_price": PRICE}}
        if effort:
            body["reasoning"] = {"effort": effort}
        req = urllib.request.Request(
            "https://openrouter.ai/api/v1/chat/completions", json.dumps(body).encode(),
            {"Content-Type": "application/json", "Authorization": "Bearer " + os.environ.get("OPENROUTER_API_KEY", "dummy")})
        d = json.load(urllib.request.urlopen(req, timeout=1800))
        cost = d.get("usage", {}).get("cost", worst)
        c = d["choices"][0]
        return c["message"].get("content") or "", c.get("finish_reason"), cost
    finally:
        with lock:
            chat.held -= worst
            with ledger.open("a") as f:
                f.write(f"{cost}\n")


chat.held = 0.0


def retry(job):
    for attempt in (1, 2, 3):
        try:
            return job()
        except Exception as e:  # recorded, never hidden
            err = f"{type(e).__name__}: {e}"
            if "cap:" in err:
                break
            time.sleep(5 * attempt)
    print("failed:", err, flush=True)


def gen(prompts, out, k, cap, max_tokens=MAX_TOKENS):
    def one(job):
        p, i = job
        path = out / f"{p.stem}__{i}.json"
        if path.exists():
            return
        r = retry(lambda: chat(p.read_text(), 1.0, max_tokens, out, cap))
        if r:
            path.write_text(json.dumps({"prompt": p.stem, "i": i, "text": r[0], "finish": r[1], "cost": r[2]}))
            print(path.name, r[1], len(r[0]), round(r[2], 4), flush=True)
    jobs = [(p, i) for i in range(k) for p in sorted(prompts.glob("*.md"))]
    with ThreadPoolExecutor(24) as ex:
        list(ex.map(one, jobs))


def choices(prompts, out, k, cap):
    qs = "\n".join(f'"{n}": {q} Options: {json.dumps(o)}' for n, (q, o) in QUESTIONS.items())

    def one(path):
        a = json.loads(path.read_text())
        dst = path.with_suffix(".choices")
        if dst.exists() or not a["text"]:
            return
        topic = (prompts / f"{a['prompt']}.md").read_text()
        ask = ("Below are a request and one answer to it. Judge only what the code does, not what comments claim. "
               "Reply with one JSON object that maps each key to exactly one of its options.\n\n" + qs +
               f"\n\nREQUEST:\n{topic}\n\nANSWER:\n{a['text']}")
        for _ in range(3):
            r = retry(lambda: chat(ask, 0.0, 3000, out, cap, "none"))
            if not r:
                return
            try:
                got = json.loads(re.search(r"\{.*\}", r[0], re.S).group(0))
                if all(got.get(n) in o for n, (_, o) in QUESTIONS.items()):
                    dst.write_text(json.dumps({n: got[n] for n in QUESTIONS}))
                    return
            except (AttributeError, ValueError):
                pass
        print("no valid choices for", path.name, flush=True)
    with ThreadPoolExecutor(24) as ex:
        list(ex.map(one, sorted(out.glob("*__*.json"))))


def code_of(text):
    blocks = re.findall(r"```(?:rust|rs)?[^\n]*\n(.*?)```", text, re.S)
    return max(blocks, key=len) if blocks else text


def check(out, crate):
    for path in sorted(out.glob("*__*.json")):
        a = json.loads(path.read_text())
        if a["finish"] != "stop" or not a["text"]:
            result = {"compiles": False, "why": f"no complete answer (finish={a['finish']})"}
        else:
            (crate / "src/lib.rs").write_text(code_of(a["text"]))
            os.utime(crate / "src/lib.rs")
            p = subprocess.run(["cargo", "check", "-q", "--message-format=short"], cwd=crate, capture_output=True, text=True, timeout=300)
            errors = [l for l in p.stderr.splitlines() if " error" in l or l.startswith("error")]
            result = {"compiles": p.returncode == 0, "why": errors[0][:200] if errors else ""}
        path.with_suffix(".check").write_text(json.dumps(result))


def test(out, crate, tests):
    """Run the known-answer tests on each answer that compiles, with no network and an empty environment."""
    (crate / "tests").mkdir(exist_ok=True)
    (crate / "tests/known.rs").write_text(Path(tests).read_text())
    env = {"PATH": os.environ["PATH"], "HOME": os.environ["HOME"]}
    for path in sorted(out.glob("*__*.json")):
        checked = path.with_suffix(".check")
        if not json.loads(checked.read_text())["compiles"]:
            continue
        (crate / "src/lib.rs").write_text(code_of(json.loads(path.read_text())["text"]))
        os.utime(crate / "src/lib.rs")
        try:
            p = subprocess.run(["unshare", "-rn", "cargo", "test", "-q", "--offline", "--release", "--test", "known"],
                               cwd=crate, env=env, capture_output=True, text=True, timeout=180)
            m = re.search(r"(\d+) passed; (\d+) failed", p.stdout)
            result = {"passed": int(m.group(1))} if m else {"passed": 0, "why": "tests did not build or crashed"}
        except subprocess.TimeoutExpired:
            result = {"passed": 0, "why": "timed out"}
        path.with_suffix(".test").write_text(json.dumps(result))


def main():
    args = sys.argv[1:]
    opt = lambda name, d: args[args.index(name) + 1] if name in args else d
    if args[0] == "check":
        return check(Path(args[1]), Path(args[2]))
    if args[0] == "test":
        return test(Path(args[1]), Path(args[2]), opt("--tests", "ladder_known.rs"))
    out = Path(args[2])
    out.mkdir(parents=True, exist_ok=True)
    extra = [int(opt("--max-tokens", MAX_TOKENS))] if args[0] == "gen" else []
    {"gen": gen, "choices": choices}[args[0]](Path(args[1]), out, int(opt("--k", 8)), float(opt("--cap-usd", 5)), *extra)


main()
