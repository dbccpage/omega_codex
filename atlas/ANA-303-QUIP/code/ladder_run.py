#!/usr/bin/env python3
"""Sample several code answers per prompt and record what differs between them.

usage: ladder_run.py gen|choices PROMPT_DIR OUT_DIR [--k 8] [--cap-usd 5]
       ladder_run.py check|test OUT_DIR CRATE_DIR

gen      k answers per prompt at temperature 1 (paid)
choices  one closed-choice reading of each answer's design at temperature 0 (paid)
check    `cargo check` each answer in a scratch crate, inside a sandbox
test     run the known-answer tests (--tests FILE.rs, Section 9.1 of paper.md) against answers that compile
         (they need the API in ladder_spec.md)

check and test need Linux with bubblewrap (`bwrap`) and refuse to run without it. Model-written code is
compiled with no network and sees only the toolchain, the crate registry and the crate directory. The test
binary then runs with nothing writable but a small /tmp, under CPU, memory and file-size limits for each
process; there is no limit on their total. The test harness shares a process with the code under test, so
a hostile answer could fake a pass.

CRATE_DIR holds a Cargo.toml and Cargo.lock for a package `l` depending on nalgebra 0.33.
The cap counts one OUT_DIR; run one process per OUT_DIR.

AuthorityEffect: None.
"""
import json, os, re, resource, shutil, subprocess, sys, tempfile, threading, time, urllib.request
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


def worst_cost(prompt, max_tokens):
    """Most one call can cost in dollars. A token is at least one byte; 1024 covers the chat template."""
    return ((len(prompt.encode()) + 1024) * PRICE["prompt"] + max_tokens * PRICE["completion"]) / 1e6


def spent(ledger):
    return sum(float(x) for x in ledger.read_text().split()) if ledger.exists() else 0.0


def record(ledger, amount):
    with ledger.open("a") as f:
        f.write(f"{amount}\n")


def reserve(ledger, worst, cap):
    """Write the worst case to the ledger before the call, so a crash cannot lose it."""
    with lock:
        total = spent(ledger)
        if total + worst > cap:
            raise RuntimeError(f"cap: {total:.3f} spent or held, call up to {worst:.3f}, cap {cap}")
        record(ledger, worst)


def chat(prompt, temperature, max_tokens, out_dir, cap, effort=None):
    ledger = out_dir / "spend.txt"
    worst = worst_cost(prompt, max_tokens)
    reserve(ledger, worst, cap)
    body = {"model": MODEL, "messages": [{"role": "user", "content": prompt}], "temperature": temperature,
            "max_tokens": max_tokens, "provider": {"max_price": PRICE}}
    if effort:
        body["reasoning"] = {"effort": effort}
    req = urllib.request.Request(
        "https://openrouter.ai/api/v1/chat/completions", json.dumps(body).encode(),
        {"Content-Type": "application/json", "Authorization": "Bearer " + os.environ.get("OPENROUTER_API_KEY", "dummy")})
    d = json.load(urllib.request.urlopen(req, timeout=1800))  # on failure the reservation stands
    cost = d.get("usage", {}).get("cost")
    if not isinstance(cost, (int, float)):
        cost = worst
    with lock:
        record(ledger, cost - worst)
    c = d["choices"][0]
    return c["message"].get("content") or "", c.get("finish_reason"), cost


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


def limits(cpu_seconds, memory_bytes, file_bytes):
    def apply():
        for what, value in ((resource.RLIMIT_CPU, cpu_seconds), (resource.RLIMIT_AS, memory_bytes),
                            (resource.RLIMIT_FSIZE, file_bytes), (resource.RLIMIT_CORE, 0)):
            resource.setrlimit(what, (value, value))
    return apply


def sandbox(command, binds, wall_seconds, limit, env=()):
    """Run `command` with no network, a cleared environment and only `binds` added to /usr.
    Returns (exit status or None on timeout, last 64 KiB of output)."""
    bwrap = shutil.which("bwrap")
    if not bwrap:
        raise SystemExit("bwrap not found: model-written code is only compiled or run inside a sandbox")
    args = [bwrap, "--unshare-all", "--unshare-user", "--uid", "65534", "--gid", "65534", "--cap-drop", "ALL",
            "--die-with-parent", "--new-session", "--clearenv",
            "--ro-bind", "/usr", "/usr", "--ro-bind-try", "/etc/alternatives", "/etc/alternatives",
            "--symlink", "usr/bin", "/bin", "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib64", "/lib64",
            "--proc", "/proc", "--dev", "/dev", "--size", str(256 << 20), "--tmpfs", "/tmp"]
    for flag, source, target in binds:
        args += [flag, str(source), str(target)]
    for name, value in env:
        args += ["--setenv", name, value]
    args += ["--remount-ro", "/", "--chdir", "/tmp", "--", *command]
    with tempfile.TemporaryFile() as log:
        try:
            status = subprocess.run(args, stdout=log, stderr=subprocess.STDOUT, timeout=wall_seconds,
                                    preexec_fn=limit).returncode
        except subprocess.TimeoutExpired:
            status = None
        log.seek(max(0, log.seek(0, 2) - (64 << 10)))
        return status, log.read().decode(errors="replace")


def build(crate, *cargo_args):
    """Run cargo offline inside the sandbox. The crate directory is the only writable path."""
    crate = crate.resolve()
    sysroot = subprocess.run(["rustc", "--print", "sysroot"], capture_output=True, text=True, check=True).stdout.strip()
    registry = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")) / "registry"
    binds = [("--ro-bind", sysroot, "/toolchain"), ("--bind", crate, "/crate"), ("--ro-bind", registry, "/tmp/cargo/registry")]
    env = [("PATH", "/toolchain/bin:/usr/bin"), ("CARGO_HOME", "/tmp/cargo"), ("HOME", "/tmp"), ("CARGO_TARGET_DIR", "/crate/target")]
    command = ["/toolchain/bin/cargo", *cargo_args, "--offline", "--manifest-path", "/crate/Cargo.toml"]
    return sandbox(command, binds, 600, limits(900, 8 << 30, 1 << 30), env)


def check(out, crate):
    for path in sorted(out.glob("*__*.json")):
        a = json.loads(path.read_text())
        if a["finish"] != "stop" or not a["text"]:
            result = {"compiles": False, "why": f"no complete answer (finish={a['finish']})"}
        else:
            (crate / "src/lib.rs").write_text(code_of(a["text"]))
            os.utime(crate / "src/lib.rs")
            status, output = build(crate, "check", "--message-format=short")
            errors = [l for l in output.splitlines() if " error" in l or l.startswith("error")]
            result = {"compiles": status == 0, "why": "" if status == 0 else (errors or ["timed out or failed"])[0][:200]}
        path.with_suffix(".check").write_text(json.dumps(result))


def test(out, crate, tests):
    """Compile the known-answer tests against each answer that compiles, then run the binary with nothing writable."""
    (crate / "tests").mkdir(exist_ok=True)
    (crate / "tests/known.rs").write_text(Path(tests).read_text())
    for path in sorted(out.glob("*__*.json")):
        checked = path.with_suffix(".check")
        if not json.loads(checked.read_text())["compiles"]:
            continue
        (crate / "tests/known.rs").write_text(Path(tests).read_text())
        (crate / "src/lib.rs").write_text(code_of(json.loads(path.read_text())["text"]))
        os.utime(crate / "src/lib.rs")
        status, output = build(crate, "test", "--release", "--test", "known", "--no-run", "--message-format=json")
        built = re.findall(r'"executable":"/crate/target/([^"]*/known-[^"]*)"', output)
        if status != 0 or not built:
            result = {"passed": 0, "why": "tests did not build"}
        else:
            binary = crate.resolve() / "target" / built[-1]
            status, output = sandbox(["/known"], [("--ro-bind", binary, "/known")], 120, limits(60, 4 << 30, 16 << 20))
            m = re.search(r"(\d+) passed; (\d+) failed", output)
            result = {"passed": int(m.group(1))} if m else {"passed": 0, "why": "timed out" if status is None else "crashed"}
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


if __name__ == "__main__":
    main()
