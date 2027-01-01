"""Run an executor over a task list, one fresh session per task.

python3 _kits/muse/run.py tasks.json [--dry-run] [--slim] [-- extra executor flags]

--slim uses Muse Code's `miniswe` preset: a far smaller request, one shell tool.

Each passing task is committed on the current branch (never pushed). A task
that fails the gate gets one retry with the gate's output, then the run stops
for a person. A session that reports itself blocked (MUSE-KIT-BLOCKED) stops
the run at once: an honest "unclear" is a result, not a failure to retry away.

Executor: by default `muse exec --prompt-file <file> --trust-workspace
--disable-approval`. Without trust, AGENTS.md and the hook do not load.
Override with MUSE_KIT_EXECUTOR, a command template where {prompt} is the
prompt file, e.g. MUSE_KIT_EXECUTOR="myagent run --prompt-file {prompt}".
In Muse chat no terminal executor is needed at all: Arlo is the executor
(see README, Mode A) and drives gate.py directly.

Every run writes a receipt (receipt.jsonl) to a run folder under the system
temp dir and prints its path: task, attempt, packet hash, gate verdict,
commit. The receipt is evidence about the run, not authority over the work.
"""

import hashlib
import json
import os
import pathlib
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

import gate
import packet

BLOCKED = "MUSE-KIT-BLOCKED:"
PROMPT = """Task {id}: {goal}

You may change only: {allow}
Done means this command passes: {check}
Do not commit, push, merge or open a PR. Do not weaken, restate or rename any
theorem, lemma or definition to make the check pass.
If a needed definition is unclear, change nothing and end your reply with
"{blocked} <what is unclear>". That is a valid result and will not be retried.

{context}
"""


def prompt_for(task, slim=False):
    context = packet.build(task["nodes"]) if task.get("nodes") else ""
    if slim:  # the miniswe preset does not load project memory
        memory = (gate.ROOT / ".agents/memory/MEMORY.md").read_text(encoding="utf-8")
        context = f"{memory}\n{context}"
    return PROMPT.format(context=context, blocked=BLOCKED, **{**task, "allow": ", ".join(task["allow"])})


def executor_cmd(prompt_file, flags):
    template = os.environ.get("MUSE_KIT_EXECUTOR")
    if template:
        return [part.replace("{prompt}", str(prompt_file)) for part in shlex.split(template)] + list(flags)
    return ["muse", "exec", "--prompt-file", str(prompt_file), "--trust-workspace", "--disable-approval", *flags]


def ask_executor(prompt, flags, timeout):
    """Run one fresh executor session; return (exit_code, combined_output)."""
    cmd = executor_cmd("<prompt>", flags)
    if not shutil.which(cmd[0]):
        raise SystemExit(f"executor not on PATH: {cmd[0]} (set MUSE_KIT_EXECUTOR, or use Mode A in Muse chat)")
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".md", delete=False) as handle:
        handle.write(prompt)
        name = handle.name
    try:
        done = subprocess.run(executor_cmd(name, flags), cwd=gate.ROOT, capture_output=True, timeout=timeout)
        return done.returncode, done.stdout.decode("utf-8", "replace") + done.stderr.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        return 124, f"executor timed out after {timeout}s"
    finally:
        pathlib.Path(name).unlink(missing_ok=True)


def run(tasks, flags, ask=ask_executor, root=gate.ROOT, receipt=None, slim=False):
    problems = gate.validate_tasks(tasks)
    if problems:
        raise SystemExit("invalid task file:\n" + "\n".join(problems))
    if gate.changes(root):
        raise SystemExit("working tree is not clean; commit or stash first")

    def note(**entry):
        if receipt:
            with open(receipt, "a", encoding="utf-8") as handle:
                handle.write(json.dumps(entry) + "\n")

    for task in tasks:
        head = gate.git(root, "rev-parse", "HEAD").strip()
        base_prompt = prompt_for(task, slim)
        prompt = base_prompt
        for attempt in (1, 2):
            started = time.time()
            code, output = ask(prompt, flags, task.get("timeout", gate.DEFAULT_CHECK_TIMEOUT))
            entry = {"task": task["id"], "attempt": attempt, "executor_exit": code,
                     "packet_sha256": packet.digest(base_prompt), "seconds": round(time.time() - started, 1)}
            blocked = next((line[len(BLOCKED):].strip() for line in output.splitlines() if line.startswith(BLOCKED)), None)
            if blocked is not None:
                note(**entry, verdict="blocked", detail=blocked)
                raise SystemExit(f"{task['id']}: session reports blocked: {blocked}. Changes, if any, are left in the tree.")
            if gate.git(root, "rev-parse", "HEAD").strip() != head:
                note(**entry, verdict="session committed on its own")
                raise SystemExit(f"{task['id']}: the session committed on its own; review before going on")
            problems = gate.judge(task, root)
            if code != 0:
                problems = [f"executor exited {code}:\n{output[-2000:]}"] + problems
            if not problems:
                paths = [path for _, path in gate.changes(root)]
                gate.git(root, "add", "--", *paths)
                gate.git(root, "commit", "-m", f"muse: {task['id']} {task['goal'][:60]}",
                         "-m", f"check: {task['check']}\npacket: {entry['packet_sha256']}")
                note(**entry, verdict="pass", commit=gate.git(root, "rev-parse", "HEAD").strip())
                print(f"{task['id']} PASS, committed")
                break
            report = "\n".join(problems)
            note(**entry, verdict="gate failed", detail=report[:2000])
            print(f"{task['id']} attempt {attempt} failed:\n{report}")
            prompt = f"{base_prompt}\nYour last attempt failed these checks. This is the final attempt; fix only this:\n{report}\n"
        else:
            raise SystemExit(f"{task['id']}: stopped. The changes are left in the tree for review.")


def main(argv):
    flags = []
    if "--" in argv:
        argv, flags = argv[: argv.index("--")], argv[argv.index("--") + 1:]
    dry, slim = "--dry-run" in argv, "--slim" in argv
    files = [a for a in argv if a not in ("--dry-run", "--slim")]
    if slim:
        flags = ["--preset", "miniswe", *flags]
    if len(files) != 1:
        raise SystemExit(__doc__)
    tasks = json.loads(pathlib.Path(files[0]).read_text(encoding="utf-8"))
    problems = gate.validate_tasks(tasks)
    if problems:
        raise SystemExit("invalid task file:\n" + "\n".join(problems))
    if dry:
        for task in tasks:
            print(prompt_for(task, slim))
        return
    run_dir = pathlib.Path(tempfile.gettempdir()) / "muse-kit-runs" / time.strftime("%Y%m%d-%H%M%S")
    run_dir.mkdir(parents=True, exist_ok=True)
    receipt = run_dir / "receipt.jsonl"
    print(f"receipt: {receipt}")
    run(tasks, flags, receipt=receipt, slim=slim)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main(sys.argv[1:])
