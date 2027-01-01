"""Run Muse over a task list, one fresh session per task.

python _kits/muse/run.py tasks.json [--dry-run] [-- extra `muse exec` flags]

Each passing task is committed on the current branch (never pushed). A task that
fails gets one retry with the gate's output, then the run stops for a person.
"""

import json
import pathlib
import shutil
import subprocess
import sys
import tempfile

import gate
import packet

PROMPT = """Task {id}: {goal}

You may change only: {allow}
Done means this command passes: {check}
Do not commit. If a needed definition is unclear, change nothing and say what is unclear.

{context}
"""


def prompt_for(task):
    context = packet.build(task["nodes"]) if task.get("nodes") else ""
    return PROMPT.format(context=context, **{**task, "allow": ", ".join(task["allow"])})


def ask_muse(prompt, flags):
    muse = shutil.which("muse")
    if not muse:
        raise SystemExit("muse is not on PATH")
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".md", delete=False) as handle:
        handle.write(prompt)
    try:
        # --disable-approval skips prompts; Muse's sandbox stays on.
        subprocess.run([muse, "exec", "--prompt-file", handle.name, "--disable-approval", *flags], cwd=gate.ROOT)
    finally:
        pathlib.Path(handle.name).unlink()


def run(tasks, flags, ask=ask_muse, root=gate.ROOT):
    if gate.changes(root):
        raise SystemExit("working tree is not clean; commit or stash first")
    for task in tasks:
        head = gate.git(root, "rev-parse", "HEAD")
        prompt = prompt_for(task)
        for attempt in (1, 2):
            ask(prompt, flags)
            if gate.git(root, "rev-parse", "HEAD") != head:
                raise SystemExit(f"{task['id']}: the session committed on its own; review before going on")
            problems = gate.judge(task, root)
            if not problems:
                break
            report = "\n".join(problems)
            print(f"{task['id']} attempt {attempt} failed:\n{report}")
            prompt = f"{prompt_for(task)}\nYour last attempt failed these checks. Fix only this:\n{report}\n"
        else:
            raise SystemExit(f"{task['id']}: stopped. The changes are left in the tree for review.")
        paths = [path for _, path in gate.changes(root)]
        gate.git(root, "add", "--", *paths)
        gate.git(root, "commit", "-m", f"muse: {task['id']} {task['goal'][:60]}")
        print(f"{task['id']} PASS, committed")


def main(argv):
    flags = []
    if "--" in argv:
        argv, flags = argv[: argv.index("--")], argv[argv.index("--") + 1 :]
    dry = "--dry-run" in argv
    files = [a for a in argv if a != "--dry-run"]
    if len(files) != 1:
        raise SystemExit(__doc__)
    tasks = json.loads(pathlib.Path(files[0]).read_text(encoding="utf-8"))
    if dry:
        for task in tasks:
            print(prompt_for(task))
        return
    run(tasks, flags)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main(sys.argv[1:])
