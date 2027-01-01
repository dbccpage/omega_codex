"""Run Muse over a task list, one fresh session per task.

python _kits/muse/run.py tasks.json [--dry-run] [--slim] [-- extra `muse exec` flags]

--slim uses Muse's `miniswe` preset: a far smaller request, one shell tool.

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


def prompt_for(task, slim=False):
    context = packet.build(task["nodes"]) if task.get("nodes") else ""
    if slim:  # the miniswe preset does not load project memory
        memory = (gate.ROOT / ".agents/memory/MEMORY.md").read_text(encoding="utf-8")
        context = f"{memory}\n{context}"
    return PROMPT.format(context=context, **{**task, "allow": ", ".join(task["allow"])})


def ask_muse(prompt, flags):
    muse = shutil.which("muse")
    if not muse:
        raise SystemExit("muse is not on PATH")
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".md", delete=False) as handle:
        handle.write(prompt)
    try:
        # Without trust, AGENTS.md and the hook do not load. Approval prompts are off; the sandbox stays on.
        command = [muse, "exec", "--prompt-file", handle.name, "--trust-workspace", "--disable-approval", *flags]
        subprocess.run(command, cwd=gate.ROOT)
    finally:
        pathlib.Path(handle.name).unlink()


def run(tasks, flags, ask=ask_muse, root=gate.ROOT, slim=False):
    if gate.changes(root):
        raise SystemExit("working tree is not clean; commit or stash first")
    for task in tasks:
        head = gate.git(root, "rev-parse", "HEAD")
        prompt = prompt_for(task, slim)
        for attempt in (1, 2):
            ask(prompt, flags)
            if gate.git(root, "rev-parse", "HEAD") != head:
                raise SystemExit(f"{task['id']}: the session committed on its own; review before going on")
            problems = gate.judge(task, root)
            if not problems:
                break
            report = "\n".join(problems)
            print(f"{task['id']} attempt {attempt} failed:\n{report}")
            prompt = f"{prompt_for(task, slim)}\nYour last attempt failed these checks. Fix only this:\n{report}\n"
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
    dry, slim = "--dry-run" in argv, "--slim" in argv
    files = [a for a in argv if a not in ("--dry-run", "--slim")]
    if slim:
        flags = ["--preset", "miniswe", *flags]
    if len(files) != 1:
        raise SystemExit(__doc__)
    tasks = json.loads(pathlib.Path(files[0]).read_text(encoding="utf-8"))
    if dry:
        for task in tasks:
            print(prompt_for(task, slim))
        return
    run(tasks, flags, slim=slim)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main(sys.argv[1:])
