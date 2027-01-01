"""Judge a task's uncommitted changes: python _kits/muse/gate.py tasks.json TASK_ID

The model never grades itself. Exit 0 only if the diff stays inside the task's
paths, breaks no repo rule, and the task's own check command passes.
"""

import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
PROTECTED = re.compile(r"^(dag/v2/|src/_archive|_kits/muse/|\.muse/|\.agents/|\.github/|AGENTS\.md|CLAUDE\.md)")
FORBIDDEN_LEAN = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")


def git(root, *args):
    return subprocess.run(["git", "-c", "core.quotepath=false", *args], cwd=root, capture_output=True, check=True).stdout.decode("utf-8", "replace")


def changes(root):
    """(status, path) for every staged, unstaged and untracked change."""
    fields = git(root, "status", "--porcelain", "-z", "--untracked-files=all", "--no-renames").split("\0")
    return [(f[:2].strip(), f[3:]) for f in fields if f]


def added_lines(root, status, path):
    if status == "??":
        return (root / path).read_text(encoding="utf-8", errors="replace").splitlines()
    diff = git(root, "diff", "HEAD", "--unified=0", "--no-color", "--", path)
    return [line[1:] for line in diff.splitlines() if line.startswith("+") and not line.startswith("+++")]


def judge(task, root=ROOT):
    problems = []
    changed = changes(root)
    if not changed:
        problems.append("no files changed")
    for status, path in changed:
        if "D" in status:
            problems.append(f"deleted: {path}")
        if PROTECTED.match(path):
            problems.append(f"protected path: {path}")
        if not any(path == a or path.startswith(a.rstrip("/") + "/") for a in task["allow"]):
            problems.append(f"outside task paths: {path}")
        if path.endswith(".lean") and "D" not in status:
            for line in added_lines(root, status, path):
                if FORBIDDEN_LEAN.search(line.split("--")[0]):
                    problems.append(f"{path}: {line.strip()[:100]}")
    if not problems:
        run = subprocess.run(task["check"], cwd=root, shell=True, capture_output=True)
        if run.returncode != 0:
            tail = (run.stdout + run.stderr).decode("utf-8", "replace")[-3000:]
            problems.append(f"check failed ({task['check']}, exit {run.returncode}):\n{tail}")
    return problems


def load(tasks_file, task_id):
    for task in json.loads(pathlib.Path(tasks_file).read_text(encoding="utf-8")):
        if task["id"] == task_id:
            return task
    raise SystemExit(f"no task {task_id} in {tasks_file}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    found = judge(load(*sys.argv[1:]))
    print("\n".join(found) or "PASS")
    sys.exit(1 if found else 0)
