"""Judge a task's uncommitted changes: python3 _kits/muse/gate.py tasks.json TASK_ID

The model never grades itself. Exit 0 only if the task spec is valid, the diff
stays inside the task's paths, breaks no repo rule, changes no Lean declaration
header (unless the task sets allow_statement_change), and the task's own check
command passes without leaving new changes behind.
"""

import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
PROTECTED = re.compile(r"^(dag/v2/|src/_archive|_kits/muse/|\.muse/|\.agents/|\.github/|AGENTS\.md|CLAUDE\.md)")
FORBIDDEN_LEAN = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
DECL_HEADER = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|instance|structure|inductive)\s+([A-Za-z0-9_'.]+)")
VACUOUS_CHECKS = {"true", ":", "exit 0", "exit 0;", "pass", "echo ok", "echo pass"}
DEFAULT_CHECK_TIMEOUT = 1800


def validate_task(task):
    """Spec problems that must be fixed before any model runs. [] means valid."""
    problems = []
    if not isinstance(task, dict):
        return ["task is not an object"]
    for field in ("id", "goal", "check"):
        if not str(task.get(field) or "").strip():
            problems.append(f"task {task.get('id', '?')}: missing {field}")
    allow = task.get("allow")
    if not isinstance(allow, list) or not allow:
        problems.append(f"task {task.get('id', '?')}: allow must be a non-empty list")
    else:
        for path in allow:
            if not isinstance(path, str) or path.startswith(("/", "~")) or ".." in pathlib.PurePosixPath(path).parts:
                problems.append(f"task {task.get('id', '?')}: bad allow path: {path!r}")
            elif PROTECTED.match(path):
                problems.append(f"task {task.get('id', '?')}: allow names a protected path: {path}")
    check = str(task.get("check") or "").strip().lower()
    if check in VACUOUS_CHECKS:
        problems.append(f"task {task.get('id', '?')}: check {task['check']!r} cannot fail, so it proves nothing")
    return problems


def validate_tasks(tasks):
    problems, seen = [], set()
    for task in tasks:
        problems += validate_task(task)
        if task.get("id") in seen:
            problems.append(f"duplicate task id: {task.get('id')}")
        seen.add(task.get("id"))
    return problems


def git(root, *args):
    return subprocess.run(["git", "-c", "core.quotepath=false", *args], cwd=root, capture_output=True, check=True).stdout.decode("utf-8", "replace")


def changes(root):
    """(status, path) for every staged, unstaged and untracked change."""
    fields = git(root, "status", "--porcelain", "-z", "--untracked-files=all", "--no-renames").split("\0")
    return [(f[:2].strip(), f[3:]) for f in fields if f]


def _diff_lines(root, status, path, sign):
    if status == "??":
        return (root / path).read_text(encoding="utf-8", errors="replace").splitlines() if sign == "+" else []
    diff = git(root, "diff", "HEAD", "--unified=0", "--no-color", "--", path)
    return [line[1:] for line in diff.splitlines() if line.startswith(sign) and not line.startswith(sign * 3)]


def _lean_code(line):
    """Line with Lean comments and string literals removed, for keyword scans."""
    line = re.sub(r"/-.*?-/", " ", line)
    line = line.split("--")[0]
    return re.sub(r'"(?:\\.|[^"\\])*"', '""', line)


def _decl_headers(lines):
    """Map declaration name -> normalized signature (the header line up to `:=`).

    Line-based: a signature wrapped over several lines is compared on its
    first line only. That still catches restated conclusions and deleted
    declarations, which are the cheats this guard exists for.
    """
    headers = {}
    for line in lines:
        if m := DECL_HEADER.match(_lean_code(line)):
            headers[m.group(2)] = " ".join(line.split(":=")[0].split())
    return headers


def judge(task, root=ROOT):
    problems = validate_task(task)
    if problems:
        return problems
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
            for line in _diff_lines(root, status, path, "+"):
                if FORBIDDEN_LEAN.search(_lean_code(line)):
                    problems.append(f"{path}: forbidden in Lean: {line.strip()[:100]}")
            if not task.get("allow_statement_change"):
                removed = _decl_headers(_diff_lines(root, status, path, "-"))
                added = _decl_headers(_diff_lines(root, status, path, "+"))
                for name in sorted(removed):
                    if added.get(name) != removed[name]:
                        problems.append(f"{path}: declaration header changed or removed: {name} (set allow_statement_change to waive)")
    if not problems:
        try:
            run = subprocess.run(task["check"], cwd=root, shell=True, capture_output=True, timeout=task.get("timeout", DEFAULT_CHECK_TIMEOUT))
        except subprocess.TimeoutExpired:
            return [f"check timed out after {task.get('timeout', DEFAULT_CHECK_TIMEOUT)}s: {task['check']}"]
        if run.returncode != 0:
            tail = (run.stdout + run.stderr).decode("utf-8", "replace")[-3000:]
            problems.append(f"check failed ({task['check']}, exit {run.returncode}):\n{tail}")
        else:
            after = {p for _, p in changes(root)} - {p for _, p in changed}
            problems += [f"check left a new change behind: {p}" for p in sorted(after)]
    return problems


def load(tasks_file, task_id):
    tasks = json.loads(pathlib.Path(tasks_file).read_text(encoding="utf-8"))
    problems = validate_tasks(tasks)
    if problems:
        raise SystemExit("invalid task file:\n" + "\n".join(problems))
    for task in tasks:
        if task["id"] == task_id:
            return task
    raise SystemExit(f"no task {task_id} in {tasks_file}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    found = judge(load(*sys.argv[1:]))
    print("\n".join(found) or "PASS")
    sys.exit(1 if found else 0)
