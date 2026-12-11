"""Physical-line runbook recipe policy adapter."""

from __future__ import annotations

import os
import shlex
from pathlib import Path
from typing import Final

from .review_runtime import _canonical_existing_path

_RUNBOOK_GLOBS: Final = (
    "**/_docs/RUNBOOK.md",
    "omega_engine_education/documentation/**/RUNBOOK.md",
)
_EXECUTABLE_RUNBOOK_FENCES: Final = frozenset({"", "bash", "sh"})


def check_runbook_recipes(repository: str | os.PathLike[str]) -> dict[str, object]:
    root = _canonical_existing_path(repository, label="audited candidate repository")
    runbooks = sorted(
        {
            path
            for pattern in _RUNBOOK_GLOBS
            for path in root.glob(pattern)
            if path.is_file()
        },
        key=lambda path: path.as_posix().encode("utf-8"),
    )
    issues: list[str] = []
    command_count = 0
    for runbook in runbooks:
        count, runbook_issues = _scan_runbook(root, runbook)
        command_count += count
        issues.extend(runbook_issues)
    status = "FAIL" if issues else "PASS"
    detail = (
        "; ".join(issues)
        if issues
        else (
            f"{command_count} executable command(s) across {len(runbooks)} "
            "runbook(s) are physical-line safe"
        )
    )
    return {
        "name": "runbook_recipe_preflight",
        "status": status,
        "detail": detail,
        "runbooks": len(runbooks),
        "commands": command_count,
        "issues": issues,
    }


def _scan_runbook(root: Path, runbook: Path) -> tuple[int, list[str]]:
    relative = runbook.relative_to(root).as_posix()
    lines = runbook.read_text(encoding="utf-8").splitlines()
    issues: list[str] = []
    command_count = 0
    in_fence = False
    fence_type = ""
    for line_number, line in enumerate(lines, start=1):
        stripped = line.strip()
        if stripped.startswith("```"):
            in_fence, fence_type = (False, "") if in_fence else (True, stripped[3:].strip())
            continue
        if not _is_executable_recipe_line(stripped, in_fence, fence_type):
            continue
        command_count += 1
        if reason := _recipe_line_issue(stripped):
            issues.append(f"{relative}:{line_number}: {reason}")
    if in_fence and fence_type in _EXECUTABLE_RUNBOOK_FENCES:
        issues.append(f"{relative}:{len(lines)}: executable code fence is not closed")
    return command_count, issues


def _is_executable_recipe_line(stripped: str, in_fence: bool, fence_type: str) -> bool:
    return bool(
        in_fence and fence_type in _EXECUTABLE_RUNBOOK_FENCES
        and stripped and not stripped.startswith("#")
    )


def _recipe_line_issue(stripped: str) -> str | None:
    if stripped.endswith("\\"):
        return "backslash continuation is not executable per physical line"
    if stripped.startswith(("$ ", "> ", "PS> ")):
        return "shell prompt text is not an executable command"
    try:
        tokens = shlex.split(stripped, posix=False)
    except ValueError:
        return "unbalanced or multiline quoting is not executable per physical line"
    if not tokens:
        return None
    executable = tokens[0].strip("\"'").casefold()
    if executable in {"python", "python3", "py"}:
        return "bare Python is forbidden; use .venv/bin/python"
    if executable.startswith("-"):
        return "continuation fragment is not a complete command"
    return None
