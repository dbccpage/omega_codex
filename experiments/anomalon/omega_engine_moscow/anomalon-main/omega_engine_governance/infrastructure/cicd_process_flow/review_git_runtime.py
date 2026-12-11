"""Hardened Git subprocess adapter."""

from __future__ import annotations

import os
import time
from pathlib import Path

from .review_contracts import (
    CONTROL_COMMAND_TIMEOUT_SECONDS,
    WORKTREE_COMMAND_TIMEOUT_SECONDS,
    BoundedProcessResult,
    ReviewRefusal,
)
from .review_process import BoundedProcessRequest, run_bounded_process
from .review_runtime import (
    _canonical_existing_path,
    _refuse_git_environment_overrides,
    _resolve_host_executable,
)


def hardened_git_environment() -> dict[str, str]:
    _refuse_git_environment_overrides(os.environ)
    environment = dict(os.environ)
    environment.update(
        {
            "GIT_ATTR_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_NO_REPLACE_OBJECTS": "1",
            "GIT_OPTIONAL_LOCKS": "0",
            "GIT_TERMINAL_PROMPT": "0",
        }
    )
    return environment


def run_git(
    repository: Path,
    *arguments: str,
    check: bool = True,
) -> BoundedProcessResult:
    root = _canonical_existing_path(repository, label="Git repository")
    git = _resolve_host_executable("git", repository=root, search_path=True, label="git")
    attributes_file = "NUL" if os.name == "nt" else "/dev/null"
    command = (
        str(git), "--no-pager", "--no-replace-objects",
        "-c", f"core.attributesFile={attributes_file}",
        "-c", "core.autocrlf=false", "-c", "core.safecrlf=true",
        "-c", "core.longpaths=true", "-c", "core.fsmonitor=false",
        "-c", f"core.hooksPath={attributes_file}", *arguments,
    )
    result = run_bounded_process(
        BoundedProcessRequest(
            command=tuple(command), cwd=root, env=hardened_git_environment(),
            deadline=git_deadline(arguments),
        )
    )
    if result.timed_out or result.overflow_stream:
        reason = "timeout" if result.timed_out else f"{result.overflow_stream} overflow"
        raise ReviewRefusal("GIT_COMMAND_REFUSED", f"Git command exceeded its bound: {reason}")
    if check and result.returncode != 0:
        raise ReviewRefusal(
            "GIT_COMMAND_FAILED",
            f"git {arguments[0] if arguments else ''} exited {result.returncode}: "
            f"{(result.stderr or result.stdout)[:400]}",
        )
    return result


def git_deadline(arguments: tuple[str, ...]) -> float:
    timeout = (
        WORKTREE_COMMAND_TIMEOUT_SECONDS
        if arguments[:2] in (("worktree", "add"), ("worktree", "remove"))
        else CONTROL_COMMAND_TIMEOUT_SECONDS
    )
    return time.monotonic() + timeout
