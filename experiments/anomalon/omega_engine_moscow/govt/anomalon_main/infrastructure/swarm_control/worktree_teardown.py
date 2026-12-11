"""Non-force worktree teardown (STORY-033-003)."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class TeardownResult:
    removed: bool
    residual: str | None
    used_force: bool


def teardown(
    *,
    is_dirty: bool,
    force: bool = False,
) -> TeardownResult:
    if is_dirty and not force:
        return TeardownResult(False, "DIRTY_WORKTREE_BLOCKED", False)
    if force:
        return TeardownResult(True, "FORCE_USED_HUMAN_ONLY", True)
    return TeardownResult(True, None, False)
