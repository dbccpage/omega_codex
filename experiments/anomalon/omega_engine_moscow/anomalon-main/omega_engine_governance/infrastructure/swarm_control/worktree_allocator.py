"""Worktree allocator from exact origin/main SHA (STORY-033-001).

Path identity is canonical; C:/repo/. is not distinct from C:/repo.
AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field

from ...domain.swarm_control import canonicalize_path, paths_equal


class AllocatorError(ValueError):
    def __init__(self, residual: str) -> None:
        self.residual = residual
        super().__init__(residual)


@dataclass
class WorktreeRegistry:
    entries: dict[str, Mapping[str, str]] = field(default_factory=dict)

    def allocate(
        self,
        *,
        worktree_id: str,
        path: str,
        branch: str,
        epoch_sha: str,
        known_main_shas: set[str],
        primary_main_path: str,
    ) -> Mapping[str, str]:
        if not epoch_sha:
            raise AllocatorError("MISSING_EPOCH_SHA")
        if epoch_sha not in known_main_shas:
            raise AllocatorError("EPOCH_NOT_ON_ORIGIN_MAIN")
        if paths_equal(path, primary_main_path):
            raise AllocatorError("MAIN_IS_LEDGER")
        if worktree_id in self.entries:
            raise AllocatorError("WORKTREE_ID_EXISTS")
        # Also refuse if another entry already owns this canonical path
        canon = canonicalize_path(path)
        for existing in self.entries.values():
            if canonicalize_path(existing["path"]) == canon:
                raise AllocatorError("WORKTREE_PATH_IN_USE")
        entry = {
            "worktree_id": worktree_id,
            "path": path,
            "branch": branch,
            "epoch_sha": epoch_sha,
            "path_canon": canon,
        }
        self.entries[worktree_id] = entry
        return entry
