"""Port protocol for reading committed Git snapshots and trees."""

from __future__ import annotations

from contextlib import AbstractContextManager
from typing import Callable, Protocol, Tuple

from ..rop import Refusal, Result


class GitRepositoryPort(Protocol):
    """Protocol for read-only access to Git revisions, trees, blobs, and staged index."""

    def resolve_commit(self, revision: str) -> Result[str, Refusal]:
        """Resolve a ref or commit expression to a 40-char commit SHA."""
        ...

    def read_blob(self, revision: str, path: str) -> Result[bytes, Refusal]:
        """Read exact raw bytes of `revision:path`."""
        ...

    def list_tree_blobs(
        self,
        revision: str,
        paths: tuple[str, ...] = (),
        include_sizes: bool = False,
    ) -> Result[dict[str, tuple[str, str, int]], Refusal]:
        """Return mapping path -> (git_mode, git_oid, byte_size_or_0)."""
        ...

    def list_staged_files(self) -> Result[list[tuple[str, str, str, str]], Refusal]:
        """Return list of (path, mode, oid, stage) from git ls-files --stage."""
        ...

    def commit_epoch(self, revision: str) -> Result[int, Refusal]:
        """Return UNIX commit timestamp for `revision`."""
        ...

    def open_snapshot_blobs(
        self, revision: str
    ) -> AbstractContextManager[Result[Tuple[dict[str, bytes], Callable[[str], bytes]], Refusal]]:
        """Open a batched blob reader context for `revision`."""
        ...
