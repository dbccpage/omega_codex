"""Domain ports (abstract interfaces) implemented by infrastructure adapters."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Protocol

from .entities import SnapshotBundle
from .errors import ReaderIngestError
from .result import Result
from .value_objects import GitRevision


@dataclass(frozen=True)
class GitTreeEntry:
    path: str
    git_mode: str
    git_blob: str
    byte_size: int


class GitSourcePort(Protocol):
    """Read-only port over committed Git objects (never mutates the working tree)."""

    def resolve_revision(self, ref: str) -> Result[GitRevision, ReaderIngestError]: ...

    def is_path_dirty(self, path_prefix: str) -> Result[bool, ReaderIngestError]: ...

    def list_tree(
        self, revision: GitRevision, path_prefix: str | None = None
    ) -> Result[dict[str, GitTreeEntry], ReaderIngestError]: ...

    def read_file(
        self, revision: GitRevision, path: str
    ) -> Result[bytes, ReaderIngestError]: ...

    def read_blob(self, git_blob: str) -> Result[bytes, ReaderIngestError]: ...


class SnapshotRepositoryPort(Protocol):
    """Transactional snapshot writer port (Postgres / test double)."""

    def publish_snapshot(
        self, bundle: SnapshotBundle
    ) -> Result[int, ReaderIngestError]: ...


class BlobStorePort(Protocol):
    """Content-addressed object storage port (Supabase Storage / local preview)."""

    def put_object(
        self, storage_key: str, payload: bytes, content_type: str
    ) -> Result[None, ReaderIngestError]: ...

    def put_objects(
        self, items: list[tuple[str, bytes, str]]
    ) -> Result[int, ReaderIngestError]: ...


class SnapshotParserPort(Protocol):
    """Anti-Corruption Layer parser port turning raw committed Git objects into a SnapshotBundle."""

    def build_bundle(
        self,
        revision: GitRevision,
        git_source: GitSourcePort,
    ) -> Result[SnapshotBundle, ReaderIngestError]: ...

