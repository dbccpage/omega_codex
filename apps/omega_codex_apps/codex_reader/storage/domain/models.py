"""Pure domain models, exact-type value objects, and >256 KB truncation rules."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import hashlib

MAX_INLINE_BLOB_BYTES = 262_144
HEAD_EXCERPT_BYTES = 8_192


class StorageErrorCode(str, Enum):
    NOT_FOUND = "NOT_FOUND"
    VALIDATION_ERROR = "VALIDATION_ERROR"
    BACKEND_ERROR = "BACKEND_ERROR"
    RATE_LIMITED = "RATE_LIMITED"
    HASH_MISMATCH = "HASH_MISMATCH"


@dataclass(frozen=True)
class StorageError:
    code: StorageErrorCode
    message: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.code, self.message) == (other.code, other.message)


class BlobAccessMode(str, Enum):
    PRIVATE = "private"


@dataclass(frozen=True)
class BlobMetadata:
    content_sha256: str
    byte_size: int
    content_type: str
    access: BlobAccessMode
    storage_key: str
    body_omitted: bool
    is_truncated: bool
    head_excerpt: str | None
    head_excerpt_bytes: int
    provider: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.content_sha256,
            self.byte_size,
            self.content_type,
            self.access,
            self.storage_key,
            self.body_omitted,
            self.is_truncated,
            self.head_excerpt,
            self.head_excerpt_bytes,
            self.provider,
        ) == (
            other.content_sha256,
            other.byte_size,
            other.content_type,
            other.access,
            other.storage_key,
            other.body_omitted,
            other.is_truncated,
            other.head_excerpt,
            other.head_excerpt_bytes,
            other.provider,
        )


@dataclass(frozen=True)
class BlobObject:
    metadata: BlobMetadata
    data: bytes | None


@dataclass(frozen=True)
class RateLimitResult:
    allowed: bool
    remaining: int
    limit: int
    reset_epoch_s: int
    backend: str


@dataclass(frozen=True)
class FeatureFlag:
    key: str
    value: object
    source: str


@dataclass(frozen=True)
class GraphSubgraph:
    root_id: str
    requires: tuple[str, ...]
    enables: tuple[str, ...]
    prerequisite_chain: tuple[str, ...]
    edges: tuple[dict[str, object], ...]


@dataclass(frozen=True)
class VectorSyncPlan:
    reused_hashes: tuple[str, ...]
    pending_items: tuple[dict[str, object], ...]
    provider: str


def build_cas_metadata(
    raw: bytes,
    content_type: str,
    provider: str,
    access: BlobAccessMode = BlobAccessMode.PRIVATE,
) -> BlobMetadata:
    """Compute SHA-256 CAS key and UTF-8-safe 8 KB head excerpt if >256 KB."""
    sha = hashlib.sha256(raw).hexdigest()
    size = len(raw)
    storage_key = f"cas/{sha}"
    if size <= MAX_INLINE_BLOB_BYTES:
        return BlobMetadata(
            content_sha256=sha,
            byte_size=size,
            content_type=content_type,
            access=access,
            storage_key=storage_key,
            body_omitted=False,
            is_truncated=False,
            head_excerpt=None,
            head_excerpt_bytes=0,
            provider=provider,
        )
    prefix = raw[:HEAD_EXCERPT_BYTES]
    while prefix:
        try:
            excerpt = prefix.decode("utf-8")
            break
        except UnicodeDecodeError:
            prefix = prefix[:-1]
    else:
        excerpt = ""
    return BlobMetadata(
        content_sha256=sha,
        byte_size=size,
        content_type=content_type,
        access=access,
        storage_key=storage_key,
        body_omitted=True,
        is_truncated=True,
        head_excerpt=excerpt,
        head_excerpt_bytes=len(excerpt.encode("utf-8")),
        provider=provider,
    )
