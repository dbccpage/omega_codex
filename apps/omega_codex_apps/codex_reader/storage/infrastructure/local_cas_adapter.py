"""Local filesystem Content-Addressed Storage (CAS) adapter with private access metadata."""

from __future__ import annotations

import hashlib
from pathlib import Path

from ..domain.models import (
    BlobAccessMode,
    BlobMetadata,
    BlobObject,
    StorageError,
    StorageErrorCode,
    build_cas_metadata,
)
from ..domain.result import Err, Ok, Result


class LocalCasAdapter:
    """Zero-cost local disk CAS storing objects at `<root>/cas/<sha256>`."""

    def __init__(self, root_dir: Path, provider_name: str = "local_cas") -> None:
        self._root = Path(root_dir)
        self._provider = provider_name

    def _safe_path(self, storage_key: str) -> Path | None:
        cleaned = storage_key.strip().lstrip("/")
        if ".." in Path(cleaned).parts:
            return None
        target = (self._root / cleaned).resolve()
        root_resolved = self._root.resolve()
        if root_resolved not in target.parents and target != root_resolved:
            return None
        return target

    def put_object(
        self,
        raw: bytes,
        content_type: str = "application/octet-stream",
        access: BlobAccessMode = BlobAccessMode.PRIVATE,
    ) -> Result[BlobMetadata, StorageError]:
        meta = build_cas_metadata(raw, content_type=content_type, provider=self._provider, access=access)
        dest = self._safe_path(meta.storage_key)
        if dest is None:
            return Err(StorageError(StorageErrorCode.VALIDATION_ERROR, f"Invalid storage key: {meta.storage_key}"))
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
        return Ok(meta)

    def get_object(
        self,
        storage_key: str,
        access: BlobAccessMode = BlobAccessMode.PRIVATE,
    ) -> Result[BlobObject, StorageError]:
        path = self._safe_path(storage_key)
        if path is None or not path.is_file():
            return Err(StorageError(StorageErrorCode.NOT_FOUND, f"Blob not found: {storage_key}"))
        raw = path.read_bytes()
        expected_sha = storage_key.rsplit("/", 1)[-1]
        actual_sha = hashlib.sha256(raw).hexdigest()
        if len(expected_sha) == 64 and actual_sha != expected_sha:
            return Err(StorageError(StorageErrorCode.HASH_MISMATCH, f"CAS SHA-256 mismatch for {storage_key}"))
        meta = build_cas_metadata(raw, content_type="application/octet-stream", provider=self._provider, access=access)
        return Ok(BlobObject(metadata=meta, data=None if meta.body_omitted else raw))
