"""Use cases for content-addressed private Blob CAS with >256 KB truncation."""

from __future__ import annotations

from ..domain.models import BlobAccessMode, BlobMetadata, BlobObject, StorageError, StorageErrorCode
from ..domain.ports import CasObjectStorePort
from ..domain.result import Err, Result


class PutBlobCasUseCase:
    def __init__(self, store: CasObjectStorePort) -> None:
        self._store = store

    def execute(
        self,
        raw: bytes,
        content_type: str = "application/octet-stream",
    ) -> Result[BlobMetadata, StorageError]:
        if not isinstance(raw, (bytes, bytearray)):
            return Err(StorageError(StorageErrorCode.VALIDATION_ERROR, "Payload must be bytes"))
        return self._store.put_object(bytes(raw), content_type=content_type, access=BlobAccessMode.PRIVATE)


class GetBlobCasUseCase:
    def __init__(self, store: CasObjectStorePort) -> None:
        self._store = store

    def execute(self, storage_key: str) -> Result[BlobObject, StorageError]:
        cleaned = storage_key.strip()
        if not cleaned:
            return Err(StorageError(StorageErrorCode.VALIDATION_ERROR, "storage_key cannot be empty"))
        return self._store.get_object(cleaned, access=BlobAccessMode.PRIVATE)
