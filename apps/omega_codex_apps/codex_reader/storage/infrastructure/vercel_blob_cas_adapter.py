"""Private Vercel Blob CAS adapter with clean LocalCasAdapter fallback when BLOB_READ_WRITE_TOKEN is absent."""

from __future__ import annotations

import os
from pathlib import Path
from typing import Any
from urllib import error, request

from ..domain.models import (
    BlobAccessMode,
    BlobMetadata,
    BlobObject,
    StorageError,
    StorageErrorCode,
    build_cas_metadata,
)
from ..domain.result import Err, Ok, Result
from .local_cas_adapter import LocalCasAdapter


class VercelBlobCasAdapter:
    """Private Vercel Blob REST adapter (`x-access: private`, SHA-256 keyed `cas/<sha256>`)."""

    def __init__(
        self,
        fallback_dir: Path,
        token: str | None = None,
        base_url: str = "https://blob.vercel-storage.com",
        opener: Any = None,
    ) -> None:
        self._token = (token if token is not None else os.environ.get("BLOB_READ_WRITE_TOKEN", "")).strip()
        self._base_url = base_url.rstrip("/")
        self._fallback = LocalCasAdapter(fallback_dir, provider_name="vercel_blob_local_fallback")
        self._opener = opener

    def put_object(
        self,
        raw: bytes,
        content_type: str = "application/octet-stream",
        access: BlobAccessMode = BlobAccessMode.PRIVATE,
    ) -> Result[BlobMetadata, StorageError]:
        if access != BlobAccessMode.PRIVATE:
            return Err(StorageError(StorageErrorCode.VALIDATION_ERROR, "Only private Blob access is permitted"))
        if not self._token:
            return self._fallback.put_object(raw, content_type=content_type, access=BlobAccessMode.PRIVATE)

        meta = build_cas_metadata(raw, content_type=content_type, provider="vercel_blob", access=BlobAccessMode.PRIVATE)
        url = f"{self._base_url}/{meta.storage_key}"
        req = request.Request(
            url,
            data=raw,
            method="PUT",
            headers={
                "Authorization": f"Bearer {self._token}",
                "Content-Type": content_type,
                "x-access": "private",
                "x-add-random-suffix": "0",
            },
        )
        try:
            open_fn = self._opener or request.urlopen
            with open_fn(req, timeout=20) as resp:
                if resp.status >= 400:
                    return Err(StorageError(StorageErrorCode.BACKEND_ERROR, f"Vercel Blob PUT status {resp.status}"))
            return Ok(meta)
        except (error.URLError, OSError) as exc:
            return Err(StorageError(StorageErrorCode.BACKEND_ERROR, f"Vercel Blob PUT failed: {exc}"))

    def get_object(
        self,
        storage_key: str,
        access: BlobAccessMode = BlobAccessMode.PRIVATE,
    ) -> Result[BlobObject, StorageError]:
        if access != BlobAccessMode.PRIVATE:
            return Err(StorageError(StorageErrorCode.VALIDATION_ERROR, "Only private Blob access is permitted"))
        if not self._token:
            return self._fallback.get_object(storage_key, access=BlobAccessMode.PRIVATE)

        url = f"{self._base_url}/{storage_key.lstrip('/')}"
        req = request.Request(
            url,
            method="GET",
            headers={
                "Authorization": f"Bearer {self._token}",
                "x-access": "private",
            },
        )
        try:
            open_fn = self._opener or request.urlopen
            with open_fn(req, timeout=20) as resp:
                raw = resp.read()
            meta = build_cas_metadata(
                raw, content_type="application/octet-stream", provider="vercel_blob", access=BlobAccessMode.PRIVATE
            )
            return Ok(BlobObject(metadata=meta, data=None if meta.body_omitted else raw))
        except error.HTTPError as exc:
            if exc.code == 404:
                return Err(StorageError(StorageErrorCode.NOT_FOUND, f"Blob not found: {storage_key}"))
            return Err(StorageError(StorageErrorCode.BACKEND_ERROR, f"Vercel Blob GET failed: {exc}"))
        except (error.URLError, OSError) as exc:
            return Err(StorageError(StorageErrorCode.BACKEND_ERROR, f"Vercel Blob GET failed: {exc}"))
