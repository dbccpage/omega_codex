"""Private Supabase Storage CAS adapter with LocalCasAdapter fallback."""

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


class SupabaseCasAdapter:
    """Private Supabase Storage REST adapter (`codex-reader` bucket)."""

    def __init__(
        self,
        fallback_dir: Path,
        supabase_url: str | None = None,
        service_role_key: str | None = None,
        bucket: str = "codex-reader",
        opener: Any = None,
    ) -> None:
        self._url = (supabase_url if supabase_url is not None else os.environ.get("SUPABASE_URL", "")).strip().rstrip("/")
        self._key = (
            service_role_key if service_role_key is not None else os.environ.get("SUPABASE_SERVICE_ROLE_KEY", "")
        ).strip()
        self._bucket = bucket
        self._fallback = LocalCasAdapter(fallback_dir, provider_name="supabase_local_fallback")
        self._opener = opener

    def put_object(
        self,
        raw: bytes,
        content_type: str = "application/octet-stream",
        access: BlobAccessMode = BlobAccessMode.PRIVATE,
    ) -> Result[BlobMetadata, StorageError]:
        if not self._url or not self._key:
            return self._fallback.put_object(raw, content_type=content_type, access=access)

        meta = build_cas_metadata(raw, content_type=content_type, provider="supabase", access=access)
        endpoint = f"{self._url}/storage/v1/object/{self._bucket}/{meta.storage_key}"
        req = request.Request(
            endpoint,
            data=raw,
            method="POST",
            headers={
                "Authorization": f"Bearer {self._key}",
                "apikey": self._key,
                "Content-Type": content_type,
                "x-upsert": "true",
            },
        )
        try:
            open_fn = self._opener or request.urlopen
            with open_fn(req, timeout=20) as resp:
                if resp.status >= 400:
                    return Err(StorageError(StorageErrorCode.BACKEND_ERROR, f"Supabase Storage status {resp.status}"))
            return Ok(meta)
        except (error.URLError, OSError) as exc:
            return Err(StorageError(StorageErrorCode.BACKEND_ERROR, f"Supabase Storage PUT failed: {exc}"))

    def get_object(
        self,
        storage_key: str,
        access: BlobAccessMode = BlobAccessMode.PRIVATE,
    ) -> Result[BlobObject, StorageError]:
        if not self._url or not self._key:
            return self._fallback.get_object(storage_key, access=access)

        endpoint = f"{self._url}/storage/v1/object/{self._bucket}/{storage_key.lstrip('/')}"
        req = request.Request(
            endpoint,
            method="GET",
            headers={
                "Authorization": f"Bearer {self._key}",
                "apikey": self._key,
            },
        )
        try:
            open_fn = self._opener or request.urlopen
            with open_fn(req, timeout=20) as resp:
                raw = resp.read()
            meta = build_cas_metadata(raw, content_type="application/octet-stream", provider="supabase", access=access)
            return Ok(BlobObject(metadata=meta, data=None if meta.body_omitted else raw))
        except error.HTTPError as exc:
            if exc.code == 404:
                return Err(StorageError(StorageErrorCode.NOT_FOUND, f"Blob not found: {storage_key}"))
            return Err(StorageError(StorageErrorCode.BACKEND_ERROR, f"Supabase Storage GET failed: {exc}"))
        except (error.URLError, OSError) as exc:
            return Err(StorageError(StorageErrorCode.BACKEND_ERROR, f"Supabase Storage GET failed: {exc}"))
