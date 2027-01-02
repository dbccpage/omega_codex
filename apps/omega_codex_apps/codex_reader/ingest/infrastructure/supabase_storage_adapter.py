"""Supabase Storage REST adapter implementing BlobStorePort (service_role writer only)."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

from ..domain.errors import ErrorCode, ReaderIngestError
from ..domain.result import Err, Ok, Result


class SupabaseStorageBlobAdapter:
    """Uploads immutable content-addressed blobs and wall posters to private bucket `codex-reader`."""

    def __init__(
        self,
        supabase_url: str,
        service_role_key: str,
        bucket: str = "codex-reader",
        timeout_seconds: float = 30.0,
        max_workers: int = 12,
    ) -> None:
        self._base_url = supabase_url.rstrip("/")
        self._service_role_key = service_role_key
        self._bucket = bucket
        self._timeout = timeout_seconds
        self._max_workers = max(1, max_workers)

    def ensure_private_bucket(self) -> Result[None, ReaderIngestError]:
        """Idempotently create the private Storage bucket `codex-reader`."""
        url = f"{self._base_url}/storage/v1/bucket"
        payload = json.dumps(
            {"id": self._bucket, "name": self._bucket, "public": False}
        ).encode("utf-8")
        req = urllib.request.Request(
            url,
            data=payload,
            method="POST",
            headers={
                "Authorization": f"Bearer {self._service_role_key}",
                "apikey": self._service_role_key,
                "Content-Type": "application/json",
            },
        )
        try:
            with urllib.request.urlopen(req, timeout=self._timeout) as resp:
                if 200 <= resp.status < 300:
                    return Ok(None)
                return Err(
                    ReaderIngestError(
                        code=ErrorCode.STORAGE_UPLOAD_FAILURE,
                        message=f"Create bucket {self._bucket} returned HTTP {resp.status}",
                    )
                )
        except urllib.error.HTTPError as exc:
            body = exc.read().decode("utf-8", errors="replace")[:300]
            if exc.code == 409 or "already exists" in body.lower():
                return Ok(None)
            return Err(
                ReaderIngestError(
                    code=ErrorCode.STORAGE_UPLOAD_FAILURE,
                    message=f"Create bucket {self._bucket} failed HTTP {exc.code}: {body}",
                )
            )
        except urllib.error.URLError as exc:
            return Err(
                ReaderIngestError(
                    code=ErrorCode.STORAGE_UPLOAD_FAILURE,
                    message=f"Create bucket {self._bucket} network error: {exc}",
                )
            )

    def put_object(
        self, storage_key: str, payload: bytes, content_type: str
    ) -> Result[None, ReaderIngestError]:
        encoded_key = urllib.parse.quote(storage_key.lstrip("/"), safe="/")
        url = f"{self._base_url}/storage/v1/object/{self._bucket}/{encoded_key}"
        req = urllib.request.Request(
            url,
            data=payload,
            method="POST",
            headers={
                "Authorization": f"Bearer {self._service_role_key}",
                "apikey": self._service_role_key,
                "Content-Type": content_type,
                "x-upsert": "true",
            },
        )
        try:
            with urllib.request.urlopen(req, timeout=self._timeout) as resp:
                if 200 <= resp.status < 300:
                    return Ok(None)
                return Err(
                    ReaderIngestError(
                        code=ErrorCode.STORAGE_UPLOAD_FAILURE,
                        message=f"Storage upload {storage_key} returned HTTP {resp.status}",
                    )
                )
        except urllib.error.HTTPError as exc:
            body = exc.read().decode("utf-8", errors="replace")[:300]
            return Err(
                ReaderIngestError(
                    code=ErrorCode.STORAGE_UPLOAD_FAILURE,
                    message=f"Storage upload {storage_key} failed HTTP {exc.code}: {body}",
                )
            )
        except urllib.error.URLError as exc:
            return Err(
                ReaderIngestError(
                    code=ErrorCode.STORAGE_UPLOAD_FAILURE,
                    message=f"Storage upload {storage_key} network error: {exc}",
                )
            )

    def _put_with_retry(
        self, storage_key: str, payload: bytes, content_type: str
    ) -> Result[None, ReaderIngestError]:
        last_err: ReaderIngestError | None = None
        for attempt in range(3):
            res = self.put_object(storage_key, payload, content_type)
            if res.is_ok():
                return res
            last_err = res.error
            time.sleep(0.4 * (attempt + 1))
        return Err(
            last_err
            or ReaderIngestError(
                code=ErrorCode.STORAGE_UPLOAD_FAILURE,
                message=f"Upload failed for {storage_key}",
            )
        )

    def put_objects(
        self, items: list[tuple[str, bytes, str]]
    ) -> Result[int, ReaderIngestError]:
        if not items:
            return Ok(0)
        total = len(items)
        completed = 0
        with ThreadPoolExecutor(max_workers=self._max_workers) as pool:
            futures = {
                pool.submit(self._put_with_retry, key, data, ctype): key
                for key, data, ctype in items
            }
            for fut in as_completed(futures):
                res = fut.result()
                if res.is_err():
                    return Err(res.error)
                completed += 1
                if completed % 500 == 0 or completed == total:
                    print(
                        f"Uploaded {completed}/{total} objects to bucket '{self._bucket}'...",
                        file=sys.stderr,
                        flush=True,
                    )
        return Ok(completed)
