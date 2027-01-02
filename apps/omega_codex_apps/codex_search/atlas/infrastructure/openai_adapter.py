"""Urllib OpenAI Vector Store HTTP adapter implementing OpenAIVectorStorePort."""

from __future__ import annotations

import json
import time
from typing import Any, Callable, Sequence
import urllib.error
import urllib.request
import uuid

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result


def _mime_type_for_filename(filename: str) -> str:
    lower = filename.lower()
    if lower.endswith(".pdf"):
        return "application/pdf"
    if lower.endswith(".md"):
        return "text/markdown"
    return "text/plain"


def _encode_multipart_file_upload(
    *,
    boundary: str,
    purpose: str,
    filename: str,
    raw_bytes: bytes,
    content_type: str,
) -> bytes:
    safe_name = filename.replace('"', "_").replace("\r", "_").replace("\n", "_")
    parts = [
        f"--{boundary}\r\n".encode("utf-8"),
        b'Content-Disposition: form-data; name="purpose"\r\n\r\n',
        purpose.encode("utf-8"),
        b"\r\n",
        f"--{boundary}\r\n".encode("utf-8"),
        f'Content-Disposition: form-data; name="file"; filename="{safe_name}"\r\n'.encode("utf-8"),
        f"Content-Type: {content_type}\r\n\r\n".encode("utf-8"),
        raw_bytes,
        b"\r\n",
        f"--{boundary}--\r\n".encode("utf-8"),
    ]
    return b"".join(parts)


class UrllibOpenAIVectorStoreAdapter:
    """Direct HTTP client for OpenAI Vector Store metadata, search, and batch file uploads."""

    def __init__(
        self,
        *,
        poll_sleep: Callable[[float], None] | None = None,
        max_polls: int = 5,
    ) -> None:
        self._poll_sleep = poll_sleep if poll_sleep is not None else time.sleep
        self._max_polls = max(0, int(max_polls))

    def fetch_store_metadata(self, api_key: str, store_ids: list[str]) -> list[dict[str, Any]]:
        stores_out: list[dict[str, Any]] = []
        for sid in store_ids:
            req = urllib.request.Request(
                f"https://api.openai.com/v1/vector_stores/{sid}",
                headers={"Authorization": f"Bearer {api_key}", "OpenAI-Beta": "assistants=v2"},
            )
            try:
                with urllib.request.urlopen(req, timeout=15) as resp:
                    data = json.loads(resp.read().decode("utf-8"))
                    stores_out.append(
                        {
                            "id": data.get("id", sid),
                            "name": data.get("name"),
                            "status": data.get("status"),
                            "usage_bytes": data.get("usage_bytes"),
                            "file_counts": data.get("file_counts"),
                            "expires_after": data.get("expires_after"),
                        }
                    )
            except urllib.error.URLError as e:
                stores_out.append({"id": sid, "error": str(e)})
        return stores_out

    def search_stores(
        self, api_key: str, query: str, store_ids: list[str], max_num_results: int
    ) -> list[dict[str, Any]]:
        results_by_store: list[dict[str, Any]] = []
        for sid in store_ids:
            payload = json.dumps(
                {"query": query, "max_num_results": max_num_results, "rewrite_query": False}
            ).encode("utf-8")
            req = urllib.request.Request(
                f"https://api.openai.com/v1/vector_stores/{sid}/search",
                data=payload,
                method="POST",
                headers={
                    "Authorization": f"Bearer {api_key}",
                    "Content-Type": "application/json",
                    "OpenAI-Beta": "assistants=v2",
                },
            )
            try:
                with urllib.request.urlopen(req, timeout=20) as resp:
                    data = json.loads(resp.read().decode("utf-8"))
                    results_by_store.append({"vector_store_id": sid, "hits": data.get("data", [])})
            except urllib.error.URLError as e:
                results_by_store.append({"vector_store_id": sid, "error": str(e)})
        return results_by_store

    def upload_and_attach_batch(
        self,
        api_key: str,
        store_id: str,
        items: Sequence[dict[str, Any]],
    ) -> Result[dict[str, Any], Refusal]:
        clean_key = api_key.strip() if isinstance(api_key, str) else ""
        clean_store = store_id.strip() if isinstance(store_id, str) else ""
        if not clean_key or not clean_store:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    "api_key and store_id are required for upload_and_attach_batch",
                )
            )
        if not items:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    "upload_and_attach_batch requires at least one item",
                )
            )

        normalized: list[tuple[str, bytes, dict[str, Any] | None]] = []
        for idx, item in enumerate(items):
            if not isinstance(item, dict):
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Vector store upload item at index {idx} must be a dict",
                    )
                )
            filename = str(item.get("upload_filename") or item.get("filename") or "").strip()
            if not filename:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Vector store upload item at index {idx} is missing upload_filename/filename",
                    )
                )
            raw_val = item.get("raw_bytes")
            if isinstance(raw_val, (bytes, bytearray)):
                raw_bytes = bytes(raw_val)
            elif isinstance(item.get("text"), str):
                raw_bytes = item["text"].encode("utf-8")
            elif isinstance(item.get("content"), str):
                raw_bytes = item["content"].encode("utf-8")
            else:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Vector store upload item {filename!r} is missing raw_bytes/text/content",
                    )
                )
            if not raw_bytes:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Vector store upload item {filename!r} has empty payload",
                    )
                )
            attrs = item.get("attributes")
            if attrs is not None and not isinstance(attrs, dict):
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Vector store upload item {filename!r} attributes must be a dict",
                    )
                )
            normalized.append((filename, raw_bytes, attrs))

        uploaded_ids: list[str] = []
        batch_files: list[dict[str, Any]] = []
        try:
            for filename, raw_bytes, attrs in normalized:
                boundary = f"----CodexBoundary{uuid.uuid4().hex}"
                body = _encode_multipart_file_upload(
                    boundary=boundary,
                    purpose="assistants",
                    filename=filename,
                    raw_bytes=raw_bytes,
                    content_type=_mime_type_for_filename(filename),
                )
                req = urllib.request.Request(
                    "https://api.openai.com/v1/files",
                    data=body,
                    method="POST",
                    headers={
                        "Authorization": f"Bearer {clean_key}",
                        "Content-Type": f"multipart/form-data; boundary={boundary}",
                    },
                )
                with urllib.request.urlopen(req, timeout=30) as resp:
                    fdata = json.loads(resp.read().decode("utf-8"))
                file_id = str(fdata.get("id", "")).strip() if isinstance(fdata, dict) else ""
                if not file_id:
                    return Err(
                        Refusal(
                            AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                            f"OpenAI /v1/files response missing file id for {filename!r}",
                        )
                    )
                uploaded_ids.append(file_id)
                entry: dict[str, Any] = {"file_id": file_id}
                if attrs:
                    entry["attributes"] = attrs
                batch_files.append(entry)

            batch_payload = json.dumps({"files": batch_files}).encode("utf-8")
            batch_req = urllib.request.Request(
                f"https://api.openai.com/v1/vector_stores/{clean_store}/file_batches",
                data=batch_payload,
                method="POST",
                headers={
                    "Authorization": f"Bearer {clean_key}",
                    "Content-Type": "application/json",
                    "OpenAI-Beta": "assistants=v2",
                },
            )
            with urllib.request.urlopen(batch_req, timeout=30) as resp:
                bdata = json.loads(resp.read().decode("utf-8"))
            if not isinstance(bdata, dict):
                return Err(
                    Refusal(
                        AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                        "OpenAI file_batches response must be a JSON object",
                    )
                )
            batch_id = str(bdata.get("id", "")).strip()
            batch_status = str(bdata.get("status", "")).strip()
            if not batch_id:
                return Err(
                    Refusal(
                        AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                        "OpenAI file_batches response missing batch id",
                    )
                )

            polls = 0
            while batch_status == "in_progress" and polls < self._max_polls:
                self._poll_sleep(0.5)
                polls += 1
                poll_req = urllib.request.Request(
                    f"https://api.openai.com/v1/vector_stores/{clean_store}/file_batches/{batch_id}",
                    headers={
                        "Authorization": f"Bearer {clean_key}",
                        "OpenAI-Beta": "assistants=v2",
                    },
                )
                with urllib.request.urlopen(poll_req, timeout=20) as resp:
                    bdata = json.loads(resp.read().decode("utf-8"))
                batch_status = str(bdata.get("status", "")).strip() if isinstance(bdata, dict) else ""

            if batch_status != "completed":
                return Err(
                    Refusal(
                        AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                        f"OpenAI file batch {batch_id} did not complete (status={batch_status!r})",
                    )
                )
            raw_counts = bdata.get("file_counts")
            if (
                not isinstance(raw_counts, dict)
                or "completed" not in raw_counts
                or raw_counts["completed"] is None
                or isinstance(raw_counts["completed"], bool)
            ):
                return Err(
                    Refusal(
                        AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                        f"OpenAI file batch {batch_id} missing explicit file_counts.completed",
                    )
                )
            raw_failed = raw_counts.get("failed", 0)
            if isinstance(raw_failed, bool):
                return Err(
                    Refusal(
                        AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                        f"OpenAI file batch {batch_id} returned invalid boolean file_counts.failed",
                    )
                )
            failed_count = int(raw_failed or 0)
            completed_count = int(raw_counts["completed"])
            if failed_count != 0 or completed_count != len(uploaded_ids) or completed_count != len(normalized):
                return Err(
                    Refusal(
                        AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                        (
                            f"OpenAI file batch {batch_id} count mismatch: "
                            f"completed={completed_count}, failed={failed_count}, expected={len(uploaded_ids)}"
                        ),
                    )
                )
            return Ok(
                {
                    "status": "SYNCED",
                    "store_id": clean_store,
                    "batch_id": batch_id,
                    "file_ids": uploaded_ids,
                    "synced_count": len(uploaded_ids),
                    "file_counts": dict(raw_counts),
                }
            )
        except (
            urllib.error.HTTPError,
            urllib.error.URLError,
            TimeoutError,
            json.JSONDecodeError,
            ValueError,
            TypeError,
            OSError,
        ) as exc:
            return Err(
                Refusal(
                    AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                    f"OpenAI vector store upload_and_attach_batch failed: {exc}",
                )
            )
