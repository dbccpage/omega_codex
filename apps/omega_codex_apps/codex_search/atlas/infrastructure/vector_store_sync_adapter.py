"""VectorStoreSyncPort adapter reading `omega_engine_applications/omega_codex_apps/codex_search/stores_config.json` with embedding_text_sha256 delta reuse."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
from typing import Any, Sequence

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import VectorStoreLocator
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.ports import OpenAIVectorStorePort
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result


class VectorStoreSyncAdapter:
    """Incremental Vector Store sync adapter honoring `stores_config.json` and zero-budget guard."""

    def __init__(
        self,
        config_path: Path,
        openai_adapter: OpenAIVectorStorePort | None = None,
    ) -> None:
        self._config_path = Path(config_path)
        self._openai = openai_adapter

    def load_config(self) -> dict[str, Any]:
        if not self._config_path.is_file():
            return {"primary_store_id": "", "stores": [], "max_files_per_store": 9950}
        return json.loads(self._config_path.read_text(encoding="utf-8"))

    def plan_sync_delta(
        self,
        known_hashes: set[str],
        candidates: Sequence[dict[str, Any]],
    ) -> Result[dict[str, Any], Refusal]:
        cfg = self.load_config()
        reused: list[dict[str, Any]] = []
        to_upload: list[dict[str, Any]] = []
        for item in candidates:
            digest = str(item.get("embedding_text_sha256", "")).strip()
            if digest and digest in known_hashes:
                reused.append(dict(item))
            else:
                to_upload.append(dict(item))
        return Ok(
            {
                "primary_store_id": cfg.get("primary_store_id", ""),
                "configured_stores": cfg.get("stores", []),
                "max_files_per_store": int(cfg.get("max_files_per_store", 9950)),
                "reused_count": len(reused),
                "upload_count": len(to_upload),
                "reused": reused,
                "to_upload": to_upload,
            }
        )

    def sync_batch(
        self,
        store_id: str,
        items: Sequence[dict[str, Any]],
        allow_remote: bool,
    ) -> Result[dict[str, Any], Refusal]:
        if not allow_remote:
            return Err(
                Refusal(
                    AtlasErrorCode.ZERO_BUDGET_GUARD,
                    "Remote vector store sync blocked in zero-budget mode (allow_remote=False)",
                )
            )
        api_key = os.environ.get("OPENAI_API_KEY", "").strip()
        if not api_key:
            return Err(
                Refusal(
                    AtlasErrorCode.ZERO_BUDGET_GUARD,
                    "OPENAI_API_KEY is required when allow_remote=True",
                )
            )
        if self._openai is None:
            return Err(
                Refusal(
                    AtlasErrorCode.ZERO_BUDGET_GUARD,
                    "OpenAI adapter is required when allow_remote=True",
                )
            )
        clean_store = str(store_id).strip() if isinstance(store_id, str) else ""
        if not clean_store:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "store_id is required"))

        cfg = self.load_config()
        known_ids = {s.get("id") for s in cfg.get("stores", []) if isinstance(s, dict) and s.get("id")}
        if known_ids and clean_store not in known_ids:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Store id {clean_store!r} not declared in {self._config_path.name}",
                )
            )
        if not items:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    "sync_batch requires at least one item when allow_remote=True",
                )
            )

        prepared_items: list[dict[str, Any]] = []
        for idx, item in enumerate(items):
            if not isinstance(item, dict):
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"sync_batch item at index {idx} must be a dict",
                    )
                )
            filename = str(item.get("upload_filename") or item.get("filename") or "").strip()
            if not filename and item.get("record_id"):
                filename = f"{str(item['record_id']).strip()}.md"
            if not filename:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"sync_batch item at index {idx} requires upload_filename, filename, or record_id",
                    )
                )

            raw_bytes: bytes | None = None
            if isinstance(item.get("raw_bytes"), (bytes, bytearray)):
                raw_bytes = bytes(item["raw_bytes"])
            elif isinstance(item.get("text"), str):
                raw_bytes = item["text"].encode("utf-8")
            elif isinstance(item.get("content"), str):
                raw_bytes = item["content"].encode("utf-8")
            elif item.get("local_md_path"):
                md_path = Path(str(item["local_md_path"]))
                if not md_path.is_file():
                    return Err(
                        Refusal(
                            AtlasErrorCode.VALIDATION_ERROR,
                            f"sync_batch item {filename!r} local_md_path not found: {md_path}",
                        )
                    )
                try:
                    raw_bytes = md_path.read_bytes()
                except OSError as exc:
                    return Err(
                        Refusal(
                            AtlasErrorCode.VALIDATION_ERROR,
                            f"sync_batch item {filename!r} unreadable local_md_path {md_path}: {exc}",
                        )
                    )
                expected_sha = item.get("sha256") or item.get("content_sha256")
                if isinstance(expected_sha, str) and expected_sha.strip():
                    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
                    if actual_sha != expected_sha.strip():
                        return Err(
                            Refusal(
                                AtlasErrorCode.VALIDATION_ERROR,
                                f"sync_batch item {filename!r} SHA-256 mismatch for {md_path}",
                            )
                        )

            if not raw_bytes:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"sync_batch item {filename!r} has missing or empty content",
                    )
                )

            prepared_entry: dict[str, Any] = {
                **item,
                "upload_filename": filename,
                "raw_bytes": raw_bytes,
            }
            prepared_items.append(prepared_entry)

        res = self._openai.upload_and_attach_batch(api_key, clean_store, prepared_items)
        if res.is_err:
            return res
        payload = res.unwrap()
        if (
            not isinstance(payload, dict)
            or payload.get("status") != "SYNCED"
            or payload.get("synced_count") != len(prepared_items)
            or len(payload.get("file_ids") or ()) != len(prepared_items)
        ):
            return Err(
                Refusal(
                    AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                    f"OpenAI upload_and_attach_batch returned incomplete or invalid sync payload: {payload!r}",
                )
            )
        return Ok(payload)

    def resolve_locator(
        self,
        locator: VectorStoreLocator,
        allow_remote: bool = False,
    ) -> Result[dict[str, Any], Refusal]:
        cfg = self.load_config()
        known_ids = {s.get("id"): s for s in cfg.get("stores", []) if isinstance(s, dict)}
        store_meta = known_ids.get(locator.store_id)
        if not allow_remote:
            return Ok(
                {
                    "resolved_locally": store_meta is not None,
                    "store_id": locator.store_id,
                    "file_id": locator.file_id,
                    "chunk_id": locator.chunk_id,
                    "embedding_text_sha256": locator.embedding_text_sha256,
                    "store_meta": store_meta,
                }
            )
        api_key = os.environ.get("OPENAI_API_KEY", "").strip()
        if not api_key or self._openai is None:
            return Err(
                Refusal(
                    AtlasErrorCode.ZERO_BUDGET_GUARD,
                    "Remote VectorStoreLocator lookup requires OPENAI_API_KEY and OpenAI adapter",
                )
            )
        meta = self._openai.fetch_store_metadata(api_key, [locator.store_id])
        return Ok(
            {
                "resolved_locally": False,
                "store_id": locator.store_id,
                "file_id": locator.file_id,
                "remote_metadata": meta,
            }
        )
