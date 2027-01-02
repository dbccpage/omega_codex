"""SHA-256 CAS blob store, triage registry, and ProposalV2 disk stager.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import tempfile
from typing import Any, Dict, Tuple

from ...domain.models.external_ingest import (
    BLOB_HEAD_EXCERPT_BYTES,
    BLOB_TRUNCATION_THRESHOLD_BYTES,
    BlobStorageRecord,
)
from ...domain.ports.external_ingest_port import CasIngestStorePort
from .dag_v2_fs_reader import resolve_workspace_root


def _utf8_head_excerpt(raw_bytes: bytes, max_bytes: int = BLOB_HEAD_EXCERPT_BYTES) -> str:
    if not raw_bytes:
        return ""
    sliced = raw_bytes[:max_bytes]
    return sliced.decode("utf-8", errors="ignore")


class CasIngestStore(CasIngestStorePort):
    """Stores CAS blobs under `<workspace>/storage/blobs/<sha256>` and stages proposals."""

    def __init__(self, workspace_root: Path | str | None = None) -> None:
        self._workspace = resolve_workspace_root(workspace_root)

    @property
    def workspace_root(self) -> Path:
        return self._workspace

    def store_blob(self, raw_bytes: bytes) -> Tuple[BlobStorageRecord, bool]:
        digest = hashlib.sha256(raw_bytes).hexdigest()
        byte_size = len(raw_bytes)
        blobs_dir = self._workspace / "storage" / "blobs"
        blobs_dir.mkdir(parents=True, exist_ok=True)
        blob_path = blobs_dir / digest
        storage_key = f"storage/blobs/{digest}"

        deduplicated = blob_path.is_file()
        if not deduplicated:
            fd, tmp_name = tempfile.mkstemp(prefix=f".blob_{digest[:8]}_", dir=str(blobs_dir))
            tmp_path = Path(tmp_name)
            try:
                with os.fdopen(fd, "wb") as handle:
                    handle.write(raw_bytes)
                    handle.flush()
                os.replace(tmp_path, blob_path)
            except BaseException:
                if tmp_path.exists():
                    tmp_path.unlink(missing_ok=True)
                raise

        if byte_size > BLOB_TRUNCATION_THRESHOLD_BYTES:
            record = BlobStorageRecord(
                storage_key=storage_key,
                content_sha256=digest,
                byte_size=byte_size,
                body_omitted=True,
                is_truncated=True,
                head_excerpt=_utf8_head_excerpt(raw_bytes),
            )
        else:
            record = BlobStorageRecord(
                storage_key=storage_key,
                content_sha256=digest,
                byte_size=byte_size,
                body_omitted=False,
                is_truncated=False,
                head_excerpt="",
            )
        return record, deduplicated

    def _triage_registry_path(self) -> Path:
        # Kept under dag/v2/proposals/ so duplicate ingests never alter storage/ file count.
        return self._workspace / "dag" / "v2" / "proposals" / "source_triage_registry.jsonl"

    def lookup_triage(self, source_sha256: str) -> Dict[str, Any] | None:
        reg_path = self._triage_registry_path()
        if not reg_path.is_file():
            return None
        latest: Dict[str, Any] | None = None
        for line in reg_path.read_text(encoding="utf-8", errors="replace").splitlines():
            if not line.strip():
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError:
                continue
            if isinstance(obj, dict) and obj.get("sha256") == source_sha256:
                latest = obj
        return latest

    def record_triage(self, entry: Dict[str, Any]) -> None:
        reg_path = self._triage_registry_path()
        reg_path.parent.mkdir(parents=True, exist_ok=True)
        with reg_path.open("a", encoding="utf-8", newline="\n") as handle:
            handle.write(json.dumps(entry, sort_keys=True, ensure_ascii=False) + "\n")

    def stage_proposal(self, proposal_v2: Dict[str, Any]) -> str:
        proposals_dir = self._workspace / "dag" / "v2" / "proposals"
        proposals_dir.mkdir(parents=True, exist_ok=True)
        pid = str(proposal_v2["proposal_id"])
        target = proposals_dir / f"{pid}.json"
        fd, tmp_name = tempfile.mkstemp(prefix=f".prop_{pid[:12]}_", dir=str(proposals_dir))
        tmp_path = Path(tmp_name)
        try:
            with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
                handle.write(json.dumps(proposal_v2, indent=2, sort_keys=True, ensure_ascii=False) + "\n")
            os.replace(tmp_path, target)
        except BaseException:
            if tmp_path.exists():
                tmp_path.unlink(missing_ok=True)
            raise
        return str(target)


__all__ = ["CasIngestStore"]
