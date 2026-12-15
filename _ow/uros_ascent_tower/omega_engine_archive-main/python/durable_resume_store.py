"""Filesystem-backed resume store for research iteration (runtime only)."""

from __future__ import annotations

import json
import os
import tempfile
from pathlib import Path
from typing import Any


class DurableResumeStore:
    """Persist job outcomes keyed by job_id + material hash."""

    def __init__(self, root: str | Path) -> None:
        self.root = Path(root)
        self.root.mkdir(parents=True, exist_ok=True)
        self._index_path = self.root / "resume_index.json"
        self._data: dict[str, dict[str, Any]] = {}
        if self._index_path.is_file():
            raw = json.loads(self._index_path.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                self._data = raw

    def get(self, job_id: str, material_sha256: str) -> dict[str, Any] | None:
        row = self._data.get(job_id)
        if row is None:
            return None
        if row.get("material_sha256") != material_sha256:
            return {
                "refusal": "HASH_COLLISION",
                "stored": row.get("material_sha256"),
                "requested": material_sha256,
            }
        return row.get("outcome")

    def put(self, job_id: str, material_sha256: str, outcome: dict[str, Any]) -> None:
        existing = self._data.get(job_id)
        if existing is not None and existing.get("material_sha256") != material_sha256:
            raise ValueError(f"resume store refuses hash rebinding for {job_id[:12]}")
        self._data[job_id] = {
            "material_sha256": material_sha256,
            "outcome": outcome,
        }
        self._flush()

    def put_maintenance(self, landing_sha256: str, receipt: dict[str, Any]) -> None:
        key = f"maint:{landing_sha256}"
        if key in self._data:
            return
        self._data[key] = {"material_sha256": landing_sha256, "outcome": receipt}
        self._flush()

    def get_maintenance(self, landing_sha256: str) -> dict[str, Any] | None:
        row = self._data.get(f"maint:{landing_sha256}")
        return None if row is None else row.get("outcome")

    def _flush(self) -> None:
        payload = (
            json.dumps(self._data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
        )
        fd, tmp = tempfile.mkstemp(prefix=".resume_", dir=str(self.root))
        try:
            with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
                handle.write(payload)
                handle.flush()
                os.fsync(handle.fileno())
            os.replace(tmp, self._index_path)
        finally:
            if os.path.exists(tmp):
                try:
                    os.unlink(tmp)
                except OSError:
                    pass


__all__ = ["DurableResumeStore"]
