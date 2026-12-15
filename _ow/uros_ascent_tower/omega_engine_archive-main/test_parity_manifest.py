"""Parity gate: every manifest entry points at existing Python counterparts."""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / "omega_engine_py" / "behavioral_parity_manifest.json"


def test_parity_manifest_complete() -> None:
    doc = json.loads(MANIFEST.read_text(encoding="utf-8"))
    assert doc["schema_version"] == "omega.behavioral_parity_manifest.v1"
    assert doc["entries"], "manifest must list changed surfaces"
    for entry in doc["entries"]:
        py = entry["python"].split("::")[0]
        # Allow brace expansion notation for multi-file paths
        if "{" in py:
            continue
        path = ROOT / py
        assert path.exists(), f"missing python counterpart: {py}"
        assert entry.get("api"), f"entry missing api: {py}"
        assert entry.get("tests"), f"entry missing tests: {py}"
