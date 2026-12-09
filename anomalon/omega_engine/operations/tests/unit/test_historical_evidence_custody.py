"""Exact Git-object custody for the retired operations evidence corpus."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
MANIFEST = ROOT / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011_custody.json"


def _entries(command: list[str], prefix: str) -> dict[str, str]:
    raw = subprocess.check_output(command, cwd=ROOT)
    entries: dict[str, str] = {}
    for row in raw.split(b"\0"):
        if not row:
            continue
        metadata, raw_path = row.split(b"\t", 1)
        path = raw_path.decode("utf-8")
        fields = metadata.split()
        object_id = fields[2] if fields[1] == b"blob" else fields[1]
        entries[path.removeprefix(prefix)] = object_id.decode("ascii")
    return entries


def test_every_retired_evidence_blob_has_exact_receipt_custody() -> None:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    source_root = manifest["source_path"]
    custody_root = manifest["custody_path"]

    source = _entries(
        ["git", "ls-tree", "-r", "-z", manifest["source_commit"], "--", source_root],
        source_root + "/",
    )
    custody = _entries(
        ["git", "ls-files", "-s", "-z", "--", custody_root],
        custody_root + "/",
    )
    source_tree = subprocess.check_output(
        ["git", "rev-parse", f"{manifest['source_commit']}:{source_root}"],
        cwd=ROOT,
        text=True,
    ).strip()

    assert len(source) == manifest["tracked_file_count"] == 2594
    assert source_tree == manifest["source_tree"]
    assert custody == source
    assert not (ROOT / source_root).exists()
