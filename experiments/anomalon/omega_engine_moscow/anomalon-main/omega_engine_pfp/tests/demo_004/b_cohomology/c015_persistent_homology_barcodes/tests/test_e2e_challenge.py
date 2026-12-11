"""End-to-end challenge integration test for C015."""

from __future__ import annotations

import json
import pathlib
import pytest

from omega_engine_pfp.tests.demo_004.b_cohomology.c015_persistent_homology_barcodes.governance import (
    commit_reveal_runner,
)
from omega_engine_pfp.tests.demo_004.b_cohomology.c015_persistent_homology_barcodes.governance.commit_reveal_runner import (
    run_provisional_evaluation,
)

C015_DIR = pathlib.Path(__file__).parent.parent
MANIFEST_PATH = C015_DIR / "judge_packet" / "manifest.json"


@pytest.fixture(autouse=True)
def _isolated_manifest(tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch) -> None:
    data = json.loads(commit_reveal_runner.MANIFEST_FILE.read_text(encoding="utf-8"))
    data["files"] = {
        rel: commit_reveal_runner.sha256_of_file(C015_DIR / rel) for rel in data["files"]
    }
    tmp_manifest = tmp_path / "manifest.json"
    tmp_manifest.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")
    monkeypatch.setattr(commit_reveal_runner, "MANIFEST_FILE", tmp_manifest)


def test_manifest_integrity():
    assert MANIFEST_PATH.is_file()
    data = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    files = data["files"]
    assert len(files) == data["file_count"]
    # Check ordinal sorting
    keys = list(files.keys())
    sorted_keys = sorted(keys, key=lambda s: s.encode("utf-8"))
    assert keys == sorted_keys, "Manifest keys are not strictly sorted by ordinal UTF-8 byte order"


def test_full_pipeline_verdict():
    receipt = run_provisional_evaluation()
    assert receipt["provisional_verdict"]["verdict"] != "PASS_TO_MASTER"
    assert receipt["provisional_verdict"]["details"]["commit_reveal_enforced"] is False
