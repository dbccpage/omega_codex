"""End-to-end challenge integration test."""

from __future__ import annotations

import json
import pathlib
import pytest

from omega_engine_pfp.tests.demo_004.b_cohomology.c018_signed_graph_frustration_index.governance import (
    commit_reveal_runner,
)
from omega_engine_pfp.tests.demo_004.b_cohomology.c018_signed_graph_frustration_index.governance.commit_reveal_runner import (
    run_provisional_evaluation,
)

C018_DIR = pathlib.Path(__file__).parent.parent


@pytest.fixture(autouse=True)
def _isolated_manifest(tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch) -> None:
    data = json.loads(commit_reveal_runner.MANIFEST_FILE.read_text(encoding="utf-8"))
    data["files"] = {
        rel: commit_reveal_runner.sha256_of_file(C018_DIR / rel) for rel in data["files"]
    }
    tmp_manifest = tmp_path / "manifest.json"
    tmp_manifest.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")
    monkeypatch.setattr(commit_reveal_runner, "MANIFEST_FILE", tmp_manifest)


def test_e2e_full_challenge_pipeline():
    receipt = run_provisional_evaluation()
    assert receipt["integrity_snapshot"]["solver_sha256"]
    assert receipt["evaluation"]["total_cases"] == 52  # duplicates removed 2026-09-29
    assert receipt["evaluation"]["passed_cases"] == 52
    assert receipt["evaluation"]["mutation_kill_rate"] == 1.0
    assert receipt["provisional_verdict"]["verdict"] == "REFERENCE_SELF_INCONSISTENT"
