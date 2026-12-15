"""Independent Paper Sweep bundle replay and tamper refusal."""

from __future__ import annotations

import hashlib
import json
import shutil
from pathlib import Path

import pytest

from omega_pipelines.paper_bundle_verify import (
    BundleVerifyError,
    verify_paper_sweep_bundle,
)
from omega_pipelines.paper_sweep_coordinator import (
    PaperSweepCoordinator,
    TEST_PAPER_SHA256,
)

_PAPER = (
    Path(__file__).resolve().parent
    / "fixtures"
    / "009_gtoc_ground_up_iteration"
    / "001_gtoc_time.md"
)

# Stable fixture outside ephemeral runs/ (must survive run cleanup).
_GOLDEN = (
    Path(__file__).resolve().parents[1]
    / "tests_mvp"
    / "fixtures"
    / "paper_sweep_v1_pilot_001_gtoc_time"
)


def _copy_bundle(src: Path, dst: Path) -> Path:
    if dst.exists():
        shutil.rmtree(dst)
    shutil.copytree(src, dst)
    return dst


def test_stable_golden_fixture_independent_of_runs_dir() -> None:
    """Golden fixture lives under tests_mvp/fixtures, not ephemeral runs/."""
    assert _GOLDEN.is_dir()
    assert "tests_mvp" in _GOLDEN.parts
    assert "fixtures" in _GOLDEN.parts
    assert "runs" not in _GOLDEN.parts


def test_checked_in_pilot_bundle_replays_and_rejects_tamper(tmp_path: Path) -> None:
    """Golden bundle independently replays; tampering any critical surface fails."""
    assert _GOLDEN.is_dir(), "checked-in pilot bundle must exist"
    source_before = _PAPER.read_bytes()
    assert hashlib.sha256(source_before).hexdigest() == TEST_PAPER_SHA256

    # Clean verification of the committed golden bundle (read-only).
    result = verify_paper_sweep_bundle(_GOLDEN)
    assert result.status == "REPLAY_PASS"
    assert result.source_sha256 == TEST_PAPER_SHA256
    assert result.oracle_needed is True
    assert result.authority_effect == "None"
    assert result.module_relpath.startswith("dda/modules/")
    assert "OracleNeeded" in result.workflow_state

    # Manifest integrity: every artifact present and hashed.
    manifest = json.loads((_GOLDEN / "manifest.json").read_text(encoding="utf-8"))
    assert len(manifest["artifacts"]) == result.artifact_count
    assert "events.jsonl" in manifest["artifacts"]
    assert (_GOLDEN / "events.jsonl").is_file()
    assert "manifest.json" not in manifest["artifacts"]

    # Source paper and repo outside the bundle are untouched.
    assert _PAPER.read_bytes() == source_before
    outside_probe = tmp_path / "outside_must_stay_empty"
    outside_probe.mkdir()
    before_outside = list(outside_probe.iterdir())

    # Work only on a temp copy for tamper cases.
    working = _copy_bundle(_GOLDEN, tmp_path / "bundle_work")
    assert verify_paper_sweep_bundle(working).status == "REPLAY_PASS"

    def remanifest_with(path: Path, rel: str, data: bytes) -> None:
        """Rewrite a file and leave the manifest hash stale (detectable tamper)."""
        target = path / rel
        target.write_bytes(data)

    # Candidate tamper
    remanifest_with(working, "output/candidate_paper.md", b"# tampered candidate\n")
    with pytest.raises(BundleVerifyError):
        verify_paper_sweep_bundle(working)

    # Restore from golden and tamper proposal
    working = _copy_bundle(_GOLDEN, tmp_path / "bundle_proposal")
    prop = json.loads((working / "dda" / "proposal.json").read_text(encoding="utf-8"))
    prop["candidate_sha256"] = "0" * 64
    (working / "dda" / "proposal.json").write_text(
        json.dumps(prop, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    with pytest.raises(BundleVerifyError):
        verify_paper_sweep_bundle(working)

    # Patch tamper
    working = _copy_bundle(_GOLDEN, tmp_path / "bundle_patch")
    (working / "output" / "proposed_update.patch").write_text(
        "# empty tamper\n", encoding="utf-8"
    )
    with pytest.raises(BundleVerifyError):
        verify_paper_sweep_bundle(working)

    # Module tamper
    working = _copy_bundle(_GOLDEN, tmp_path / "bundle_module")
    module_rel = json.loads(
        (working / "dda" / "replay_receipt.json").read_text(encoding="utf-8")
    )["module_relpath"]
    (working / module_rel).write_text("# tampered module\n", encoding="utf-8")
    with pytest.raises(BundleVerifyError):
        verify_paper_sweep_bundle(working)

    # Receipt tamper (module path points outside bundle)
    working = _copy_bundle(_GOLDEN, tmp_path / "bundle_receipt")
    receipt = json.loads(
        (working / "dda" / "replay_receipt.json").read_text(encoding="utf-8")
    )
    receipt["module_relpath"] = (
        "omega_discrete_deformation_algebra/generated/p001_gtoc_time/evil/step.py"
    )
    (working / "dda" / "replay_receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    with pytest.raises(BundleVerifyError):
        verify_paper_sweep_bundle(working)

    # Manifest tamper (wrong hash for an existing file)
    working = _copy_bundle(_GOLDEN, tmp_path / "bundle_manifest")
    man = json.loads((working / "manifest.json").read_text(encoding="utf-8"))
    first_key = next(iter(man["artifacts"]))
    man["artifacts"][first_key] = "f" * 64
    (working / "manifest.json").write_text(
        json.dumps(man, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    with pytest.raises(BundleVerifyError):
        verify_paper_sweep_bundle(working)

    # Fabricated closed I3 handoff is not certifiable (even with matching hash).
    working = _copy_bundle(_GOLDEN, tmp_path / "bundle_i3")
    handoff_rel = "receipts/adversary_handoff.json"
    handoff = json.loads((working / handoff_rel).read_text(encoding="utf-8"))
    handoff["closed"] = True
    handoff["required_independence"] = "I3_CROSS_MODEL"
    handoff["workflow_state"] = "ADVERSARY_CLOSED"
    handoff_bytes = (
        json.dumps(handoff, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    ).encode("utf-8")
    (working / handoff_rel).write_bytes(handoff_bytes)
    man = json.loads((working / "manifest.json").read_text(encoding="utf-8"))
    man["artifacts"][handoff_rel] = hashlib.sha256(handoff_bytes).hexdigest()
    man["workflow_state"] = "ADVERSARY_CLOSED"
    man["workflow_terminal"] = "StabilizedSurvivor"
    (working / "manifest.json").write_text(
        json.dumps(man, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    with pytest.raises(BundleVerifyError, match="I3|OracleNeeded|closed"):
        verify_paper_sweep_bundle(working)

    # Verification must not create files outside tmp_path copies / golden.
    assert list(outside_probe.iterdir()) == before_outside
    assert _PAPER.read_bytes() == source_before


def test_fresh_coordinator_bundle_verifies(tmp_path: Path) -> None:
    paper = _PAPER
    before = paper.read_bytes()
    report = PaperSweepCoordinator(
        output_root=tmp_path / "009_gtoc_ground_up_iteration" / "001_gtoc_time",
        expected_sha256=TEST_PAPER_SHA256,
    ).run(paper, run_id="verify_fresh_run")
    result = verify_paper_sweep_bundle(report.bundle_dir)
    assert result.status == "REPLAY_PASS"
    assert result.module_relpath.startswith("dda/modules/")
    receipt = json.loads(
        Path(report.bundle_dir, "dda", "replay_receipt.json").read_text(
            encoding="utf-8"
        )
    )
    assert receipt["module_relpath"] == result.module_relpath
    assert (Path(report.bundle_dir) / "events.jsonl").is_file()
    assert paper.read_bytes() == before
