"""Fail-closed tests for the proposal-only paper sweeper."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_contract_core.kinds import AuthorityEffect
from omega_residual_families import (
    GROUND_STATE_RESIDUAL_SIGNATURE,
    ResidualFamilyId,
)
from omega_paper_hygiene import PaperSweeper


def _paper(
    tmp_path: Path, name: str = "001_gtoc_time.md", body: str = "# Time\n"
) -> Path:
    path = tmp_path / name
    path.write_text(body, encoding="utf-8")
    return path


def test_sweep_emits_immutable_evidence_without_mutating_paper(tmp_path: Path) -> None:
    paper = _paper(tmp_path)
    original = paper.read_bytes()
    evidence_dir = tmp_path / "evidence"

    report = PaperSweeper(str(evidence_dir)).sweep_paper(str(paper), max_steps=3)

    assert report.paper_name == paper.name
    assert report.completed_steps == 0
    assert report.status == "BLOCKED@adversary"
    assert report.authority_effect is AuthorityEffect.None_
    assert report.final_dda_files == []
    assert paper.read_bytes() == original
    assert len(report.step_results) == 1

    step = report.step_results[0]
    assert step.obstruction_deleted is False
    assert step.dda_file_created is None
    assert step.authority_effect is AuthorityEffect.None_
    assert len(step.replay_hash) == 64
    assert len(step.gate_receipt_hash) == 64
    assert step.evidence_packet_path is not None
    receipt_path = Path(step.evidence_packet_path)
    payload = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert payload["replay_hash"] == step.replay_hash
    assert payload["authority_effect"] == "none"
    assert {gate["verdict"] for gate in payload["gate_receipt"]["checks"]} == {
        "Inconclusive"
    }
    assert not list(evidence_dir.rglob("*.py"))


def test_rerun_is_byte_identical_and_hash_stable(tmp_path: Path) -> None:
    paper = _paper(tmp_path)
    evidence_dir = tmp_path / "evidence"
    sweeper = PaperSweeper(str(evidence_dir))

    first = sweeper.sweep_paper(str(paper), loop_pass=2)
    receipt = Path(first.step_results[0].evidence_packet_path or "")
    first_bytes = receipt.read_bytes()
    second = sweeper.sweep_paper(str(paper), loop_pass=2)

    assert second.step_results[0].replay_hash == first.step_results[0].replay_hash
    assert Path(second.step_results[0].evidence_packet_path or "") == receipt
    assert receipt.read_bytes() == first_bytes


def test_typed_residual_remains_blocked_across_passes_and_instances(
    tmp_path: Path,
) -> None:
    paper = _paper(
        tmp_path,
        "000_gtoc_ground_state.md",
        f"# Ground\n\n{GROUND_STATE_RESIDUAL_SIGNATURE}\n",
    )
    original = paper.read_bytes()
    evidence_dir = tmp_path / "evidence"

    first = PaperSweeper(str(evidence_dir)).sweep_paper(str(paper), loop_pass=5)
    later = PaperSweeper(str(evidence_dir)).sweep_paper(str(paper), loop_pass=30)

    for report in (first, later):
        assert report.completed_steps == 0
        assert report.status == "BLOCKED_ANOMALON_RESIDUAL"
        assert report.halting_residual == GROUND_STATE_RESIDUAL_SIGNATURE
        assert report.step_results[0].residual_family_id is (
            ResidualFamilyId.GTTA_GROUND_STATE_UNLIFTED
        )
        assert report.step_results[0].obstruction_deleted is False
    assert paper.read_bytes() == original
    assert len(list((evidence_dir / "residuals").glob("*.json"))) == 1


def test_generated_python_source_api_is_quarantined() -> None:
    with pytest.raises(RuntimeError, match="quarantined"):
        PaperSweeper().generate_dda_step_file("proposal")


def test_directory_sweep_filters_nonpaper_markdown(tmp_path: Path) -> None:
    _paper(tmp_path, "001_gtoc_time.md")
    _paper(tmp_path, "005_gtoc_duration.md")
    _paper(tmp_path, "README.md")

    reports = PaperSweeper().sweep_directory(str(tmp_path), max_steps_per_paper=2)

    assert [report.paper_name for report in reports] == [
        "001_gtoc_time.md",
        "005_gtoc_duration.md",
    ]
    assert all(report.completed_steps == 0 for report in reports)


@pytest.mark.parametrize("max_steps,loop_pass", [(0, 1), (1, 0), (-1, 1)])
def test_sweep_rejects_nonpositive_bounds(
    tmp_path: Path, max_steps: int, loop_pass: int
) -> None:
    paper = _paper(tmp_path)
    with pytest.raises(ValueError):
        PaperSweeper().sweep_paper(str(paper), max_steps=max_steps, loop_pass=loop_pass)
