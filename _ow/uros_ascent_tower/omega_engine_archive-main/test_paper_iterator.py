"""Tests for omega_engine_research_paper_iterator()."""

from __future__ import annotations

from pathlib import Path
import pytest

from omega_pipelines import (
    ResearchProgramSweepReport,
    omega_engine_research_paper_iterator,
)

RESEARCH_PROGRAMS_DIR = (
    Path(__file__).resolve().parent / "fixtures" / "009_gtoc_ground_up_iteration"
)


def test_paper_iterator_full_program(tmp_path: Path) -> None:
    """Test paper iterator on the 009_gtoc_ground_up_iteration test program directory."""
    assert RESEARCH_PROGRAMS_DIR.exists() and RESEARCH_PROGRAMS_DIR.is_dir()

    evidence_dir = tmp_path / "evidence_output"
    report = omega_engine_research_paper_iterator(
        target_path=RESEARCH_PROGRAMS_DIR,
        max_steps_per_paper=3,
        evidence_output_dir=evidence_dir,
    )

    assert isinstance(report, ResearchProgramSweepReport)
    assert report.total_papers == 13
    assert len(report.paper_results) == 13
    assert len(report.corpus_sha256) == 64
    assert report.program_path == str(RESEARCH_PROGRAMS_DIR)

    # 000_gtoc_ground_state.md contains GROUND_STATE_RESIDUAL_SIGNATURE -> BLOCKED_ANOMALON_RESIDUAL
    ground_state_res = [
        r for r in report.paper_results if r.paper_name == "000_gtoc_ground_state.md"
    ]
    assert len(ground_state_res) == 1
    assert ground_state_res[0].status == "BLOCKED_ANOMALON_RESIDUAL"
    assert ground_state_res[0].halting_residual is not None

    # Check EPK metrics calculated across composed trace records
    assert report.epk_metrics is not None
    assert report.epk_metrics.n == 12  # 13 papers = 12 compositions
    assert isinstance(report.epk_metrics.gpr, float)
    assert isinstance(report.epk_metrics.lpr, float)

    summary = report.summary_dict()
    assert summary["total_papers"] == 13
    assert summary["corpus_sha256"] == report.corpus_sha256


def test_paper_iterator_single_file(tmp_path: Path) -> None:
    """Test paper iterator targeting a single paper file."""
    paper_file = RESEARCH_PROGRAMS_DIR / "001_gtoc_time.md"
    assert paper_file.exists()

    report = omega_engine_research_paper_iterator(
        target_path=paper_file,
        max_steps_per_paper=2,
        evidence_output_dir=tmp_path / "evidence",
    )

    assert report.total_papers == 1
    assert len(report.paper_results) == 1
    res = report.paper_results[0]
    assert res.paper_name == "001_gtoc_time.md"
    assert res.trace_record.trace_id.startswith("trace_")
    assert len(res.frozen_carrier_sha256) == 64


def test_paper_iterator_invalid_path() -> None:
    """Test error handling for invalid or missing paths."""
    with pytest.raises(FileNotFoundError):
        omega_engine_research_paper_iterator("non_existent_directory_12345")


def test_paper_iterator_empty_dir(tmp_path: Path) -> None:
    """Test error handling for empty directory without markdown files."""
    empty_dir = tmp_path / "empty_program"
    empty_dir.mkdir()
    with pytest.raises(ValueError, match="No markdown research papers found"):
        omega_engine_research_paper_iterator(empty_dir)
