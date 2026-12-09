"""Unit tests for the deterministic research paper package rebuild engine."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from anomalon.omega_engine.research_papers.use_cases.paper_edition.rebuild import (
    ManuscriptPatterns,
    PaperPackagePaths,
    PipelineStepName,
    RebuildPackageResult,
    RebuildStepRecord,
    StepStatus,
    _fix_rounded_equal_table_widths,
    find_root_manuscript,
    rebuild_package,
)


def test_enums_and_constants() -> None:
    """Verify enum members and essential path constants."""
    assert StepStatus.PASS.value == "PASS"
    assert StepStatus.FAIL.value == "FAIL"
    assert StepStatus.SKIPPED.value == "SKIPPED"
    assert StepStatus.UPDATED.value == "UPDATED"

    assert PipelineStepName.GENERATE_FIGURES.value == "generate_figures"
    assert PipelineStepName.LEAN_BUILD.value == "lean_build"
    assert PipelineStepName.PDF_REBUILD.value == "pdf_rebuild"
    assert PipelineStepName.VERIFY_DEPOSIT.value == "verify_deposit"

    assert PaperPackagePaths.FIGURES_SCRIPT == Path("code/generate_figures.py")
    assert PaperPackagePaths.LEAN4_DIR == Path("lean4")
    assert PaperPackagePaths.VERIFY_DEPOSIT_SCRIPT == Path("verify_deposit.py")

    assert "readme.md" in ManuscriptPatterns.EXCLUDED_FILENAMES
    assert "_change_log.md" in ManuscriptPatterns.EXCLUDED_SUFFIXES


def test_rebuild_step_record_and_result(tmp_path: Path) -> None:
    """Verify RebuildPackageResult dict compatibility and serialization."""
    paper_dir = tmp_path / "mock_paper"
    paper_dir.mkdir()

    rec = RebuildStepRecord(
        step=PipelineStepName.GENERATE_FIGURES,
        status=StepStatus.PASS,
        details="Generated 3 plots",
    )
    d = rec.to_dict()
    assert d["step"] == "generate_figures"
    assert d["status"] == "PASS"
    assert d["details"] == "Generated 3 plots"

    res = RebuildPackageResult(paper_dir=paper_dir)
    assert res.is_success is True
    assert res["success"] is True
    assert res.get("success") is True
    assert len(res.steps) == 0

    res.record_step(PipelineStepName.GENERATE_FIGURES, StepStatus.PASS, "ok")
    assert len(res.steps) == 1
    assert res.steps[0]["step"] == "generate_figures"
    assert res.steps[0]["status"] == "PASS"

    res.record_failure(PipelineStepName.LEAN_BUILD, "Build failed", details="error log")
    assert res.is_success is False
    assert res["success"] is False
    assert len(res.errors) == 1
    assert "Build failed" in res.errors[0]

    # JSON serialization must work seamlessly without custom encoder
    serialized = json.dumps(res, indent=2)
    deserialized = json.loads(serialized)
    assert deserialized["success"] is False
    assert len(deserialized["steps"]) == 2


def test_find_root_manuscript(tmp_path: Path) -> None:
    """Verify robust manuscript detection ignoring ancillary files."""
    paper_dir = tmp_path / "manuscript_test"
    paper_dir.mkdir()

    # Ancillary files that must be excluded
    (paper_dir / "README.md").write_text("# Readme", encoding="utf-8")
    (paper_dir / "review_scope.md").write_text("# Review", encoding="utf-8")
    (paper_dir / "my_paper_change_log.md").write_text("# Changes", encoding="utf-8")
    (paper_dir / "my_paper_claim_ledger.md").write_text("# Claims", encoding="utf-8")
    (paper_dir / "supplement.md").write_text("# Supplement", encoding="utf-8")

    # No manuscript yet
    mono, candidates = find_root_manuscript(paper_dir)
    assert mono is None
    assert len(candidates) == 0

    # Add single root manuscript
    root_md = paper_dir / "my_paper_monograph.md"
    root_md.write_text("# Monograph", encoding="utf-8")

    mono, candidates = find_root_manuscript(paper_dir)
    assert mono == root_md
    assert candidates == ["my_paper_monograph.md"]

    # Ambiguous manuscripts (two root candidates)
    second_md = paper_dir / "second_monograph.md"
    second_md.write_text("# Second", encoding="utf-8")

    mono, candidates = find_root_manuscript(paper_dir)
    assert mono is None
    assert len(candidates) == 2


def test_fix_rounded_equal_table_widths(tmp_path: Path) -> None:
    """Verify table width normalization for Pandoc rounding errors."""
    tex_file = tmp_path / "test.tex"

    # Widths summing to 0.2501 * 4 = 1.0004 > 1.0
    bad_tex = (
        r"\begin{longtable}[]{@{}"
        r">{\raggedright\arraybackslash}\real{0.2501}"
        r">{\raggedright\arraybackslash}\real{0.2501}"
        r">{\raggedright\arraybackslash}\real{0.2501}"
        r">{\raggedright\arraybackslash}\real{0.2501}@{}}"
        r"\toprule"
    )
    tex_file.write_text(bad_tex, encoding="utf-8")

    modified = _fix_rounded_equal_table_widths(tex_file)
    assert modified is True

    content = tex_file.read_text(encoding="utf-8")
    # 0.9999 / 4 = 0.249975 -> quantized to 0.2499
    assert r"\real{0.2499}" in content
    assert r"\real{0.2501}" not in content

    # Running again should not modify already corrected widths
    assert _fix_rounded_equal_table_widths(tex_file) is False


def test_rebuild_package_missing_dir() -> None:
    """Verify fail-closed on non-existent package directory."""
    with pytest.raises(FileNotFoundError):
        rebuild_package(Path("C:/non_existent_paper_directory_12345"))


def test_rebuild_package_flow(tmp_path: Path) -> None:
    """Verify end-to-end execution of harmonization steps on a minimal scaffold."""
    paper_dir = tmp_path / "sample_paper"
    paper_dir.mkdir()

    # Create monograph and tex
    (paper_dir / "paper.md").write_text("# Paper", encoding="utf-8")
    (paper_dir / "paper.tex").write_text("% TeX", encoding="utf-8")

    # Add mock release rebuild tool
    tools_dir = paper_dir / "tools"
    tools_dir.mkdir()
    mock_rebuild = tools_dir / "rebuild_release.py"
    mock_rebuild.write_text("print('Manifests rebuilt')\n", encoding="utf-8")

    res = rebuild_package(paper_dir)
    # Since xelatex is likely not compiling a dummy '% TeX' or not on path,
    # the step will record a structured failure without crashing with an uncaught exception
    assert isinstance(res, RebuildPackageResult)
    assert "steps" in res
    assert len(res.steps) >= 1
    # Check that steps use PipelineStepName enum values
    step_names = [s["step"] for s in res.steps]
    assert PipelineStepName.GENERATE_FIGURES.value in step_names
