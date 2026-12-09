"""Tests for paper edition, scaffolding, and harmonization."""

from __future__ import annotations

from pathlib import Path

from anomalon.omega_engine.research_papers.use_cases.paper_edition.scaffold import (
    align_paper_package,
    scaffold_paper_package,
)


def test_scaffold_paper_package(tmp_path: Path) -> None:
    dest = tmp_path / "test_paper"
    created = scaffold_paper_package(
        dest_dir=dest,
        slug="test_paper",
        title="Test Finite Obstruction Monograph",
        layer="FDA",
    )

    assert len(created) > 0
    assert "test_paper_monograph.md" in created
    assert (dest / "test_paper_monograph.md").is_file()
    assert (dest / "test_paper_change_log.md").is_file()
    assert (dest / "test_paper_claim_ledger.md").is_file()
    assert (dest / "verify_deposit.py").is_file()
    assert (dest / "code" / "test_paper_core.py").is_file()
    assert (dest / "code" / "tests" / "test_test_paper.py").is_file()
    assert (dest / "tools" / "rebuild_release.py").is_file()
    assert (dest / "tools" / "replay_lean_axiom_census.py").is_file()
    assert (dest / "scripts" / "regen_sha256sums.py").is_file()
    assert (dest / "scripts" / "build_deposit_zip.py").is_file()

    # Check content replacement
    mono_text = (dest / "test_paper_monograph.md").read_text(encoding="utf-8")
    assert "Test Finite Obstruction Monograph" in mono_text
    assert "CODA-FDA" in mono_text
    assert "{{PAPER_SLUG}}" not in mono_text


def test_align_paper_package(tmp_path: Path) -> None:
    empty_paper = tmp_path / "empty_paper"
    empty_paper.mkdir()

    synced = align_paper_package(empty_paper)
    assert len(synced) > 0
    assert (empty_paper / "verify_deposit.py").is_file()
    assert (empty_paper / "code" / "deposit_paths.py").is_file()
    assert (empty_paper / "tools" / "rebuild_release.py").is_file()


def test_align_preserves_existing_package_generator(tmp_path: Path) -> None:
    paper = tmp_path / "paper"
    generator = paper / "code" / "generate_figures.py"
    generator.parent.mkdir(parents=True)
    generator.write_text("raise RuntimeError('deliberate package logic')\n", encoding="utf-8")

    synced = align_paper_package(paper)

    assert "Updated code/generate_figures.py" not in synced
    assert generator.read_text(encoding="utf-8") == "raise RuntimeError('deliberate package logic')\n"
