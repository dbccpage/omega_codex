"""Tests for omega.coda_estate_census.v1."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_pipelines.coda_librarian import (
    AUTHORITY_EFFECT,
    GTOC_DIR,
    SCHEMA_VERSION,
    TOWER_DIRS,
    CodaLibrarianError,
    census_estate,
    iter_estate_papers,
    resolve_logical_layer_paper,
)


def test_live_estate_census() -> None:
    repo = Path(__file__).resolve().parents[3]
    census = census_estate(repo)
    assert census["schema_version"] == SCHEMA_VERSION
    assert census["authority_effect"] == AUTHORITY_EFFECT
    assert census["estate_root"] == "omega_engine/research/published/001_coda"
    assert census["readme_present"] is True
    assert len(census["layers"]) == 8
    assert census["gtoc"]["present"] is True
    assert census["book"]["present"] is True
    assert census["blocking_count"] == 0


def test_missing_estate_refused(tmp_path: Path) -> None:
    with pytest.raises(CodaLibrarianError):
        census_estate(tmp_path, estate=tmp_path / "nope")


def _make_mixed_estate(root: Path) -> Path:
    """Build flat layers plus the canonical mapped GTLA package."""
    estate = root / "omega_engine/research/published/001_coda"
    estate.mkdir(parents=True)
    (estate / "README.md").write_text("# CODA estate\n", encoding="utf-8")
    for name in TOWER_DIRS:
        if name == "gtla":
            package = estate / "007_gtla"
            (package / "docs/archive").mkdir(parents=True)
            (package / "docs/support").mkdir(parents=True)
            (package / "007_gtla.md").write_text("# gtla\n", encoding="utf-8")
            (package / "007_gtla_claim_ledger.md").write_text("# L\n", encoding="utf-8")
            (package / "README.md").write_text("# GTLA package\n", encoding="utf-8")
            (package / "docs/mathematical_spine.md").write_text(
                "# spine\n", encoding="utf-8"
            )
            (package / "docs/archive/gtla.md").write_text(
                "# archived decoy\n", encoding="utf-8"
            )
            (package / "docs/support/support_paper.md").write_text(
                "# support decoy\n", encoding="utf-8"
            )
            (estate / "gtla.md").write_text("# retired decoy\n", encoding="utf-8")
            continue
        (estate / f"{name}.md").write_text(f"# {name}\n", encoding="utf-8")
        (estate / f"{name}_claim_ledger.md").write_text("# L\n", encoding="utf-8")
        (estate / f"{name}_change_log.md").write_text("# C\n", encoding="utf-8")
        spine = estate / "_spines" / name
        spine.mkdir(parents=True)
        (spine / "math_spine.md").write_text("# spine\n", encoding="utf-8")
        (spine / "theorem_ledger.md").write_text("# tl\n", encoding="utf-8")
    (estate / f"{GTOC_DIR}.md").write_text("# gtoc\n", encoding="utf-8")
    (estate / f"{GTOC_DIR}_claim_ledger.md").write_text("# L\n", encoding="utf-8")
    reg = estate / "009_coda" / "principia_anomalonica" / "registry"
    reg.mkdir(parents=True)
    (reg / "claims.jsonl").write_text("", encoding="utf-8")
    return estate


def test_flat_estate_census_no_false_blocking(tmp_path: Path) -> None:
    """Flat layers and canonical mapped GTLA produce no false blocking."""
    estate = _make_mixed_estate(tmp_path)
    census = census_estate(tmp_path, estate=estate)
    codes = {f["code"] for f in census["findings"]}
    assert "MISSING_LAYER_DIR" not in codes, census["findings"]
    assert "MISSING_GTOC_DIR" not in codes, census["findings"]
    assert census["blocking_count"] == 0, census["findings"]
    assert len(census["layers"]) == len(TOWER_DIRS)
    assert all(layer["present"] for layer in census["layers"])
    gtla = next(layer for layer in census["layers"] if layer["id"] == "gtla")
    assert gtla["layout_shape"] == "nested"
    assert gtla["core_files"] == {
        "paper.md": True,
        "math_spine.md": True,
        "theorem_ledger.md": True,
    }
    assert gtla["markdown_files"] == [
        "007_gtla.md",
        "007_gtla_claim_ledger.md",
        "README.md",
    ]
    assert census["gtoc"]["present"] is True
    assert census["book"]["present"] is True


def test_iter_estate_papers_discovers_flat_layers(tmp_path: Path) -> None:
    """Every logical layer resolves once, with GTLA fixed to its canonical carrier."""
    estate = _make_mixed_estate(tmp_path)
    papers = iter_estate_papers(estate.resolve())
    relative = {p.relative_to(estate.resolve()).as_posix() for p in papers}
    for name in set(TOWER_DIRS) - {"gtla"}:
        assert f"{name}.md" in relative, relative
    assert "007_gtla/007_gtla.md" in relative
    assert "gtla.md" not in relative
    assert not any(path.startswith("007_gtla/docs/archive/") for path in relative)
    assert not any(path.startswith("007_gtla/docs/support/") for path in relative)
    assert not any("claim_ledger" in p.name or "change_log" in p.name for p in papers)


def test_gtla_logical_id_resolves_only_to_canonical_physical_paper(
    tmp_path: Path,
) -> None:
    estate = _make_mixed_estate(tmp_path).resolve()
    resolved = resolve_logical_layer_paper(estate, "gtla")
    assert resolved == estate / "007_gtla/007_gtla.md"
