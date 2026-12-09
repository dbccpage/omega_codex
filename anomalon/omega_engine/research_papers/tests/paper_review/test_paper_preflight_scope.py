from pathlib import Path

from anomalon.omega_engine.research_papers.use_cases.paper_iteration.paper_preflight import (
    _is_followable,
    gate_citations,
    gate_layout,
    gate_mechanism_inventory,
    gate_reviewer_launcher,
    gate_setext,
)


def test_component_papers_are_not_forced_to_inventory_unrelated_mechanisms(tmp_path: Path) -> None:
    for root_name in ("F005_coda", "coda_component_packages"):
        component = tmp_path / root_name / "q" / "coda_q.md"
        aggregate = tmp_path / root_name / "coda" / "coda.md"
        assert gate_mechanism_inventory(component, "## Abstract\nFinite enclosure.", strict=True) == []
        assert gate_mechanism_inventory(aggregate, "## Abstract\nConsolidated.", strict=True)


def test_launcher_accepts_an_actual_numbered_notebook(tmp_path: Path) -> None:
    package = tmp_path / "foc"
    notebooks = package / "jupyter_notebooks"
    export = package / "public_export"
    notebooks.mkdir(parents=True)
    export.mkdir()
    (notebooks / "000_what_is_a_defect.ipynb").write_text("{}", encoding="utf-8")
    target = "jupyter_notebooks/000_what_is_a_defect.ipynb"
    for name in ("run_notebook.bat", "run_notebook.sh"):
        (export / name).write_text(f"jupyter notebook {target}\n", encoding="utf-8")
    assert gate_reviewer_launcher(package / "coda_foc.md", "", strict=True) == []

    (export / "run_notebook.sh").write_text(
        "jupyter notebook jupyter_notebooks/missing.ipynb\n", encoding="utf-8"
    )
    findings = gate_reviewer_launcher(package / "coda_foc.md", "", strict=True)
    assert len(findings) == 1
    assert "existing packaged notebook" in findings[0].message


def test_identifiable_books_and_conference_proceedings_are_followable() -> None:
    assert _is_followable("P. Martin-Löf, Intuitionistic Type Theory, Bibliopolis, 1984.")
    assert _is_followable("W. Rudin, Functional Analysis, McGraw-Hill, 1991.")
    assert _is_followable("G. C. Necula, Proof-carrying code, in POPL, 1997.")


def test_citation_locator_on_continuation_line_is_followable(tmp_path: Path) -> None:
    text = (
        "See [1].\n\n## References\n\n"
        "1. S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed.,\n"
        "   Springer, 1998. <https://doi.org/10.1007/978-1-4757-4721-8>\n"
    )
    assert gate_citations(tmp_path / "paper.md", text) == []


def test_frontmatter_is_not_setext_but_body_underlines_still_fail(tmp_path: Path) -> None:
    front = "---\nauthority_effect: None\n---\n\n# Paper\n"
    path = tmp_path / "paper.md"
    assert gate_setext(path, front) == []
    findings = gate_setext(path, front + "Bad heading\n---\n")
    assert len(findings) == 1
    assert findings[0].line == 7


def test_scoped_inventory_validates_evidence_cells_without_importing_topics(tmp_path: Path) -> None:
    header = ("## Mechanism inventory\n\n"
              "| Mechanism | Mathematical evidence | Executable scope |\n"
              "| --- | --- | --- |\n")
    row = "| Separation | Lean theorem | Finite replay |\n"
    path = tmp_path / "paper.md"
    assert gate_mechanism_inventory(path, header + row, strict=True) == []
    for bad in [header, header + row + row, header + "| Separation | | Replay |\n",
                header.replace("| --- | --- | --- |\n", "") + row,
                "```markdown\n" + header + row + "```\n"]:
        assert gate_mechanism_inventory(path, bad, strict=True)


def test_public_layout_requires_history_without_a_retired_ledger(tmp_path: Path) -> None:
    path = tmp_path / "paper.md"
    assert gate_layout(path, "", strict=True)
    (tmp_path / "paper_change_log.md").write_text("1.0.0", encoding="utf-8")
    assert gate_layout(path, "", strict=True) == []
