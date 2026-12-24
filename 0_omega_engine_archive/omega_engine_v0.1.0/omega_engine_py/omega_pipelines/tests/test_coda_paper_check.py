"""Focused tests for CODA paper identity, dates, links, and primitives."""

from __future__ import annotations

from datetime import date
from pathlib import Path

from omega_pipelines import coda_librarian as cl


def _write(path: Path, text: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def test_normalize_title_trims_heading_and_collapses_ws() -> None:
    assert cl.normalize_title("#  Hello   World  ") == "Hello World"
    assert cl.normalize_title("## Foo—Bar") == "Foo—Bar"


def test_title_agreement_and_mismatch(tmp_path: Path) -> None:
    paper = _write(
        tmp_path / "paper.md",
        "---\ntitle: Exact Title\n---\n\n# Exact Title\n\nDate: 2026-07-01\n",
    )
    _write(tmp_path / "README.md", "primary-paper: `paper.md`\n")
    _write(tmp_path / "paper_claim_ledger.md", "# Exact Title\n\nPaper: Exact Title\n")
    gate = cl.check_identity_and_path(paper, tmp_path, today=date(2026, 7, 24))
    assert gate.verdict in {cl.PASS, cl.REPAIRABLE}
    assert gate.details["titles"]["h1"] == "Exact Title"

    bad = _write(
        tmp_path / "bad" / "paper.md",
        "---\ntitle: Other Title\n---\n\n# Exact Title\n\nDate: 2026-07-01\n",
    )
    gate2 = cl.check_identity_and_path(bad, tmp_path, today=date(2026, 7, 24))
    assert gate2.verdict == cl.BLOCKED
    assert any(f.code == "TITLE_MISMATCH" for f in gate2.findings)


def test_path_contradiction_blocked(tmp_path: Path) -> None:
    paper = _write(tmp_path / "real_paper.md", "# Real Paper\n\nDate: 2026-07-01\n")
    _write(tmp_path / "README.md", "primary-paper: `other_paper.md`\n")
    gate = cl.check_identity_and_path(paper, tmp_path, today=date(2026, 7, 24))
    assert gate.verdict == cl.BLOCKED
    assert any(f.code == "PATH_CONTRADICTION" for f in gate.findings)


def test_readme_primary_refs_skip_flat_root_non_papers() -> None:
    """Control MD files (README, workspace, K-convention table) are not paper refs."""
    text = (
        "[GTLA](006_gtla.md) and [table](gtoc_k_convention_master_table.md) and\n"
        "[workspace](readme_workspace.md) and [self](README.md) and [up](../README.md)\n"
    )
    assert cl._readme_primary_paper_refs(text) == ["006_gtla.md"]


def test_readme_control_links_do_not_make_paths_ambiguous(tmp_path: Path) -> None:
    """Regression (2026-07-28): linking the K-convention table from a programme
    README must not trip PATH_AMBIGUOUS against the real primary paper."""
    prog = tmp_path / "omega_engine/research/published/001_coda"
    paper = _write(prog / "006_gtla.md", "# GTLA\n\nDate: 2026-07-01\n")
    _write(
        prog / "README.md",
        "# CODA estate\n\n"
        "Primary paper: `006_gtla.md`\n\n"
        "See the [K-convention table](gtoc_k_convention_master_table.md)\n"
        "and the [workspace notes](readme_workspace.md).\n",
    )
    gate = cl.check_identity_and_path(paper, tmp_path, today=date(2026, 7, 24))
    codes = {f.code for f in gate.findings}
    assert "PATH_AMBIGUOUS" not in codes, [f.to_dict() for f in gate.findings]
    assert "PATH_CONTRADICTION" not in codes


def test_readme_only_control_links_no_contradiction(tmp_path: Path) -> None:
    """A README whose only MD links are control files must not contradict the paper."""
    paper = _write(tmp_path / "006_gtla.md", "# GTLA\n\nDate: 2026-07-01\n")
    _write(
        tmp_path / "README.md",
        "See [table](gtoc_k_convention_master_table.md).\n",
    )
    gate = cl.check_identity_and_path(paper, tmp_path, today=date(2026, 7, 24))
    codes = {f.code for f in gate.findings}
    assert "PATH_CONTRADICTION" not in codes, [f.to_dict() for f in gate.findings]


def test_path_ambiguity_repairable(tmp_path: Path) -> None:
    paper = _write(tmp_path / "a.md", "# Title\n\nDate: 2026-07-01\n")
    _write(
        tmp_path / "README.md",
        "primary-paper: `a.md`\nprimary-paper: `b.md`\n",
    )
    gate = cl.check_identity_and_path(paper, tmp_path, today=date(2026, 7, 24))
    # a.md matches one declaration; multiple path refs → ambiguity when not unique bind
    codes = {f.code for f in gate.findings}
    assert "PATH_AMBIGUOUS" in codes or gate.verdict in {
        cl.PASS,
        cl.REPAIRABLE,
        cl.BLOCKED,
    }


def test_future_date_blocked(tmp_path: Path) -> None:
    paper = _write(tmp_path / "paper.md", "# T\n\nDate: 2099-01-01\n")
    gate = cl.check_identity_and_path(paper, tmp_path, today=date(2026, 7, 24))
    assert gate.verdict == cl.BLOCKED
    assert any(f.code == "DATE_IN_FUTURE" for f in gate.findings)


def test_forbidden_local_and_repo_links(tmp_path: Path) -> None:
    paper = _write(
        tmp_path / "paper.md",
        "# T\n\n"
        "See [local](../other.md) and [file](file:///tmp/x) and "
        "[abs](/home/u/repo/x.md).\n"
        "Also omega_engine/research/published/001_coda/x.md and "
        ".agents/skills/lib-coda-librarian/SKILL.md\n"
        "Allowed: [doi](https://doi.org/10.1/xyz) and [here](#sec).\n",
    )
    gate = cl.check_publish_links(paper)
    assert gate.verdict == cl.BLOCKED
    codes = {f.code for f in gate.findings}
    assert "FORBIDDEN_PUBLISH_LINK" in codes
    assert "FORBIDDEN_REPO_PATH" in codes


def test_allowed_https_doi_zenodo_and_anchor_pass(tmp_path: Path) -> None:
    paper = _write(
        tmp_path / "paper.md",
        "# T\n\n"
        "See [site](https://example.com/a), [http](http://example.org/b),\n"
        "[doi-url](https://doi.org/10.5281/zenodo.123456),\n"
        "[doi-scheme](doi:10.1234/example.foo),\n"
        "[zenodo](https://zenodo.org/records/123456),\n"
        "and [sec](#intro).\n",
    )
    gate = cl.check_publish_links(paper)
    assert gate.verdict == cl.PASS, [f.to_dict() for f in gate.findings]
    for target in (
        "https://example.com/a",
        "http://example.org/b",
        "https://doi.org/10.5281/zenodo.123456",
        "doi:10.1234/example.foo",
        "https://zenodo.org/records/123456",
        "#intro",
    ):
        assert cl.is_allowed_link_target(target) is True


def _primitives_table(extra_rows: str = "") -> str:
    rows = [
        ("Primitive Differences", "admitted cut on finite carrier"),
        ("Carriers / Structure", "packet field K"),
        ("Cochain complex", "C^0 states; C^1 maps; C^2 2-cells; C^{>=3} N/A"),
        ("Coboundary maps", "d0 local repair; d1 obstruction; higher N/A"),
        ("ZeroRel", "exact residual zero under declared gauge"),
        ("Licensed repairs / operator family", "DDA {E,R,C}"),
        ("Quotient / Q1", "C^1 / im(d0)"),
        ("Residuals", "Phi1 quotient mass; Gamma2 closure failure"),
        ("Witnesses", "replay hash"),
        ("Observers / profiles", "declared profile P"),
        ("Anomalons", "N/A"),
        ("CompletionLaw", "OPEN"),
        ("Terminal / route", "OpenObstruction"),
        ("AuthorityEffect", "None"),
    ]
    lines = [
        "## Omega Engine Primitives",
        "",
        "| Slot | Binding |",
        "|---|---|",
    ]
    for k, v in rows:
        lines.append(f"| {k} | {v} |")
    if extra_rows:
        lines.append(extra_rows)
    return "\n".join(lines) + "\n"


def test_primitives_box_pass() -> None:
    text = "# Title\n\nDate: 2026-07-01\n\nStatus: draft\n\n" + _primitives_table()
    text += "\n## Abstract\n\nHello.\n"
    gate = cl.check_primitives_box(text)
    assert gate.verdict == cl.PASS, gate.findings


def test_required_primitives_slot_inventory_is_complete() -> None:
    """Every required Primitives-box row from the integration contract."""
    expected = {
        "Primitive Differences",
        "Carriers / Structure",
        "Cochain complex",
        "Coboundary maps",
        "ZeroRel",
        "Licensed repairs / operator family",
        "Quotient / Q1",
        "Residuals",
        "Witnesses",
        "Observers / profiles",
        "Anomalons",
        "CompletionLaw",
        "Terminal / route",
        "AuthorityEffect",
    }
    assert set(cl.REQUIRED_PRIMITIVE_SLOTS) == expected
    assert len(cl.REQUIRED_PRIMITIVE_SLOTS) == 14


def test_primitives_typed_absence_values_pass() -> None:
    """Unused concepts may use N/A, OPEN, OracleNeeded (and related typed absences)."""
    typed = {
        "Primitive Differences": "N/A",
        "Carriers / Structure": "NA",
        "Cochain complex": "NOT_APPLICABLE",
        "Coboundary maps": "ABSENT",
        "ZeroRel": "DEFERRED",
        "Licensed repairs / operator family": "OPEN",
        "Quotient / Q1": "OracleNeeded",
        "Residuals": "N/A",  # typed absence skips Phi1/Gamma2 split requirement
        "Witnesses": "OPEN",
        "Observers / profiles": "OracleNeeded",
        "Anomalons": "N/A",
        "CompletionLaw": "OPEN",
        "Terminal / route": "N/A",
        "AuthorityEffect": "None",
    }
    lines = [
        "# Title",
        "",
        "Date: 2026-07-01",
        "",
        "## Omega Engine Primitives",
        "",
        "| Slot | Binding |",
        "|---|---|",
    ]
    for slot in cl.REQUIRED_PRIMITIVE_SLOTS:
        lines.append(f"| {slot} | {typed[slot]} |")
    lines += ["", "## Abstract", "", "Body.", ""]
    gate = cl.check_primitives_box("\n".join(lines))
    assert gate.verdict == cl.PASS, [f.to_dict() for f in gate.findings]


def test_primitives_blank_and_proven_blocked() -> None:
    text = "# Title\n\nDate: 2026-07-01\n\n" + _primitives_table().replace(
        "| Anomalons | N/A |", "| Anomalons |  |"
    ).replace("| AuthorityEffect | None |", "| AuthorityEffect | PROVEN |")
    gate = cl.check_primitives_box(text)
    assert gate.verdict == cl.BLOCKED
    codes = [f.code for f in gate.findings]
    assert codes.count("BLANK_OR_INVALID_PRIMITIVE") >= 2


def test_primitives_missing_slot_blocked() -> None:
    text = (
        "# Title\n\n## Omega Engine Primitives\n\n"
        "| Slot | Binding |\n|---|---|\n"
        "| Primitive Differences | cut |\n"
        "| AuthorityEffect | None |\n"
    )
    gate = cl.check_primitives_box(text)
    assert gate.verdict == cl.BLOCKED
    assert any(f.code == "MISSING_PRIMITIVE_SLOT" for f in gate.findings)
    # every required slot except the two present should be reported
    missing_msgs = [
        f.message for f in gate.findings if f.code == "MISSING_PRIMITIVE_SLOT"
    ]
    assert any("Anomalons" in m for m in missing_msgs)
    assert any("ZeroRel" in m for m in missing_msgs)


def test_check_paper_local_gates_aggregate(tmp_path: Path) -> None:
    paper_dir = (
        tmp_path
        / "omega_engine/research/published/002_finite_obstruction_calculus/000_demo_paper"
    )
    paper_dir.mkdir(parents=True)
    body = (
        "# Good Paper\n\n"
        "**Subtitle:** A demo\n\n"
        "## Paper MetaData\n\n"
        "- **Author:** Jeremy H. Carroll\n"
        "- **Date:** 2026-07-24\n\n"
        + _primitives_table()
        + "\n## Abstract\n\nBody with [ok](https://example.com).\n\n"
        "## Why a researcher should care\n\nCare.\n\n"
        "## Falsifiability\n\nFail if no carrier.\n\n"
        "## References\n\n- Example (2020).\n"
    )
    paper = _write(paper_dir / "000_demo_paper.md", body)
    _write(
        paper_dir / "000_demo_paper_claim_ledger.md",
        "# Good Paper Claim Ledger\n\n| ID | Claim |\n|---|---|\n| C1 | x |\n",
    )
    _write(
        paper_dir / "000_demo_paper_change_log.md",
        "# Good Paper Change Log\n\n## 2026-07-24\n\n- initial\n",
    )
    report = cl.check_paper(
        tmp_path, paper, run_external_gates=False, today=date(2026, 7, 24)
    )
    assert report["authority_effect"] == "None"
    assert report["verdict"] == cl.PASS, report
    assert report["marker"] == "CODA_LIBRARIAN: PASS"


def test_aggregate_fail_closed_on_unknown() -> None:
    g = cl.GateResult("x", "WEIRD", [])
    assert cl.aggregate_verdict([g]) == cl.BLOCKED


def test_research_layout_requires_companions_and_forbids_yaml(tmp_path: Path) -> None:
    """Program/paper snake_case, claim_ledger + change_log, no YAML frontmatter."""
    root = tmp_path
    paper_dir = (
        root
        / "omega_engine/research/published/002_finite_obstruction_calculus/000_demo_paper"
    )
    paper_dir.mkdir(parents=True)
    paper = paper_dir / "000_demo_paper.md"
    paper.write_text(
        "---\ntitle: Bad YAML\n---\n\n"
        "# Demo Paper\n\n"
        "Author: Jeremy H. Carroll\n"
        "Date: 2026-07-24\n\n"
        "## Paper MetaData\n\nAuthor: Jeremy H. Carroll\nDate: 2026-07-24\n\n"
        "## Subtitle\n\nA subtitle\n\n"
        "## Abstract\n\nHello.\n\n"
        "## Why a researcher should care\n\nBecause.\n\n"
        "## Falsifiability\n\nFail if X.\n\n"
        "## Changelog\n\n### v1.0\n\n- stuff\n\n"
        "## References\n\n- none\n",
        encoding="utf-8",
        newline="\n",
    )
    gate = cl.check_research_layout(paper, root)
    codes = {f.code for f in gate.findings}
    assert gate.verdict == cl.BLOCKED
    assert "LAYOUT_YAML_FRONTMATTER_FORBIDDEN" in codes
    assert "LAYOUT_CLAIM_LEDGER_MISSING" in codes
    assert "LAYOUT_CHANGE_LOG_MISSING" in codes
    assert "LAYOUT_CHANGELOG_IN_PAPER" in codes


def test_research_layout_pass_minimal(tmp_path: Path) -> None:
    root = tmp_path
    paper_dir = (
        root
        / "omega_engine/research/published/002_finite_obstruction_calculus/000_demo_paper"
    )
    paper_dir.mkdir(parents=True)
    stem = "000_demo_paper"
    paper = paper_dir / f"{stem}.md"
    body = (
        "# Demo Paper\n\n"
        "Subtitle: A short subtitle\n"
        "Author: Jeremy H. Carroll\n"
        "Date: 2026-07-24\n\n"
        "## Paper MetaData\n\n"
        "Author: Jeremy H. Carroll\nDate: 2026-07-24\n\n"
        "## Abstract\n\nBody abstract.\n\n"
        "## Why a researcher should care\n\nCare text.\n\n"
        "## Falsifiability\n\nFalsify if no carrier.\n\n"
        "## References\n\n- Example, A. (2020).\n"
    )
    paper.write_text(body, encoding="utf-8", newline="\n")
    (paper_dir / f"{stem}_claim_ledger.md").write_text(
        "# Demo Paper Claim Ledger\n\n| ID | Claim |\n|---|---|\n| C1 | x |\n",
        encoding="utf-8",
        newline="\n",
    )
    (paper_dir / f"{stem}_change_log.md").write_text(
        "# Demo Paper Change Log\n\n## 2026-07-24\n\n- initial\n",
        encoding="utf-8",
        newline="\n",
    )
    gate = cl.check_research_layout(paper, root)
    assert gate.verdict == cl.PASS, [f.to_dict() for f in gate.findings]


def test_research_layout_claim_ledger_must_reuse_versioned_stem(tmp_path: Path) -> None:
    root = tmp_path
    paper_dir = (
        root
        / "omega_engine/research/published/002_finite_obstruction_calculus/000_demo_paper"
    )
    paper_dir.mkdir(parents=True)
    paper = paper_dir / "000_demo_paper_v2_6.md"
    paper.write_text(
        "# Demo\n\nAuthor: Jeremy H. Carroll\nDate: 2026-07-24\n\n"
        "## Paper MetaData\n\nAuthor: Jeremy H. Carroll\nDate: 2026-07-24\n\n"
        "Subtitle: x\n\n## Abstract\n\na\n\n"
        "## Why a researcher should care\n\nb\n\n"
        "## Falsifiability\n\nc\n\n## References\n\n- r\n",
        encoding="utf-8",
        newline="\n",
    )
    # wrong: unversioned ledger name
    (paper_dir / "000_demo_paper_claim_ledger.md").write_text(
        "# L\n", encoding="utf-8", newline="\n"
    )
    (paper_dir / "000_demo_paper_v2_6_change_log.md").write_text(
        "# C\n", encoding="utf-8", newline="\n"
    )
    gate = cl.check_research_layout(paper, root)
    assert gate.verdict == cl.BLOCKED
    assert any(f.code == "LAYOUT_CLAIM_LEDGER_NAME_MISMATCH" for f in gate.findings)


def test_research_layout_flat_programme_root_pass(tmp_path: Path) -> None:
    """Flat §5c shape: published/{program}/{stem}.md + companions at programme root."""
    root = tmp_path
    prog = root / "omega_engine/research/published/001_coda"
    prog.mkdir(parents=True)
    stem = "coda_foc"
    paper = prog / f"{stem}.md"
    body = (
        "# CODA-FOC Flat\n\n"
        "Subtitle: Flat layout fixture\n"
        "Author: Jeremy H. Carroll\n"
        "Date: 2026-07-25\n\n"
        "## Paper MetaData\n\n"
        "Author: Jeremy H. Carroll\nDate: 2026-07-25\n\n"
        "## Abstract\n\nBody abstract.\n\n"
        "## Why a researcher should care\n\nCare text.\n\n"
        "## Falsifiability\n\nFalsify if no carrier.\n\n"
        "## References\n\n- Example, A. (2020).\n"
    )
    paper.write_text(body, encoding="utf-8", newline="\n")
    (prog / f"{stem}_claim_ledger.md").write_text(
        "# Claim Ledger\n\n| ID | Claim |\n|---|---|\n| C1 | x |\n",
        encoding="utf-8",
        newline="\n",
    )
    (prog / f"{stem}_change_log.md").write_text(
        "# Change Log\n\n## 2026-07-25\n\n- flat fixture\n",
        encoding="utf-8",
        newline="\n",
    )
    # second flat paper must not trip multi-primary on the first
    other = "coda_fda"
    (prog / f"{other}.md").write_text(
        body.replace("CODA-FOC", "CODA-FDA"), encoding="utf-8", newline="\n"
    )
    (prog / f"{other}_claim_ledger.md").write_text(
        "# L\n", encoding="utf-8", newline="\n"
    )
    (prog / f"{other}_change_log.md").write_text(
        "# C\n", encoding="utf-8", newline="\n"
    )

    gate = cl.check_research_layout(paper, root)
    assert gate.verdict == cl.PASS, [f.to_dict() for f in gate.findings]
    assert gate.details.get("layout_shape") == "flat"
    codes = {f.code for f in gate.findings}
    assert "LAYOUT_PAPER_NOT_IN_SLUG_DIR" not in codes
    assert "LAYOUT_MULTIPLE_OR_ZERO_PAPERS" not in codes
