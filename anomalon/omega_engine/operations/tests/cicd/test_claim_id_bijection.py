"""Unit tests for claim_id_bijection."""

from pathlib import Path

from anomalon.omega_engine.operations.domain.cicd.claim_id_bijection import BijectionStatus
from anomalon.omega_engine.operations.use_cases.cicd.claim_id_bijection_checker import (
    check_paper,
    extract_body_claimish_ids,
    extract_ledger_ids,
)


def test_extract_ledger_ids_basic():
    table = """
| ID | Hypotheses | Proof / Justification |
|:---|:---|:---|
| `P1-C1` | None | Mechanized in Lean |
| `P1-C2` | P1-C1 | Theorem 2 |
| `ABSORB-1` | | Absorbed |
"""
    ids = extract_ledger_ids(table)
    assert ids == ["P1-C1", "P1-C2", "ABSORB-1"]


def test_extract_body_claimish_ids():
    body = "In Theorem P1-C1 we show that P1-C2 holds. Also GTFOC-01 is relevant."
    hits = extract_body_claimish_ids(body, ["P1-C1", "P1-C2"])
    assert "P1-C1" in hits
    assert "P1-C2" in hits
    assert "GTFOC-01" in hits


def test_check_paper_clean(tmp_path: Path):
    paper = tmp_path / "001_paper.md"
    ledger = tmp_path / "001_paper_claim_ledger.md"

    paper.write_text("We state `P1-C1` and prove `P1-C2`.", encoding="utf-8")
    ledger.write_text(
        "| ID | Proof |\n|---|---|\n| `P1-C1` | Lean |\n| `P1-C2` | Lean |\n",
        encoding="utf-8",
    )

    report = check_paper(paper, ledger)
    assert report.status == BijectionStatus.PASS
    assert report.ledger_ids_count == 2
    assert report.only_in_ledger_count == 0
    assert report.only_in_body_count == 0


def test_check_paper_missing_in_body(tmp_path: Path):
    paper = tmp_path / "001_paper.md"
    ledger = tmp_path / "001_paper_claim_ledger.md"

    paper.write_text("We only mention `P1-C1`.", encoding="utf-8")
    ledger.write_text(
        "| ID | Proof |\n|---|---|\n| `P1-C1` | Lean |\n| `P1-C2` | Lean |\n",
        encoding="utf-8",
    )

    report = check_paper(paper, ledger)
    assert report.status == BijectionStatus.REPAIRABLE
    assert report.missing_in_body == ("P1-C2",)
