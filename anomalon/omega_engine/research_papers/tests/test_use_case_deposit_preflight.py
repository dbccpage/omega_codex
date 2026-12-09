"""Tests for the deposit preflight use case and receipts."""

from __future__ import annotations

import json
from pathlib import Path

from anomalon.omega_engine.research_papers.use_cases.deposit_preflight import (
    DepositPreflightReceipt,
    check_paper_deposit_preflight,
    check_self_consistency,
)


def test_deposit_preflight_receipt_schema() -> None:
    receipt = DepositPreflightReceipt(
        status="PASS",
        paper_path="/path/to/paper",
        errors=(),
        warnings=(),
        metrics={"has_verifier": True, "pdf_count": 1},
    )
    d = receipt.to_dict()
    assert d["status"] == "PASS"
    assert d["authority_effect"] == "None"
    assert "Preflight receipt certifies" in d["nonclaims"][1]

    md = receipt.to_markdown()
    assert "# Research Paper Deposit Preflight Receipt: paper" in md
    assert "**Status:** **PASS**" in md


def test_deposit_preflight_on_temp_package(tmp_path: Path) -> None:
    paper_dir = tmp_path / "valid_paper"
    paper_dir.mkdir()

    # Empty package fails preflight (missing verifier, missing PDF)
    rec1 = check_paper_deposit_preflight(paper_dir)
    assert rec1.status == "BLOCKED"
    assert any("[UNVERIFIED_RELEASE_SCRIPT]" in e for e in rec1.errors)
    assert any("[TEX_PDF_HASH_DESYNCHRONIZATION]" in e for e in rec1.errors)

    # Provide verifier and PDF
    (paper_dir / "verify_deposit.py").write_text("#!/usr/bin/env python3\n", encoding="utf-8")
    (paper_dir / "valid_paper.pdf").write_bytes(b"%PDF-1.5 " + b"0" * 2048)

    rec2 = check_paper_deposit_preflight(paper_dir)
    assert rec2.status == "PASS"
    assert len(rec2.errors) == 0
    assert rec2.metrics["has_verifier"] is True
    assert rec2.metrics["pdf_count"] == 1


def test_deposit_preflight_nonexistent_directory(tmp_path: Path) -> None:
    nonexistent = tmp_path / "does_not_exist"
    rec = check_paper_deposit_preflight(nonexistent)
    assert rec.status == "BLOCKED"
    assert any("not a directory" in e for e in rec.errors)


def test_deposit_preflight_self_consistency() -> None:
    # Self-consistency check verifies candidate codes and anti-patterns catalog
    repo_root = Path(__file__).resolve().parents[2]
    ok, findings = check_self_consistency(repo_root)
    assert ok, f"Self-consistency failed with findings: {findings}"


def test_self_consistency_refuses_missing_registries(tmp_path: Path) -> None:
    ok, findings = check_self_consistency(tmp_path)
    assert not ok
    assert "Missing candidates registry" in findings
    assert "Missing research paper anti-pattern catalog" in findings


def test_self_consistency_discovers_linked_worktree() -> None:
    # The review checkout has a .git file, whereas a primary checkout has a directory.
    ok, findings = check_self_consistency()
    assert ok, findings
