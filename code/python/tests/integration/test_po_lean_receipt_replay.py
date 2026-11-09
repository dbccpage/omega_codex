"""Integration tests for Lean 4 receipt validation and replay in Python."""

from pathlib import Path
import pytest

from po.receipts import verify_lean_receipt_file


def test_existing_wdp_receipts_replay() -> None:
    repo_root = Path(__file__).resolve().parents[4]
    docs_dir = repo_root / "docs"

    # Test that existing receipts pass verify_lean_receipt_file
    receipt_files = list(docs_dir.glob("*_verification.json"))
    assert len(receipt_files) > 0

    for r_path in receipt_files:
        outcome = verify_lean_receipt_file(r_path, repo_root)
        assert outcome.is_ok is True, f"Receipt failed: {r_path.name} with {outcome.message}"


def test_existing_receipts_replay_with_olean_verification() -> None:
    repo_root = Path(__file__).resolve().parents[4]
    docs_dir = repo_root / "docs"

    receipt_files = list(docs_dir.glob("*_verification.json"))
    assert len(receipt_files) > 0

    for r_path in receipt_files:
        outcome = verify_lean_receipt_file(r_path, repo_root, require_olean=True)
        assert outcome.is_ok is True, f"Receipt failed with olean verification: {r_path.name} -> {outcome.message}"
