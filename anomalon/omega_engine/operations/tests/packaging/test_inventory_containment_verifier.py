# -*- coding: utf-8 -*-
"""Tests for inventory containment verifier.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/packaging/)
AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

from anomalon.omega_engine.operations.use_cases.packaging.inventory.containment_verifier import (
    _casefold_spelling_findings,
    _containment_finding,
    verify_containment,
)


def test_containment_finding_helper() -> None:
    """_containment_finding constructs standard dictionary."""
    finding = _containment_finding("test-code", "pkg/mod.py", "Test message")
    assert finding == {
        "code": "test-code",
        "path": "pkg/mod.py",
        "message": "Test message",
    }


def test_casefold_spelling_findings_detects_collisions() -> None:
    """_casefold_spelling_findings flags multiple physical spellings of identical casefold paths."""
    observed = ["path/to/File.py", "path/to/file.py"]
    intended = ["path/to/File.py"]
    findings = _casefold_spelling_findings(
        observed,
        intended,
        collision_code="case-collision",
        mismatch_code="case-mismatch",
        surface_label="Test surface",
    )
    assert len(findings) == 1
    assert findings[0]["code"] == "case-collision"
    assert "multiple physical spellings" in findings[0]["message"]


def test_casefold_spelling_findings_detects_mismatch_with_intended() -> None:
    """_casefold_spelling_findings flags when spelling differs from intended."""
    observed = ["path/to/FILE.py"]
    intended = ["path/to/file.py"]
    findings = _casefold_spelling_findings(
        observed,
        intended,
        collision_code="case-collision",
        mismatch_code="case-mismatch",
        surface_label="Test surface",
    )
    assert len(findings) == 1
    assert findings[0]["code"] == "case-mismatch"
    assert "spelling differs" in findings[0]["message"]


def test_verify_containment_missing_lock_file(tmp_path: Path) -> None:
    """verify_containment returns FAIL receipt when source lock is absent."""
    receipt = verify_containment(tmp_path, tmp_path / "empty_out")
    assert receipt["status"] == "FAIL"
    assert receipt["phase"] == "A00"
    assert receipt["authority_claim"] == "None"
    assert any(f["code"] == "lock-unreadable" for f in receipt["findings"])


def test_verify_containment_invalid_lock_structure(tmp_path: Path) -> None:
    """verify_containment returns FAIL receipt when lock is not a JSON object."""
    out_dir = tmp_path / "out"
    out_dir.mkdir()
    (out_dir / "source-assets.lock.json").write_text("[1, 2, 3]", encoding="utf-8")

    receipt = verify_containment(tmp_path, out_dir)
    assert receipt["status"] == "FAIL"
    assert any(f["code"] == "invalid-lock-structure" for f in receipt["findings"])


def test_verify_containment_invalid_envelope(tmp_path: Path) -> None:
    """verify_containment flags missing/mismatched schema_version or phase."""
    out_dir = tmp_path / "out"
    out_dir.mkdir()
    invalid_envelope = {
        "schema_version": "wrong_version",
        "phase": "B99",
        "authority_claim": "Universal",
        "assets": [],
    }
    (out_dir / "source-assets.lock.json").write_text(
        json.dumps(invalid_envelope), encoding="utf-8"
    )

    receipt = verify_containment(tmp_path, out_dir)
    assert receipt["status"] == "FAIL"
    assert any(f["code"] == "invalid-lock-envelope" for f in receipt["findings"])
