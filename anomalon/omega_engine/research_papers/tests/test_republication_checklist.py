"""Tests for the 52-point republication checklist and gate audit."""

from __future__ import annotations

import json
from pathlib import Path

from anomalon.omega_engine.research_papers.domain.models.republication_checklist import (
    EVIDENCE_CHANNELS,
    REPUBLICATION_CATALOG,
    RepublicationCheckItem,
    RepublicationGateReceipt,
)
from anomalon.omega_engine.research_papers.use_cases.verification_52_gate import Verification52Gate


def test_catalog_dimensions() -> None:
    """Verifies that the catalog contains exactly 52 items across 9 evidence channels."""
    assert len(REPUBLICATION_CATALOG) == 52
    assert len(EVIDENCE_CHANNELS) == 9

    channels = {item[0][0] for item in REPUBLICATION_CATALOG}
    assert channels == set("ABCDEFGHI")


def test_republication_receipt_serialization() -> None:
    """Verifies receipt serialization to dict and JSON."""
    item = RepublicationCheckItem(
        id="A01",
        channel="A",
        method="static",
        requirement="Regular files and safe relative paths",
        source="doc#A",
        status="PASS",
        detail="Checked regular files.",
    )
    receipt = RepublicationGateReceipt(
        snapshot_sha256="abcd1234abcd1234",
        paper_path="/path/to/paper",
        monograph_path="/path/to/paper/paper.md",
        checks=[item],
        counts={"PASS": 1},
        status="PASS",
        verdict="READY FOR ZENODO REPUBLICATION",
    )
    d = receipt.to_dict()
    assert d["status"] == "PASS"
    assert d["authority_effect"] == "None"
    assert d["counts"] == {"PASS": 1}
    assert len(d["checks"]) == 1

    serialized = json.dumps(d)
    assert "abcd1234abcd1234" in serialized


def test_audit_fails_on_empty_dir(isolated_temp_dir: Path) -> None:
    """Verifies that auditing an empty directory fails closed with BLOCKED status."""
    receipt = Verification52Gate.audit_paper_package(isolated_temp_dir)
    assert receipt.status == "BLOCKED"
    assert receipt.verdict == "NOT READY FOR ZENODO REPUBLICATION"
    assert len(receipt.errors) > 0
