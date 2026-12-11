"""Verification test suite for Council Nomos Contract Compliance Scanner & Blackrod Logging.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.intelligence_custody.intelligence_root import (
    INTELLIGENCE_ROOT_ENV,
)
from omega_engine_woland.use_cases.nomos_compliance_use_case import (
    BlackrodDefectLogger,
    NomosContractScanner,
)

FORBIDDEN_HYPE_WORDS = (
    "proves",
    "guarantees",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "merely",
    "obviously",
    "weaponized",
)

MOJIBAKE_ARTIFACTS = (
    "Ã",
    "Â",
    "â€™",
    "â€œ",
    "â€",
    "\ufffd",
)


@pytest.fixture(autouse=True)
def _intelligence_root_is_tmp(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """Pin run output to tmp_path even when --basetemp sits inside a git worktree."""
    monkeypatch.setenv(INTELLIGENCE_ROOT_ENV, str(tmp_path))


def test_nomos_contract_scanner_real_omega_contracts() -> None:
    """Scan the real omega_contracts crate and verify valid contracts and URN bindings."""
    repo_root = Path(__file__).resolve().parents[2]
    contracts_dir = repo_root / "omega_engine" / "crates_rs" / "omega_contracts"

    scanner = NomosContractScanner(repo_root)
    res = scanner.scan_contracts(contracts_dir)
    assert res.is_ok
    receipt = res.unwrap()

    assert receipt.schema_version == "omega.nomos.compliance-receipt.v1"
    assert receipt.authority_effect == "None"
    assert receipt.contracts_inspected > 0
    assert receipt.direct_urn_bindings > 0
    assert receipt.valid_contracts > 0
    assert receipt.coverage_percentage > 0.0


def test_nomos_contract_scanner_synthetic_defect_blackrod_logging(tmp_path: Path) -> None:
    """Verify that encountering a contract defect automatically logs a Blackrod investigation report."""
    scanner = NomosContractScanner(tmp_path)
    contracts_dir = tmp_path / "contracts"
    contracts_dir.mkdir(parents=True, exist_ok=True)

    # Valid contract
    valid_file = contracts_dir / "alpha.contract.yaml"
    valid_file.write_text(
        "urn: urn:omega:core:alpha:v1.0\nschema: omega.file_contract.v1\ndescription: Alpha\n",
        encoding="utf-8",
    )

    # Synthetic defect
    synthetic = {
        "defect_id": "SYNTH-NOMOS-001",
        "file_path": "contracts/broken.contract.yaml",
        "error": "Missing canonical urn:omega:* identifier and invalid schema",
    }

    res = scanner.scan_contracts(contracts_dir, synthetic_defect=synthetic)
    assert res.is_ok
    receipt = res.unwrap()

    assert receipt.contracts_inspected == 2
    assert receipt.valid_contracts == 1
    assert len(receipt.investigation_reports_logged) == 1

    report_path = Path(receipt.investigation_reports_logged[0])
    assert report_path.is_file()

    content = report_path.read_text(encoding="utf-8")
    assert "RULE_DEFECT_INVESTIGATION_LOGGING_001" in content
    assert "AuthorityEffect: None" in content
    assert "SYNTH-NOMOS-001" in content
    assert "Executive Summary" in content
    assert "Root Cause Analysis" in content
    assert "Workflow Remediation Plan" in content
    assert "contracts/broken.contract.yaml" in content


def test_blackrod_defect_logger_claim_hygiene_and_encoding(tmp_path: Path) -> None:
    """Verify Blackrod investigation reports strictly adhere to Claim Hygiene and UTF-8 encoding."""
    report_path = BlackrodDefectLogger.log_investigation(
        defect_id="TEST-HYGIENE-001",
        skill_name="nomos-law-compliance-hunter",
        summary="Automated contract compliance failure investigation",
        trace_context="Simulated trace error output for verification",
        affected_files=["omega_contracts/test_contract.yaml"],
        root_cause="Defect introduced during contract migration.",
        remediation_plan="Update contract file with canonical fields and rerun test harness.",
        repo_root=tmp_path,
    )

    raw_bytes = report_path.read_bytes()
    text = raw_bytes.decode("utf-8")

    # Check Mojibake
    for bad in MOJIBAKE_ARTIFACTS:
        assert bad not in text, f"Mojibake artifact '{bad}' found in investigation report"

    # Check claim hygiene
    text_lower = text.lower()
    for forbidden in FORBIDDEN_HYPE_WORDS:
        assert forbidden not in text_lower, f"Forbidden hype word '{forbidden}' found in investigation report"


def test_nomos_compliance_receipt_immutability(tmp_path: Path) -> None:
    """Verify NomosComplianceReceiptV1 is an immutable dataclass."""
    scanner = NomosContractScanner(tmp_path)
    contracts_dir = tmp_path / "contracts"
    contracts_dir.mkdir(parents=True, exist_ok=True)

    res = scanner.scan_contracts(contracts_dir)
    assert res.is_ok
    receipt = res.unwrap()

    with pytest.raises(Exception):
        receipt.contracts_inspected = 999  # type: ignore[misc]
