"""Tests for Claim-Hygiene README and Document Linter (U22).

Enforces:
- Exact number binding verification against receipt fields (zero tolerance).
- Conditional phrase checks (sandbox, JCS, advantage).
- Negated mentions pass ("not RFC 8785", "no advantage").
- Absolute and machine-local link detection.
- Stale receipt detection via script digest check.
AuthorityEffect: None.
"""
from __future__ import annotations

import json
from pathlib import Path
import pytest
import yaml

from anomalon.omega_engine.operations.domain.claim_hygiene.enums import FindingCode
from anomalon.omega_engine.operations.use_cases.claim_hygiene.lint_documents import DocumentLinter


@pytest.fixture
def flawed_doc_setup(tmp_path: Path) -> Path:
    """Creates a flawed README fixture resembling the initial Q40 state."""
    doc_dir = tmp_path / "flawed_readme"
    doc_dir.mkdir()

    # Script file
    script_path = doc_dir / "solve.py"
    script_path.write_text("print('edited script after receipt')", encoding="utf-8")

    # Stale receipt citing old script digest
    receipt_path = doc_dir / "receipt.json"
    receipt_data = {
        "schema": "receipt.v1",
        "scripts": {
            "solve.py": "sha256:0000000000000000000000000000000000000000000000000000000000000000",
        },
        "metrics": {
            "cost_usd": "0.052494",
            "solved": 10,
        },
    }
    receipt_path.write_text(json.dumps(receipt_data, indent=2), encoding="utf-8")

    # Sidecar with number binding
    bind_path = doc_dir / "claims.bind.yaml"
    bind_data = [
        {
            "anchor": "$0.0525",
            "value": "$0.0525",  # Mismatch with 0.052494 under exact comparison
            "receipt": "receipt.json",
            "pointer": "/metrics/cost_usd",
        }
    ]
    bind_path.write_text(yaml.dump(bind_data), encoding="utf-8")

    # README text with flaws
    readme_path = doc_dir / "README.md"
    readme_text = """# Q40 Quantum Solver Challenge

This system operates in an isolated sandbox environment.
We constrain proposals to RFC 8785 packet boundaries.
Results demonstrate a significant advantage over baselines.
Total cost for trial was $0.0525.

See local logs at [Worktree](file:///C:/Users/a343o/.gemini/antigravity/worktrees/the_symbol_game/test.log).
"""
    readme_path.write_text(readme_text, encoding="utf-8")
    return readme_path


@pytest.fixture
def corrected_doc_setup(tmp_path: Path) -> Path:
    """Creates a clean corrected README fixture."""
    doc_dir = tmp_path / "clean_readme"
    doc_dir.mkdir()

    script_path = doc_dir / "solve.py"
    script_path.write_text("print('clean script')", encoding="utf-8")
    import hashlib
    actual_digest = f"sha256:{hashlib.sha256(script_path.read_bytes()).hexdigest()}"

    receipt_path = doc_dir / "receipt.json"
    receipt_data = {
        "schema": "receipt.v1",
        "scripts": {
            "solve.py": actual_digest,
        },
        "metrics": {
            "cost_usd": "0.052494",
        },
    }
    receipt_path.write_text(json.dumps(receipt_data, indent=2), encoding="utf-8")

    bind_path = doc_dir / "claims.bind.yaml"
    bind_data = [
        {
            "anchor": "0.052494",
            "value": "0.052494",  # Exact match
            "receipt": "receipt.json",
            "pointer": "/metrics/cost_usd",
        }
    ]
    bind_path.write_text(yaml.dump(bind_data), encoding="utf-8")

    # Clean target doc
    target_link = doc_dir / "details.md"
    target_link.write_text("# Details\n", encoding="utf-8")

    readme_path = doc_dir / "README.md"
    readme_text = """# Q40 Quantum Solver Challenge

The process runs as an ordinary subprocess, not sandboxed.
We emit tagged canonical bytes, not RFC 8785.
We observe no advantage over baselines in this single trial.
Total spend was 0.052494 micro-USD.

See local documentation at [Details](details.md).
"""
    readme_path.write_text(readme_text, encoding="utf-8")
    return readme_path


def test_q40_flawed_fixture_yields_expected_findings(flawed_doc_setup: Path) -> None:
    """Witness Test (U22):

    Flawed README yields SANDBOX_UNSUPPORTED, JCS_UNSUPPORTED,
    ADVANTAGE_UNREGISTERED, ABSOLUTE_LINK, NUMBER_MISMATCH, and STALE_RECEIPT.
    """
    linter = DocumentLinter(tolerance=0.0)
    report = linter.lint_file(flawed_doc_setup)

    assert report.passed is False
    codes = {f.code for f in report.findings}

    assert FindingCode.ABSOLUTE_LINK in codes
    assert FindingCode.SANDBOX_UNSUPPORTED in codes
    assert FindingCode.JCS_UNSUPPORTED in codes
    assert FindingCode.ADVANTAGE_UNREGISTERED in codes
    assert FindingCode.NUMBER_MISMATCH in codes
    assert FindingCode.STALE_RECEIPT in codes


def test_corrected_fixture_yields_zero_findings(corrected_doc_setup: Path) -> None:
    """Witness Test (U22): Corrected README yields zero findings."""
    linter = DocumentLinter(tolerance=0.0)
    report = linter.lint_file(corrected_doc_setup)

    assert report.passed is True, f"Expected 0 findings, got: {[f.message for f in report.findings]}"
    assert len(report.findings) == 0


def test_mutation_kill_gate_tolerance_allows_discrepancy(flawed_doc_setup: Path) -> None:
    """Mutation Kill Gate (U22):

    Comparing with tolerance allows mismatch between $0.0525 and 0.052494.
    Zero-tolerance strict comparison MUST fail on this discrepancy.
    """
    strict_linter = DocumentLinter(tolerance=0.0)
    report_strict = strict_linter.lint_file(flawed_doc_setup)
    mismatch_findings = [f for f in report_strict.findings if f.code == FindingCode.NUMBER_MISMATCH]
    assert len(mismatch_findings) == 1
    assert "Exact mismatch" in mismatch_findings[0].message


def test_mutation_kill_gate_negation_handling() -> None:
    """Negated mentions must not be flagged as unsupported claims."""
    negated_text = "The system uses tagged canonical JSON, not RFC 8785."
    linter = DocumentLinter(tolerance=0.0)
    findings = linter._lint_conditional_phrases(Path("dummy.md"), negated_text)
    assert len(findings) == 0
