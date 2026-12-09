"""Tests for Claim Hygiene Auditor and BS Firewall."""

from anomalon.omega_engine.research_papers.use_cases.claim_hygiene_auditor import ClaimHygieneAuditor


def test_claim_hygiene_clean_prose() -> None:
    clean_text = (
        "This experimental model supports the stated conjecture under declared assumptions.\n"
        "The oracle checked that boundary conditions hold for the finite carrier.\n"
    )
    report = ClaimHygieneAuditor.audit_text(clean_text)
    assert report.passed
    assert report.total_violations == 0
    assert report.authority_effect == "None"


def test_claim_hygiene_detects_forbidden_words() -> None:
    hype_text = (
        "Our method proves that the algorithm is universal.\n"
        "It guarantees flawless convergence and obviously works perfectly.\n"
    )
    report = ClaimHygieneAuditor.audit_text(hype_text)
    assert not report.passed
    assert report.total_violations >= 4

    matched = {v.matched_word for v in report.violations}
    assert "proves" in matched
    assert "universal" in matched
    assert "guarantees" in matched
    assert "flawless" in matched
