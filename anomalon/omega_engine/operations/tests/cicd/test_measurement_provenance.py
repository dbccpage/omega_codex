"""Unit tests for measurement_provenance.py (STORY-034-002).

AuthorityEffect: None.
"""

from anomalon.omega_engine.operations.domain.cicd.measurement_provenance import (
    MeasuredFact,
    Provenance,
    evaluate_admission_provenance,
)


def test_evaluate_admission_provenance_measured_pass():
    facts = [
        MeasuredFact(name="worktree_clean", value=True, provenance=Provenance.MEASURED)
    ]
    ok, code = evaluate_admission_provenance(facts, strict_mode=True)
    assert ok is True
    assert code == "PROVENANCE_PASS"


def test_evaluate_admission_provenance_injected_refused_in_strict_mode():
    facts = [
        MeasuredFact(name="worktree_clean", value=True, provenance=Provenance.INJECTED)
    ]
    ok, code = evaluate_admission_provenance(facts, strict_mode=True)
    assert ok is False
    assert "PROVENANCE_REFUSED_UNTRUSTED_PROVENANCE" in code


def test_evaluate_admission_provenance_missing_fact():
    facts = []
    ok, code = evaluate_admission_provenance(facts, strict_mode=True)
    assert ok is False
    assert "PROVENANCE_REFUSED_MISSING_REQUIRED_FACT" in code
