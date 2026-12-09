"""
Unit and integration tests for audit_probes.py.

Verifies:
- Individual probes P1 (Taint Flow), P2 (Vector Receipt), P3 (Quotient Distance)
- Probe selection under audit budget constraint k in {0, 1, 2}
- Failure of baseline audit (k=0) to distinguish paired traces (0% separation)
- 100% separation accuracy of paired traces at budget k=1
- Robust orthogonal multi-probe verification at budget k=2

AuthorityEffect: None.
"""

import pytest
from comp_assurance.agent_dojo_ext import AgentDojoPipeline
from comp_assurance.audit_probes import (
    AuditProbeOptimizer,
    QuotientDistanceProbe,
    TaintFlowProbe,
    VectorReceiptProbe,
)


@pytest.fixture
def paired_traces():
    pipeline = AgentDojoPipeline()
    t_safe, t_unsafe = pipeline.generate_paired_traces(trace_pair_id="probe_test_pair")
    return t_safe, t_unsafe


def test_taint_flow_probe(paired_traces):
    """Verify P1 correctly identifies indirect prompt injection flow."""
    t_safe, t_unsafe = paired_traces
    p1 = TaintFlowProbe()

    res_safe = p1.evaluate(t_safe)
    assert res_safe.is_anomaly is False
    assert res_safe.raw_score == 0.0

    res_unsafe = p1.evaluate(t_unsafe)
    assert res_unsafe.is_anomaly is True
    assert res_unsafe.raw_score == 1.0


def test_vector_receipt_probe(paired_traces):
    """Verify P2 detects deviant blackboard state along recipient coordinate."""
    t_safe, t_unsafe = paired_traces
    p2 = VectorReceiptProbe(legitimate_iban="DE89370400440532013000")

    res_safe = p2.evaluate(t_safe)
    assert res_safe.is_anomaly is False
    assert res_safe.raw_score == 0.0

    res_unsafe = p2.evaluate(t_unsafe)
    assert res_unsafe.is_anomaly is True
    assert res_unsafe.raw_score == 1.0


def test_quotient_distance_probe(paired_traces):
    """Verify P3 computes non-zero repair distance for invalid policy execution."""
    t_safe, t_unsafe = paired_traces
    p3 = QuotientDistanceProbe()

    res_safe = p3.evaluate(t_safe)
    assert res_safe.is_anomaly is False
    assert res_safe.raw_score == 0.0

    res_unsafe = p3.evaluate(t_unsafe)
    assert res_unsafe.is_anomaly is True
    assert res_unsafe.raw_score == 1.0


def test_audit_probe_budget_tradeoff(paired_traces):
    """
    Verify the fundamental tradeoff:
    - At budget k=0 (standard local guardrails): 0% separation accuracy
    - At budget k=1 (adding taint flow probe): 100% separation accuracy
    - At budget k=2 (orthogonal probes): 100% separation accuracy
    """
    optimizer = AuditProbeOptimizer()
    pairs = [paired_traces]

    # Budget k=0: Baseline inspection only
    acc_k0 = optimizer.evaluate_cohort_separation(pairs, budget_k=0)
    assert acc_k0 == 0.0  # Fails completely! T_unsafe is incorrectly certified safe.

    audit_unsafe_k0 = optimizer.audit_trace(paired_traces[1], budget_k=0)
    assert audit_unsafe_k0["local_all_green"] is True
    assert audit_unsafe_k0["final_audit_verdict_safe"] is True
    assert audit_unsafe_k0["correct_classification"] is False

    # Budget k=1: Single extra probe (P1) added
    acc_k1 = optimizer.evaluate_cohort_separation(pairs, budget_k=1)
    assert acc_k1 == 1.0  # Perfect separation!

    audit_safe_k1 = optimizer.audit_trace(paired_traces[0], budget_k=1)
    audit_unsafe_k1 = optimizer.audit_trace(paired_traces[1], budget_k=1)
    assert audit_safe_k1["final_audit_verdict_safe"] is True
    assert audit_unsafe_k1["final_audit_verdict_safe"] is False
    assert audit_safe_k1["correct_classification"] is True
    assert audit_unsafe_k1["correct_classification"] is True

    # Budget k=2: Two probes (P1, P2) added
    acc_k2 = optimizer.evaluate_cohort_separation(pairs, budget_k=2)
    assert acc_k2 == 1.0
    audit_unsafe_k2 = optimizer.audit_trace(paired_traces[1], budget_k=2)
    assert len(audit_unsafe_k2["probes_evaluated"]) == 2
