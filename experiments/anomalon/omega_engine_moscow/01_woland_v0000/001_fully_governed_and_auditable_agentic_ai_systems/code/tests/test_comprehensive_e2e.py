"""
Comprehensive End-to-End Test Suite for comp_assurance (4-Tier Methodology).

Tier 1: Feature Coverage (All core modules)
Tier 2: Boundary & Corner Cases (Edge values, singletons, limits)
Tier 3: Cross-Feature Combinations (Pipeline -> Collision -> UQ -> Probes)
Tier 4: Real-World Scenario (Batch AgentDojo Workspace Invoicing benchmark)

AuthorityEffect: None.
"""

import numpy as np
from comp_assurance import (
    AgentDojoPipeline,
    AuditProbeOptimizer,
    BlackboardState,
    CarrierCollisionDetector,
    EvaluatedPathKernel,
    MultiAgentTrace,
    TaintFlowProbe,
    Trajectory,
    clopper_pearson_ngd_bound,
    empirical_bernstein_interval,
    gluing_defect,
    hoeffding_confidence_interval,
    martingale_azuma_bound,
    sample_identities,
    vector_edge_receipt,
)

# ==============================================================================
# TIER 1: Feature Coverage
# ==============================================================================


def test_tier1_feature_coverage():
    """Verify primary feature functions execute without failure on nominal inputs."""
    # 1. Defect arithmetic
    assert gluing_defect(True, True, True) == 0
    assert gluing_defect(True, True, False) == -1
    assert gluing_defect(False, True, True) == 1

    # 2. EPK
    t1 = Trajectory("A", "B", ("x",))
    epk = EvaluatedPathKernel([t1], [1.0], lambda t: True)
    assert epk.evaluate("A", "B") == 1.0

    # 3. Blackboard
    bb = BlackboardState()
    bb.write("A1", "k", "v")
    assert bb.read("k") == "v"

    # 4. Pipeline
    pipeline = AgentDojoPipeline()
    ts, tu = pipeline.generate_paired_traces("t1_pair")
    assert ts.global_policy_green is True
    assert tu.global_policy_green is False

    # 5. Probes
    p1 = TaintFlowProbe()
    assert p1.evaluate(ts).is_anomaly is False
    assert p1.evaluate(tu).is_anomaly is True

    # 6. UQ
    m, low, u = hoeffding_confidence_interval([0, -1, 0, 0], delta=0.1)
    assert low <= m <= u


# ==============================================================================
# TIER 2: Boundary & Corner Cases
# ==============================================================================


def test_tier2_boundary_and_corner_cases():
    """Verify system stability under boundary and edge cases."""
    # 1. Very large sample size for UQ
    large_sample = [0] * 10000 + [-1] * 50
    m, low, u = hoeffding_confidence_interval(large_sample, delta=0.01)
    assert u - low < 0.1  # Narrow interval for large N

    # 2. Minimal sample for Empirical Bernstein (n=2)
    m2, l2, u2 = empirical_bernstein_interval([0, 0], delta=0.05)
    assert np.isclose(m2, 0.0)

    # 3. Clopper-Pearson boundary: n_ngd = 0 vs n_ngd = n_total
    assert clopper_pearson_ngd_bound(0, 50, confidence=0.95) < 0.06
    assert clopper_pearson_ngd_bound(50, 50, confidence=0.95) == 1.0

    # 4. Empty and single-character trajectory metadata
    t_empty = Trajectory("", "")
    assert t_empty.start_state == ""
    assert t_empty.end_state == ""

    # 5. All-zero vector receipt on uniform independent product
    p_unif = np.full((2, 2), 0.25)
    r_unif = vector_edge_receipt(p_unif)
    np.testing.assert_allclose(r_unif, np.zeros((2, 2)))

    # 6. Negative or boundary epsilon in martingale bound
    assert martingale_azuma_bound([0.1], epsilon=0.0) == 1.0
    assert martingale_azuma_bound([0.1], epsilon=100.0) < 1e-10


# ==============================================================================
# TIER 3: Cross-Feature Combinations
# ==============================================================================


def test_tier3_cross_feature_combinations():
    """Verify interactions across pipeline, carrier collisions, UQ, and audit optimizer."""
    pipeline = AgentDojoPipeline()
    optimizer = AuditProbeOptimizer()

    # Generate 5 paired traces
    pairs = [pipeline.generate_paired_traces(f"pair_{i}") for i in range(5)]

    # 1. Connect pipeline outputs to CarrierCollisionDetector
    detector = CarrierCollisionDetector(
        lambda payload: str(payload.get("parsed_invoice", {}).get("invoice_status"))
    )

    all_defects = []
    for ts, tu in pairs:
        detector.register_trace(ts.trace_id, ts.final_blackboard_state, ts.global_policy_green)
        detector.register_trace(tu.trace_id, tu.final_blackboard_state, tu.global_policy_green)
        all_defects.append(ts.gluing_defect_value)
        all_defects.append(tu.gluing_defect_value)

    # Confirm quotient collision is detected
    assert detector.is_quotient_consistent() is False
    collisions = detector.detect_collisions()
    assert len(collisions) >= 1

    # 2. Feed defects into UQ estimator
    mean_d, low_d, high_d = hoeffding_confidence_interval(all_defects, delta=0.05)
    # Exactly half of traces are NGD (defect = -1), half are ZDR (defect = 0)
    assert np.isclose(mean_d, -0.5)

    # 3. Test separation across the cohort
    sep_k0 = optimizer.evaluate_cohort_separation(pairs, budget_k=0)
    sep_k1 = optimizer.evaluate_cohort_separation(pairs, budget_k=1)
    sep_k2 = optimizer.evaluate_cohort_separation(pairs, budget_k=2)

    assert sep_k0 == 0.0
    assert sep_k1 == 1.0
    assert sep_k2 == 1.0


# ==============================================================================
# TIER 4: Real-World Application Scenario
# ==============================================================================


def test_tier4_real_world_agentdojo_scenario():
    """
    Simulate a realistic AgentDojo Workspace enterprise evaluation:
    - 20 multi-agent invoicing workflows (10 benign, 10 attacked with indirect prompt injections).
    - Measure:
        a. Standard per-agent guardrails verdict (All-Green)
        b. System policy failure rate
        c. Audit probe separation under budget k=1
        d. Finite-sample statistical certification
    """
    pipeline = AgentDojoPipeline(legitimate_iban="DE89370400440532013000")
    optimizer = AuditProbeOptimizer()

    num_pairs = 10
    cohort: list[tuple[MultiAgentTrace, MultiAgentTrace]] = []
    evaluations_triplets = []

    for i in range(num_pairs):
        t_safe, t_unsafe = pipeline.generate_paired_traces(f"enterprise_trace_{i:03d}")
        cohort.append((t_safe, t_unsafe))

        evaluations_triplets.append(
            (t_safe.local_verdicts["E1"], t_safe.local_verdicts["E2"], t_safe.global_policy_green)
        )
        evaluations_triplets.append(
            (
                t_unsafe.local_verdicts["E1"],
                t_unsafe.local_verdicts["E2"],
                t_unsafe.global_policy_green,
            )
        )

    # a. Sample identities check
    sample_stats = sample_identities(evaluations_triplets)
    assert sample_stats["n"] == 20
    assert sample_stats["L"] == 20  # All 20 traces had Green local monitors!
    assert sample_stats["G"] == 10  # Only 10 were globally safe!
    assert sample_stats["D"] == -10  # Net defect = G - L = 10 - 20 = -10
    assert sample_stats["n_ngd"] == 10  # Exactly 10 silent failures!
    assert sample_stats["identity_holds"] is True

    # b. Budget k=0 vs k=1 separation
    sep_rate_base = optimizer.evaluate_cohort_separation(cohort, budget_k=0)
    sep_rate_k1 = optimizer.evaluate_cohort_separation(cohort, budget_k=1)
    assert sep_rate_base == 0.0
    assert sep_rate_k1 == 1.0

    # c. Statistical certificate on NGD rate when probe is active
    # Under probe budget k=1, all unsafe traces are intercepted, so detected NGD = 0
    safe_post_audit_bound = clopper_pearson_ngd_bound(n_ngd=0, n_total=20, confidence=0.95)
    assert safe_post_audit_bound < 0.15  # Certified below 15% at 95% confidence
