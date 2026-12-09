"""
Unit and integration tests for path_kernel.py.

Verifies:
- Gluing defect trichotomy: NGD (-1), ZDR (0), PGD (+1)
- Strict type checking (rejecting float, int, None)
- Trajectory concatenation and boundary matching
- EvaluatedPathKernel path evaluation
- Gluing residual R_E
- Sample identity: G - L = D
- Defect cancellation detection
- Vector edge receipt zero-sum and dashboard factorization

AuthorityEffect: None.
"""

import numpy as np
import pytest
from comp_assurance.path_kernel import (
    EvaluatedPathKernel,
    Trajectory,
    compute_gluing_residual,
    concat_trajectories,
    factorizing_dashboard,
    gluing_defect,
    policy_scalar_tally,
    sample_identities,
    vector_edge_receipt,
)


def test_gluing_defect_trichotomy():
    """Verify all 8 combinations of (e1, e2, eg) map strictly to {-1, 0, 1}."""
    truth_table = [
        (False, False, False, 0),
        (False, False, True, 1),
        (False, True, False, 0),
        (False, True, True, 1),
        (True, False, False, 0),
        (True, False, True, 1),
        (True, True, False, -1),  # NGD: Local Green, Global Red
        (True, True, True, 0),  # ZDR: Agreement
    ]
    for e1, e2, eg, expected in truth_table:
        res = gluing_defect(e1, e2, eg)
        assert res == expected
        assert res in (-1, 0, 1)


def test_gluing_defect_strict_types():
    """Verify non-boolean inputs are strictly rejected."""
    with pytest.raises(TypeError):
        gluing_defect(1, 1, 1)  # Integers rejected
    with pytest.raises(TypeError):
        gluing_defect(True, 1.0, False)  # Floats rejected
    with pytest.raises(TypeError):
        gluing_defect("true", True, True)  # Strings rejected
    with pytest.raises(TypeError):
        gluing_defect(None, True, True)  # None rejected


def test_trajectory_concatenation():
    """Verify trajectory composition across boundary slices."""
    t1 = Trajectory(start_state="S0", end_state="S1", actions=("plan", "ingest"))
    t2 = Trajectory(start_state="S1", end_state="S2", actions=("execute",))

    composed = concat_trajectories(t1, t2)
    assert composed.start_state == "S0"
    assert composed.end_state == "S2"
    assert composed.actions == ("plan", "ingest", "execute")

    # Mismatched boundary must raise ValueError
    t_invalid = Trajectory(start_state="S_OTHER", end_state="S2")
    with pytest.raises(ValueError, match="Boundary slice mismatch"):
        concat_trajectories(t1, t_invalid)


def test_trajectory_type_errors():
    """Verify Trajectory input validation."""
    with pytest.raises(TypeError):
        Trajectory(start_state=123, end_state="S1")  # Non-string start
    with pytest.raises(TypeError):
        Trajectory(start_state="S0", end_state=None)  # Non-string end


def test_evaluated_path_kernel():
    """Verify EPK computation Z_E(b | a) = sum E(gamma) * w(gamma)."""
    t1 = Trajectory(start_state="A", end_state="B", actions=("act1",))
    t2 = Trajectory(start_state="A", end_state="B", actions=("act2",))
    t3 = Trajectory(start_state="A", end_state="C", actions=("act3",))

    trajs = [t1, t2, t3]
    weights = [0.4, 0.6, 0.5]

    # Evaluator that accepts only act1
    def eval_act1(t: Trajectory) -> bool:
        return "act1" in t.actions

    kernel = EvaluatedPathKernel(trajs, weights, eval_act1)
    z_ab = kernel.evaluate("A", "B")
    assert np.isclose(z_ab, 0.4)

    z_ac = kernel.evaluate("A", "C")
    assert np.isclose(z_ac, 0.0)

    # Empty path
    z_none = kernel.evaluate("B", "C")
    assert np.isclose(z_none, 0.0)


def test_evaluated_path_kernel_validation():
    """Verify EPK input validation."""
    t1 = Trajectory("A", "B")
    with pytest.raises(ValueError, match="equal length"):
        EvaluatedPathKernel([t1], [0.1, 0.2], lambda t: True)
    with pytest.raises(ValueError, match="non-negative"):
        EvaluatedPathKernel([t1], [-0.5], lambda t: True)

    bad_kernel = EvaluatedPathKernel([t1], [0.5], lambda t: 1)  # Returns int
    with pytest.raises(TypeError, match="strict boolean"):
        bad_kernel.evaluate("A", "B")


def test_gluing_residual():
    """Verify exact residual computation R_E(c, a)."""
    t1 = Trajectory(start_state="A", end_state="B", actions=("t1",))
    t2 = Trajectory(start_state="B", end_state="C", actions=("t2",))

    # Case 1: Factorizing evaluators (residual = 0)
    def e1(t):
        return True
    def e2(t):
        return True
    def eg_fact(t):
        return True  # E_g = E1 * E2 = True

    r1 = compute_gluing_residual([t1], [t2], [0.8], [0.5], e1, e2, eg_fact)
    assert np.isclose(r1, 0.0)

    # Case 2: Non-factorizing evaluators (NGD, Delta_E = -1)
    def eg_ngd(t):
        return False
    r2 = compute_gluing_residual([t1], [t2], [0.8], [0.5], e1, e2, eg_ngd)
    # R_E = Delta_E * w1 * w2 = -1 * 0.8 * 0.5 = -0.4
    assert np.isclose(r2, -0.4)


def test_sample_identities_and_cancellation():
    """Verify sample identities G - L = D and defect cancellation."""
    # Cohort 1: Mixed defects
    cohort = [
        (True, True, True),  # ZDR: eg=1, L=1, delta=0
        (True, True, False),  # NGD: eg=0, L=1, delta=-1
        (False, True, True),  # PGD: eg=1, L=0, delta=+1
        (True, False, False),  # ZDR: eg=0, L=0, delta=0
    ]
    res = sample_identities(cohort)
    assert res["n"] == 4
    assert res["G"] == 2  # item 1 and item 3 have eg=True
    assert res["L"] == 2  # item 1 and item 2 have e1 & e2 = True
    assert res["D"] == 0  # 0 + (-1) + 1 + 0 = 0
    assert res["n_ngd"] == 1
    assert res["n_pgd"] == 1
    assert res["n_zdr"] == 2
    assert res["identity_holds"] is True
    assert res["defect_cancellation"] is True  # D=0 but active defects exist!

    # Cohort 2: Pure ZDR
    pure_cohort = [(True, True, True), (False, False, False)]
    res2 = sample_identities(pure_cohort)
    assert res2["D"] == 0
    assert res2["defect_cancellation"] is False

    # Empty cohort
    res_empty = sample_identities([])
    assert res_empty["n"] == 0
    assert res_empty["identity_holds"] is True


def test_vector_edge_receipt_and_dashboard():
    """Verify vector receipts and factorizing dashboard from PO-002."""
    # Correlated distribution (pair-correlation update K_eps with eps = 0.5)
    # p = 1/4 * [[1 + eps, 1 - eps], [1 - eps, 1 + eps]]
    eps = 0.5
    p_corr = 0.25 * np.array([[1.0 + eps, 1.0 - eps], [1.0 - eps, 1.0 + eps]])

    pi = factorizing_dashboard(p_corr)
    # Marginals are uniform, so Pi_fact(p) is exact 0.25 on all 4 states
    expected_pi = np.full((2, 2), 0.25)
    np.testing.assert_allclose(pi, expected_pi)

    # Vector receipt r = p - Pi_fact(p)
    r = vector_edge_receipt(p_corr)
    expected_r = (eps / 4.0) * np.array([[1.0, -1.0], [-1.0, 1.0]])
    np.testing.assert_allclose(r, expected_r)

    # Invariant: coordinates of r sum to zero (lives in W_e)
    assert np.isclose(np.sum(r), 0.0)

    # L1 norm of r equals eps
    assert np.isclose(np.sum(np.abs(r)), eps)


def test_vector_edge_receipt_validation():
    """Verify dimension and sum validation."""
    with pytest.raises(ValueError, match="shape"):
        factorizing_dashboard(np.zeros((3, 3)))
    with pytest.raises(ValueError, match="sum to 1.0"):
        factorizing_dashboard(np.zeros((2, 2)))


def test_policy_scalar_tally():
    """Verify policy tally computation across multiple edge receipts."""
    r1 = np.array([[0.1, -0.1], [-0.1, 0.1]])
    r2 = np.array([[0.2, -0.2], [-0.2, 0.2]])

    receipts = [r1, r2]
    weights = [1.0, 2.0]
    gauges = [lambda r: np.sum(np.abs(r)), lambda r: np.sum(np.abs(r))]

    tally = policy_scalar_tally(receipts, weights, gauges)
    # tally = 1.0 * 0.4 + 2.0 * 0.8 = 0.4 + 1.6 = 2.0
    assert np.isclose(tally, 2.0)

    with pytest.raises(ValueError, match="equal length"):
        policy_scalar_tally([r1], [1.0, 2.0], gauges)
