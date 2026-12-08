"""
Unit and integration tests for uq_bounds.py.

Verifies:
- Hoeffding confidence intervals on defect sample means
- Empirical Bernstein intervals comparing wide vs narrow variance
- Exact Clopper-Pearson upper confidence bounds on NGD rate p_NGD
- Azuma-Hoeffding martingale concentration
- Dynamic monitorability diagnostics for assumptions A1-A8

AuthorityEffect: None.
"""

import numpy as np
import pytest
from comp_assurance.uq_bounds import (
    clopper_pearson_ngd_bound,
    dynamic_monitorability_assessment,
    empirical_bernstein_interval,
    hoeffding_confidence_interval,
    martingale_azuma_bound,
)


def test_hoeffding_confidence_interval():
    """Verify Hoeffding interval coverage and properties."""
    # Defect array with 100 samples
    defects = [0] * 80 + [-1] * 10 + [1] * 10
    mean, lower, upper = hoeffding_confidence_interval(defects, delta=0.05)

    assert np.isclose(mean, 0.0)
    assert lower < mean
    assert upper > mean
    assert lower >= -1.0
    assert upper <= 1.0

    # Error handling
    with pytest.raises(ValueError, match="empty"):
        hoeffding_confidence_interval([])
    with pytest.raises(ValueError, match="must be in"):
        hoeffding_confidence_interval([0], delta=0.0)


def test_empirical_bernstein_interval():
    """Verify Maurer & Pontil empirical Bernstein bound."""
    # Low variance sample: all zeros (ZDR)
    defects_low_var = [0] * 50
    m_low, l_low, u_low = empirical_bernstein_interval(defects_low_var, delta=0.05)

    # High variance sample: alternating -1 and 1
    defects_high_var = [-1, 1] * 25
    m_high, l_high, u_high = empirical_bernstein_interval(defects_high_var, delta=0.05)

    # Low variance should yield tighter half-width than high variance
    width_low = u_low - l_low
    width_high = u_high - l_high
    assert width_low < width_high

    with pytest.raises(ValueError, match="at least n=2"):
        empirical_bernstein_interval([0])


def test_clopper_pearson_ngd_bound():
    """
    Verify exact Clopper-Pearson one-sided confidence upper bound on NGD rate.
    At N=300 with 0 observed failures, bound should be approximately ln(20)/300 ~= 1.0%.
    """
    # 0 defects in 300 runs at 95% confidence
    bound_300 = clopper_pearson_ngd_bound(n_ngd=0, n_total=300, confidence=0.95)
    assert 0.009 < bound_300 < 0.011  # Around 0.99%

    # 1 defect in 100 runs
    bound_1_in_100 = clopper_pearson_ngd_bound(n_ngd=1, n_total=100, confidence=0.95)
    assert 0.04 < bound_1_in_100 < 0.055

    # 100% defects
    assert clopper_pearson_ngd_bound(n_ngd=10, n_total=10, confidence=0.95) == 1.0

    # Validation errors
    with pytest.raises(ValueError):
        clopper_pearson_ngd_bound(-1, 10)
    with pytest.raises(ValueError):
        clopper_pearson_ngd_bound(5, 0)
    with pytest.raises(ValueError):
        clopper_pearson_ngd_bound(15, 10)


def test_martingale_azuma_bound():
    """Verify Azuma-Hoeffding bound on martingale drift."""
    # 10 steps with bounded increments
    increments = [0.1] * 10
    prob_large_drift = martingale_azuma_bound(increments, epsilon=20.0, bound_per_step=2.0)
    assert prob_large_drift < 0.01

    prob_small_drift = martingale_azuma_bound(increments, epsilon=1.0, bound_per_step=2.0)
    assert prob_small_drift > prob_large_drift

    # Boundary cases
    assert martingale_azuma_bound([], epsilon=5.0) == 1.0
    assert martingale_azuma_bound(increments, epsilon=-1.0) == 1.0


def test_dynamic_monitorability_assessment():
    """Verify runtime assumption diagnostics for A1-A8."""
    # Healthy execution
    res_ok = dynamic_monitorability_assessment(
        trace_algebra_valid=True,
        boundary_complete=True,
        carrier_fidelity=True,
        receipts_present=True,
        drift_metric=0.05,
        drift_threshold=0.15,
    )
    assert res_ok["overall_runtime_safe_to_compose"] is False
    assert res_ok["monitored_prerequisites_pass"] is True
    assert res_ok["A6_kernel_triviality"] == "NOT_CHECKED_BY_THIS_FUNCTION"
    assert res_ok["A3_carrier_fidelity"] == "NO_COLLISION"

    # Degraded execution (collision detected + drift)
    res_degraded = dynamic_monitorability_assessment(
        trace_algebra_valid=True,
        boundary_complete=True,
        carrier_fidelity=False,
        receipts_present=True,
        drift_metric=0.25,
        drift_threshold=0.15,
    )
    assert res_degraded["overall_runtime_safe_to_compose"] is False
    assert res_degraded["A3_carrier_fidelity"] == "COLLISION_DETECTED"
    assert res_degraded["A8_environment_drift"] == "EXCESSIVE_DRIFT"
