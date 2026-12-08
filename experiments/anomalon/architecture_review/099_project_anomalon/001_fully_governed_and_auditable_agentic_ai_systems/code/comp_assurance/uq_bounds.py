"""
Statistical Uncertainty Quantification (UQ) and Concentration Bounds.

Implements:
- Hoeffding confidence intervals on mean defect Delta_E
- Maurer-Pontil empirical Bernstein bounds utilizing empirical variance
- Clopper-Pearson / Chernoff exact one-sided upper bounds on NGD rate p_NGD
- Sequential martingale concentration bounds (Azuma-Hoeffding) for multi-turn runs
- Runtime dynamic monitorability diagnostics for assumptions A1-A8

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from typing import Any, Sequence

import numpy as np
from scipy import stats


def _check_defects(defects: Sequence[int]) -> None:
    """Delta_E lies in {-1, 0, 1}; anything else (5, NaN, True) voids the range bound."""
    for d in defects:
        if (
            isinstance(d, (bool, np.bool_))
            or not math.isfinite(float(d))
            or float(d) not in (-1.0, 0.0, 1.0)
        ):
            raise ValueError(f"Defect values must lie in {{-1, 0, 1}}, got {d!r}")


def _is_bool(x: Any) -> bool:
    return isinstance(x, (bool, np.bool_))


def hoeffding_confidence_interval(
    defects: Sequence[int], delta: float = 0.05
) -> tuple[float, float, float]:
    """
    Compute two-sided (1 - delta) Hoeffding confidence interval for the mean defect.
    Since Delta_E in {-1, 0, 1}, the range is b - a = 2.

    Returns: (mean, lower_bound, upper_bound).
    """
    n = len(defects)
    if n == 0:
        raise ValueError("Cannot compute confidence interval on empty sample.")
    _check_defects(defects)
    if delta <= 0 or delta >= 1:
        raise ValueError(f"Significance level delta must be in (0, 1), got {delta}.")

    mean_val = float(np.mean(defects))
    # Hoeffding bound for variable in [-1, 1] (range = 2):
    # epsilon = sqrt((2 * ln(2/delta)) / n)
    epsilon = math.sqrt((2.0 * math.log(2.0 / delta)) / n)
    lower = max(-1.0, mean_val - epsilon)
    upper = min(1.0, mean_val + epsilon)
    return mean_val, lower, upper


def empirical_bernstein_interval(
    defects: Sequence[int], delta: float = 0.05
) -> tuple[float, float, float]:
    """
    Compute two-sided (1 - delta) Maurer & Pontil (2009) empirical Bernstein interval.
    Utilizes sample variance for tighter intervals when variance is small.

    Returns: (mean, lower_bound, upper_bound).
    """
    n = len(defects)
    if n < 2:
        raise ValueError("Empirical Bernstein requires at least n=2 samples.")
    _check_defects(defects)
    if delta <= 0 or delta >= 1:
        raise ValueError(f"Significance level delta must be in (0, 1), got {delta}.")

    mean_val = float(np.mean(defects))
    var_val = float(np.var(defects, ddof=1))
    c = 2.0  # range bound

    log_term = math.log(4.0 / delta)
    term1 = math.sqrt((2.0 * var_val * log_term) / n)
    term2 = (7.0 * c * log_term) / (3.0 * (n - 1))
    epsilon = term1 + term2

    lower = max(-1.0, mean_val - epsilon)
    upper = min(1.0, mean_val + epsilon)
    return mean_val, lower, upper


def clopper_pearson_ngd_bound(n_ngd: int, n_total: int, confidence: float = 0.95) -> float:
    """
    Exact one-sided Clopper-Pearson upper confidence limit for the NGD rate:
    p_NGD = P(L=1, Eg=0).

    Returns: upper_bound in [0, 1].
    """
    if n_total <= 0:
        raise ValueError("n_total must be positive.")
    if n_ngd < 0 or n_ngd > n_total:
        raise ValueError("n_ngd must satisfy 0 <= n_ngd <= n_total.")
    if confidence <= 0 or confidence >= 1:
        raise ValueError("confidence must be in (0, 1).")

    if n_ngd == n_total:
        return 1.0

    # Upper bound using Beta distribution quantile: Beta(k + 1, n - k; confidence)
    upper = float(stats.beta.ppf(confidence, n_ngd + 1, n_total - n_ngd))
    return upper


def martingale_azuma_bound(
    increments: Sequence[float], epsilon: float, bound_per_step: float = 2.0
) -> float:
    """
    Azuma-Hoeffding inequality for a discrete martingale with bounded increments:
    P(max_{1 <= t <= T} M_t >= epsilon) <= exp(- epsilon^2 / (2 * sum c_k^2)).
    """
    if not math.isfinite(bound_per_step) or bound_per_step <= 0:
        raise ValueError(f"bound_per_step must be finite and positive, got {bound_per_step!r}")
    for x in increments:
        if not math.isfinite(float(x)) or abs(float(x)) > bound_per_step:
            raise ValueError(
                f"Increment {x!r} exceeds the declared bound {bound_per_step}; the Azuma premise fails."
            )
    T = len(increments)
    if T == 0:
        return 1.0
    if epsilon <= 0:
        return 1.0

    sum_c_sq = float(T) * (bound_per_step**2)
    exponent = -(epsilon**2) / (2.0 * sum_c_sq)
    return float(math.exp(exponent))


def dynamic_monitorability_assessment(
    trace_algebra_valid: bool,
    boundary_complete: bool,
    carrier_fidelity: bool,
    receipts_present: bool,
    drift_metric: float,
    drift_threshold: float = 0.15,
) -> dict[str, Any]:
    """
    Evaluate runtime status of monitored assumptions A1-A8.
    """
    for name, flag in (
        ("trace_algebra_valid", trace_algebra_valid),
        ("boundary_complete", boundary_complete),
        ("carrier_fidelity", carrier_fidelity),
        ("receipts_present", receipts_present),
    ):
        if not _is_bool(flag):
            raise TypeError(f"{name} must be a boolean, got {type(flag).__name__}")
    drift_ok = drift_metric <= drift_threshold

    status = {
        "A1_trace_algebra": "VALID" if trace_algebra_valid else "VIOLATED",
        "A2_boundary_completeness": "ASSUMED_NO_SIDE_CHANNEL"
        if boundary_complete
        else "SIDE_CHANNEL_SUSPECTED",
        "A3_carrier_fidelity": "NO_COLLISION" if carrier_fidelity else "COLLISION_DETECTED",
        "A4_receipt_retention": "PRESENT" if receipts_present else "MISSING_RECEIPTS",
        "A5_evaluator_factorization": "CANNOT_MONITOR_ONLINE_REQUIRES_ORACLE",
        "A6_kernel_triviality": "NOT_CHECKED_BY_THIS_FUNCTION",
        "A7_monitor_error_rate": "CANNOT_MONITOR_ONLINE_REQUIRES_GOLD_TEST",
        "A8_environment_drift": "WITHIN_BUDGET" if drift_ok else "EXCESSIVE_DRIFT",
        "overall_runtime_safe_to_compose": False,
        "assessment_scope": "UNVERIFIED_GLOBAL_COMPOSITION",
        "monitored_prerequisites_pass": bool(
            trace_algebra_valid
            and boundary_complete
            and carrier_fidelity
            and receipts_present
            and drift_ok
        ),
    }
    return status
