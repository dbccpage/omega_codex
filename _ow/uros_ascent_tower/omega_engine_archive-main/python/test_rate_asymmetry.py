"""Rate Asymmetry Measurement Framework.

Sweeps the conflict probability parameter and measures NGD (Negative Gluing
Defect) to characterize the rate asymmetry between local and global evaluator
agreement.  Implements the five tests from the AI Safety verification of
Paper 029.
"""

import math

from typing import Any

from omega_epk.metrics import (
    calculate_metrics,
    validate_metric_identity,
)
from omega_epk.simulation import (
    generate_synthetic_paths,
)

N = 1000
SEED = 42


def _sweep(steps: int = 11) -> list[tuple[float, Any]]:
    """Sweep p_conflict from 0.0 to 0.5 and return (p_conflict, report) pairs."""
    results = []
    for i in range(steps):
        p_c = i * 0.5 / (steps - 1)
        paths = generate_synthetic_paths(
            n=N,
            p_first=0.9,
            p_second=0.9,
            p_conflict=p_c,
            p_rescue=0.0,
            seed=SEED,
            example_type="swe",
        )
        report = calculate_metrics(paths)
        results.append((p_c, report))
    return results


# ── Test 1: NGD = 0 when p_conflict = 0 ─────────────────────────────────


def test_ngd_zero_at_zero_conflict():
    """With zero conflict probability, NGD must be exactly 0."""
    paths = generate_synthetic_paths(
        n=N,
        p_first=0.9,
        p_second=0.9,
        p_conflict=0.0,
        p_rescue=0.0,
        seed=SEED,
        example_type="swe",
    )
    report = calculate_metrics(paths)
    assert report.ngd == 0.0, f"Expected NGD=0 at p_conflict=0, got {report.ngd}"


# ── Test 2: NGD monotone in p_conflict ───────────────────────────────────


def test_ngd_monotone_in_conflict():
    """NGD must be non-decreasing as p_conflict increases from 0 to 0.5."""
    results = _sweep(steps=11)
    for i in range(1, len(results)):
        p_prev, r_prev = results[i - 1]
        p_curr, r_curr = results[i]
        assert r_curr.ngd >= r_prev.ngd - 1e-9, (
            f"NGD decreased from {r_prev.ngd} (p_conflict={p_prev}) "
            f"to {r_curr.ngd} (p_conflict={p_curr})"
        )


# ── Test 3: Authority backlog ignition point ─────────────────────────────


def test_rate_asymmetry_threshold():
    """Find the smallest p_conflict where NGD exceeds 5%.

    This is the 'authority backlog ignition point' — the conflict rate at
    which the evaluator gluing defect becomes operationally significant.
    """
    threshold = None
    for i in range(101):
        p_c = i * 0.5 / 100
        paths = generate_synthetic_paths(
            n=N,
            p_first=0.9,
            p_second=0.9,
            p_conflict=p_c,
            p_rescue=0.0,
            seed=SEED,
            example_type="swe",
        )
        report = calculate_metrics(paths)
        if report.ngd > 0.05:
            threshold = p_c
            break

    # We expect a threshold to exist somewhere in [0, 0.5]
    assert threshold is not None, "NGD never exceeded 5% in the sweep"
    # The threshold should be positive (zero conflict → zero NGD)
    assert threshold > 0.0, "Threshold at p_conflict=0 is degenerate"


# ── Test 4: SWE-realistic interpretation ─────────────────────────────────


def test_verification_ratio_interpretation():
    """At SWE-realistic p_conflict=0.15, report NGD, GPR, LPR, avg_delta."""
    paths = generate_synthetic_paths(
        n=N,
        p_first=0.9,
        p_second=0.9,
        p_conflict=0.15,
        p_rescue=0.0,
        seed=SEED,
        example_type="swe",
    )
    report = calculate_metrics(paths)

    # Basic sanity: NGD should be non-trivial at 15% conflict
    assert report.ngd > 0.0, "Expected positive NGD at p_conflict=0.15"
    # GPR <= LPR when p_rescue=0 and p_conflict>0 (hidden failures reduce GPR)
    assert report.gpr <= report.lpr + 1e-9, (
        f"GPR ({report.gpr}) should not exceed LPR ({report.lpr}) when p_rescue=0"
    )
    # avg_delta_eval = GPR - LPR should be non-positive
    assert report.avg_delta_eval <= 1e-9, (
        f"avg_delta_eval should be <= 0 when p_rescue=0, got {report.avg_delta_eval}"
    )
    # Validate the metric identities hold
    validate_metric_identity(report)


# ── Test 5: Partition unity invariant across sweep ───────────────────────


def test_ngd_invariant_partition_unity():
    """For every sweep point, the three metric invariants must hold:

    1. GPR - LPR = avg_delta_eval
    2. NGD + positive_defect_rate + zero_defect_rate = 1.0
    3. EGD = NGD + positive_defect_rate
    """
    results = _sweep(steps=11)
    for p_c, report in results:
        # validate_metric_identity raises on failure
        validate_metric_identity(report, tol=1e-9)

        # Double-check partition unity explicitly
        partition_sum = (
            report.ngd + report.positive_defect_rate + report.zero_defect_rate
        )
        assert math.isclose(partition_sum, 1.0, abs_tol=1e-9), (
            f"Partition unity violated at p_conflict={p_c}: "
            f"NGD={report.ngd} + PGD={report.positive_defect_rate} "
            f"+ ZDR={report.zero_defect_rate} = {partition_sum}"
        )
