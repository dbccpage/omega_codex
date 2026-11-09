"""Born rule difference bounds, trace-effect pairing, and nonselection of quadratic readouts.

AuthorityEffect: None; exact rational quantum mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from ..core import (
    Accepted,
    GaussianRational,
    Outcome,
    RefusalCode,
    Refused,
    require_gaussian,
    require_gaussian_matrix,
)
from .linalg_utils import (
    GMatrix,
    gmat_is_hermitian,
    gmat_mul,
    gmat_sub,
    gmat_trace,
)
from .trace_norm_inequalities import schatten_1_norm_hermitian


@dataclass(frozen=True)
class BornDifferenceReport:
    """Report on Born probability difference vs trace distance."""
    prob_rho: Fraction
    prob_sigma: Fraction
    diff: Fraction
    trace_distance_bound: Fraction
    satisfies_bound: bool


@dataclass(frozen=True)
class NonselectionWitness:
    """Witness demonstrating nonselection of quadratic vs quartic readouts."""
    amplitudes: tuple[GaussianRational, ...]
    r2_value: Fraction
    r4_value: Fraction
    is_r2_unit: bool
    r4_differs: bool


def evaluate_born_difference(
    rho: Sequence[Sequence[object]],
    sigma: Sequence[Sequence[object]],
    effect: Sequence[Sequence[object]],
) -> Outcome[BornDifferenceReport]:
    """Evaluate |Tr(E rho) - Tr(E sigma)| <= 1/2 ||rho - sigma||_1."""
    try:
        r_mat = require_gaussian_matrix(rho, "rho")
        s_mat = require_gaussian_matrix(sigma, "sigma")
        e_mat = require_gaussian_matrix(effect, "effect")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if not (gmat_is_hermitian(r_mat) and gmat_is_hermitian(s_mat) and gmat_is_hermitian(e_mat)):
        return Refused(RefusalCode.INVALID_INPUT, "States and effect must be Hermitian")

    p_rho = gmat_trace(gmat_mul(e_mat, r_mat)).re
    p_sigma = gmat_trace(gmat_mul(e_mat, s_mat)).re
    diff = abs(p_rho - p_sigma)

    delta_rho = gmat_sub(r_mat, s_mat)
    norm1 = schatten_1_norm_hermitian(delta_rho)
    bound = norm1 / 2

    return Accepted(BornDifferenceReport(
        prob_rho=p_rho,
        prob_sigma=p_sigma,
        diff=diff,
        trace_distance_bound=bound,
        satisfies_bound=(diff <= bound),
    ))


def verify_readout_nonselection(
    amplitudes: Sequence[object],
) -> Outcome[NonselectionWitness]:
    """Exhibit nonselection between quadratic and quartic amplitude readouts."""
    try:
        amps = tuple(require_gaussian(a, f"amp[{i}]") for i, a in enumerate(amplitudes))
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    if len(amps) == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Amplitudes cannot be empty")

    # Quadratic sum: sum |z_i|^2
    sum_sq = sum((a.norm_sq() for a in amps), Fraction(0, 1))
    if sum_sq == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Total norm square cannot be zero")

    # R2 = sum |z_i|^2 / sum |z_i|^2 == 1
    r2 = sum_sq / sum_sq

    # Quartic sum: sum |z_i|^4 / (sum |z_i|^2)^2
    sum_quartic = sum((a.norm_sq() * a.norm_sq() for a in amps), Fraction(0, 1))
    r4 = sum_quartic / (sum_sq * sum_sq)

    return Accepted(NonselectionWitness(
        amplitudes=amps,
        r2_value=r2,
        r4_value=r4,
        is_r2_unit=(r2 == 1),
        r4_differs=(r4 != r2),
    ))
