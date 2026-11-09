"""Canonical Chapter 19: The Unpaid Quantum Interfaces.

AuthorityEffect: None; constructive Sorkin 3-path interference, PR box noncontextuality obstruction, and POVM non-determination.
Governing claim: WDP-CH19-P01, P02, P04, P05, P11, P14 (Sorkin hierarchy and contextuality).
"""

import math
from fractions import Fraction
from itertools import product
from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_fraction, require_int
from wdp.obstruction import solve_standard_lp


def sorkin_3path_alternating_sum(
    amplitudes: tuple[Fraction, ...],
    power: int,
) -> Fraction:
    """Evaluate Sorkin 3-path interference quantity I_3(A, B, C) under L_p norm.

    I_3 = P(ABC) - P(AB) - P(AC) - P(BC) + P(A) + P(B) + P(C).
    For quadratic readout (p=2), I_3 = 0 identically (Born rule).
    For higher-order readout (p=4), I_3 != 0 in general.
    """
    if len(amplitudes) != 3:
        raise ValueError("Exactly 3 amplitudes required for Sorkin 3-path calculation")
    p = require_int(power, "power")
    a1, a2, a3 = (require_fraction(x, "amp") for x in amplitudes)

    def P(*terms: Fraction) -> Fraction:
        return abs(sum(terms, Fraction(0, 1))) ** p

    p_abc = P(a1, a2, a3)
    p_ab = P(a1, a2)
    p_ac = P(a1, a3)
    p_bc = P(a2, a3)
    p_a = P(a1)
    p_b = P(a2)
    p_c = P(a3)

    return p_abc - p_ab - p_ac - p_bc + p_a + p_b + p_c


def _has_rational_square_root(frac: Fraction) -> bool:
    """Check if an exact rational has a rational square root."""
    if frac < 0:
        return False
    n, d = frac.numerator, frac.denominator
    isqrt_n = math.isqrt(n)
    if isqrt_n * isqrt_n != n:
        return False
    isqrt_d = math.isqrt(d)
    return isqrt_d * isqrt_d == d


def pythagorean_phase_no_square_root() -> bool:
    """Verify that Pythagorean phase (3 + 4i)/5 has no square root in Q(i).

    If (u + v i)^2 = (3 + 4i)/5 with u, v in Q:
    u^2 - v^2 = 3/5, 2 u v = 4/5 => u^2 + v^2 = 1.
    2 u^2 = 1 + 3/5 = 8/5 => u^2 = 4/5.
    2 v^2 = 1 - 3/5 = 2/5 => v^2 = 1/5.
    Neither 4/5 nor 1/5 has a rational square root since 5 is square-free in Z.
    """
    re_part = Fraction(3, 5)
    im_part = Fraction(4, 5)
    norm_sq = re_part * re_part + im_part * im_part
    assert norm_sq == Fraction(1, 1)

    u_sq = (norm_sq + re_part) / 2  # 4/5
    v_sq = (norm_sq - re_part) / 2  # 1/5

    has_u = _has_rational_square_root(u_sq)
    has_v = _has_rational_square_root(v_sq)

    return not (has_u and has_v)


def pr_box_missing_global_section() -> dict[str, Any]:
    """Demonstrate that the Popescu-Rohrlich box achieves CHSH = 4 without a non-negative global table.

    Evaluates exact joint probabilities, computes the 4 Bell-CHSH correlators,
    and solves the 16-profile linear feasibility LP over Q using two-phase simplex.
    """
    # PR box joint probabilities p(a, b | x, y)
    def pr_box_prob(x: int, y: int, a: int, b: int) -> Fraction:
        return Fraction(1, 2) if (a ^ b) == (x & y) else Fraction(0, 1)

    # Compute CHSH correlators E(x, y) = sum_{a, b} (-1)^{a+b} p(a, b | x, y)
    e: dict[tuple[int, int], Fraction] = {}
    for x in (0, 1):
        for y in (0, 1):
            corr = Fraction(0, 1)
            for a in (0, 1):
                for b in (0, 1):
                    sign = 1 if (a + b) % 2 == 0 else -1
                    corr += Fraction(sign, 1) * pr_box_prob(x, y, a, b)
            e[(x, y)] = corr

    chsh_val = e[(0, 0)] + e[(0, 1)] + e[(1, 0)] - e[(1, 1)]
    classical_bound = Fraction(2, 1)
    violates_chsh = chsh_val > classical_bound

    # Solve linear feasibility for non-negative global table over 16 deterministic profiles
    profiles = list(product((0, 1), repeat=4))
    n_vars = len(profiles)  # 16
    costs = [Fraction(0, 1)] * n_vars

    rows: list[list[Fraction]] = []
    rhs: list[Fraction] = []

    # Normalization constraint: sum_{lambda} q_lambda = 1
    rows.append([Fraction(1, 1)] * n_vars)
    rhs.append(Fraction(1, 1))

    # Marginal consistency constraints: for each (x, y) and (a, b)
    for x in (0, 1):
        for y in (0, 1):
            for a in (0, 1):
                for b in (0, 1):
                    row = [Fraction(0, 1)] * n_vars
                    for idx, (a0, a1, b0, b1) in enumerate(profiles):
                        alpha_x = a0 if x == 0 else a1
                        beta_y = b0 if y == 0 else b1
                        if alpha_x == a and beta_y == b:
                            row[idx] = Fraction(1, 1)
                    rows.append(row)
                    rhs.append(pr_box_prob(x, y, a, b))

    lp_res = solve_standard_lp(costs, rows, rhs)
    has_nonnegative_global_table = isinstance(lp_res, Accepted)

    return {
        "chsh_value": chsh_val,
        "classical_bound": classical_bound,
        "violates_classical_bound": violates_chsh,
        "has_nonnegative_global_table": has_nonnegative_global_table,
        "contextuality_witnessed": violates_chsh and not has_nonnegative_global_table,
    }


def povm_does_not_determine_instrument() -> dict[str, Any]:
    """Demonstrate that a POVM does not determine the physical update instrument.

    Two instruments with identical POVM effects E0 = [[1, 0], [0, 0]], E1 = [[0, 0], [0, 1]]:
    - Instrument 1 (Lueders projective measurement): updates state |0> to |0>.
    - Instrument 2 (Measure-and-prepare): updates state |0> to |psi_prep> = (3/5, 4/5).
    Post-measurement states are not parallel.
    """
    lueders_post = (Fraction(1, 1), Fraction(0, 1))
    prep_post = (Fraction(3, 5), Fraction(4, 5))
    are_parallel = (lueders_post[0] * prep_post[1] == lueders_post[1] * prep_post[0])
    return {
        "lueders_post_state": lueders_post,
        "prepare_post_state": prep_post,
        "states_are_parallel": are_parallel,
        "povm_underdetermines_instrument": not are_parallel,
    }


def evaluate_ch19() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 19 quantum interface invariants."""
    # Sorkin 3-path test on amplitudes (1, 1, 1):
    amps = (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))
    i3_quad = sorkin_3path_alternating_sum(amps, power=2)
    i3_quartic = sorkin_3path_alternating_sum(amps, power=4)

    if i3_quad != 0:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Quadratic Sorkin sum non-zero: expected 0, got {i3_quad}",
        )

    if i3_quartic != Fraction(36, 1):
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Quartic Sorkin sum mismatch: expected 36, got {i3_quartic}",
        )

    # PR box contextuality
    pr = pr_box_missing_global_section()
    if not pr["violates_classical_bound"] or pr["has_nonnegative_global_table"]:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="PR box contextuality demonstration failed",
        )

    # POVM non-determination
    povm = povm_does_not_determine_instrument()
    if not povm["povm_underdetermines_instrument"]:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="POVM instrument underdetermination failed",
        )

    return Accepted({
        "chapter": 19,
        "sorkin_i3_quadratic_zero": True,
        "sorkin_i3_quartic_nonzero": i3_quartic,
        "pr_box_chsh_value": pr["chsh_value"],
        "pythagorean_no_sqrt_in_qi": pythagorean_phase_no_square_root(),
        "povm_underdetermines_instrument": True,
        "authority_effect": AuthorityEffect.NONE,
    })
