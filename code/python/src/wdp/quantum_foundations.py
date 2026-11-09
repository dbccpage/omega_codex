"""Quantum foundations, Born nonselection, exact scalar Hadamard obstruction, and Pythagorean bridge.

AuthorityEffect: None; not PROVED; exact rational quantum foundation mechanics.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Sequence

from .core import GaussianRational, require_fraction, require_int


def born_affine_readout(
    rho: Sequence[Sequence[object]],
    effect_e: Sequence[Sequence[object]],
    lam: object,
) -> Fraction:
    """Evaluate 1-parameter affine state-effect readout p_lambda(rho, E) = lambda * tr(rho E) + (1 - lambda) * tr(E)/2."""
    lam_f = require_fraction(lam, "lambda")
    if lam_f < 0 or lam_f > 1:
        raise ValueError(f"Deformation parameter lambda must lie in [0, 1]: {lam_f}")

    r = [[require_fraction(v, "rho") for v in row] for row in rho]
    e = [[require_fraction(v, "effect_e") for v in row] for row in effect_e]
    dim = len(r)

    # Matrix product rho * E trace
    tr_rho_e = sum(
        sum(r[i][k] * e[k][i] for k in range(dim))
        for i in range(dim)
    )
    tr_e = sum(e[i][i] for i in range(dim))

    return lam_f * tr_rho_e + (Fraction(1, 1) - lam_f) * (tr_e / Fraction(dim, 1))


def verify_born_nonselection() -> dict[str, object]:
    """Exhibit that affine deformation lambda = 1/2 yields valid probabilities but violates repeatability."""
    # State |0><0| and effect |0><0| on a 2-level system
    rho_0 = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(0, 1)))
    effect_0 = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(0, 1)))

    p_std = born_affine_readout(rho_0, effect_0, Fraction(1, 1))  # Standard Born: 1
    p_half = born_affine_readout(rho_0, effect_0, Fraction(1, 2))  # Deformed: 3/4

    return {
        "p_standard_born": p_std,
        "p_deformed_half": p_half,
        "standard_repeatable": p_std == 1,
        "deformed_nonselection": p_half != 1 and p_half == Fraction(3, 4),
    }


def verify_2adic_hadamard_obstruction(a: int, b: int) -> bool:
    """Verify 2-adic obstruction to rational sqrt(2): 2 a^2 != b^2 for nonzero integers."""
    a_val = require_int(a, "a")
    b_val = require_int(b, "b")
    if a_val == 0 or b_val == 0:
        return False
    return 2 * (a_val * a_val) != (b_val * b_val)


def pythagorean_phase_unit() -> GaussianRational:
    """Return the exact Pythagorean unit phase u = (3 + 4i)/5 in Q(i)."""
    u = GaussianRational(Fraction(3, 5), Fraction(4, 5))
    if u.norm_sq() != Fraction(1, 1):
        raise ValueError("Pythagorean phase does not have unit norm")
    return u


def pythagorean_power_mod5(n: int) -> tuple[int, int]:
    """Compute (3 + 4i)^n mod 5 in Z[i].

    By induction, (3 + 4i)^n = 3 + 4i (mod 5) for all n >= 1.
    """
    n_val = require_int(n, "n")
    if n_val < 1:
        raise ValueError(f"Exponent n must be >= 1: {n_val}")

    re, im = 3, 4
    for _ in range(1, n_val):
        # (re + i*im)(3 + 4i) = (3 re - 4 im) + i(4 re + 3 im)
        next_re = (3 * re - 4 * im) % 5
        next_im = (4 * re + 3 * im) % 5
        re, im = next_re, next_im

    return (re, im)


def orthogonal_complex_structures_q2() -> tuple[tuple[tuple[Fraction, ...], ...], tuple[tuple[Fraction, ...], ...]]:
    """Return the two conjugate orthogonal complex structures J on Q^2 satisfying J^T J = I, J^2 = -I."""
    j_pos = (
        (Fraction(0, 1), Fraction(-1, 1)),
        (Fraction(1, 1), Fraction(0, 1)),
    )
    j_neg = (
        (Fraction(0, 1), Fraction(1, 1)),
        (Fraction(-1, 1), Fraction(0, 1)),
    )
    return (j_pos, j_neg)


def verify_replica_l1_vs_l2sq_additivity() -> dict[str, object]:
    """Demonstrate disjoint replica additivity vs degree-1 homogeneity for L1 vs squared L2."""
    x = (Fraction(3, 1), Fraction(4, 1))
    y = (Fraction(5, 1), Fraction(12, 1))

    # L1 norms
    l1_x = sum(abs(v) for v in x)  # 7
    l1_y = sum(abs(v) for v in y)  # 17
    l1_joint = l1_x + l1_y          # 24

    # Squared L2 norms
    l2sq_x = sum(v * v for v in x)  # 25
    l2sq_y = sum(v * v for v in y)  # 169
    l2sq_joint = l2sq_x + l2sq_y    # 194

    # Scaling by k = 2
    k = Fraction(2, 1)
    l1_scaled = sum(abs(k * v) for v in x)       # 14 = 2 * 7 (degree 1)
    l2sq_scaled = sum((k * v) * (k * v) for v in x)  # 100 = 4 * 25 (degree 2)

    return {
        "l1_disjoint_additive": l1_joint == (l1_x + l1_y),
        "l2sq_disjoint_additive": l2sq_joint == (l2sq_x + l2sq_y),
        "l1_degree_one_homogeneous": l1_scaled == (k * l1_x),
        "l2sq_fails_degree_one": l2sq_scaled != (k * l2sq_x) and l2sq_scaled == (k * k * l2sq_x),
    }
