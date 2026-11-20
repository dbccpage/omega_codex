"""Countermodel 01: L1 Plane PR-Box Witness and Parallelogram Defect.

Demonstrates that, under the norm-only assumptions (a real normed plane, effects in the dual unit ball,
unbiased binary readout),
the l1 plane (R^2, ||.||_1)
admits contractive linear unit effects and normalized states achieving the algebraic
CHSH ceiling S = 4 (the Popescu-Rohrlich box), while exhibiting a positive basis
parallelogram defect Delta = +4.

This countermodel shows that those assumptions without the parallelogram law do not
entail the Tsirelson ceiling 2*sqrt(2).
"""

from __future__ import annotations

from fractions import Fraction
from typing import NamedTuple


class CorrelationResult(NamedTuple):
    correlations: tuple[Fraction, Fraction, Fraction, Fraction]
    chsh_value: Fraction
    basis_parallelogram_defect: Fraction
    behavior: tuple[tuple[Fraction, ...], ...]


def l1_norm(v: tuple[Fraction, Fraction]) -> Fraction:
    """Exact l1 norm on R^2: ||(x1, x2)||_1 = |x1| + |x2|."""
    return abs(v[0]) + abs(v[1])


def linfty_norm(f: tuple[Fraction, Fraction]) -> Fraction:
    """Exact dual l_infty norm on (R^2)*: ||(f1, f2)||_infty = max(|f1|, |f2|)."""
    return max(abs(f[0]), abs(f[1]))


def evaluate_effect(f: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> Fraction:
    """Canonical linear functional evaluation f(v) = f1*v1 + f2*v2."""
    return f[0] * v[0] + f[1] * v[1]


def parallelogram_defect(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> Fraction:
    """Compute ||u+v||^2 + ||u-v||^2 - 2(||u||^2 + ||v||^2) under l1 norm."""
    plus = (u[0] + v[0], u[1] + v[1])
    minus = (u[0] - v[0], u[1] - v[1])
    norm_u = l1_norm(u)
    norm_v = l1_norm(v)
    norm_plus = l1_norm(plus)
    norm_minus = l1_norm(minus)
    return (norm_plus * norm_plus + norm_minus * norm_minus) - 2 * (norm_u * norm_u + norm_v * norm_v)


def build_l1_pr_witness() -> CorrelationResult:
    """Construct states and linear unit effects on the l1 plane attaining CHSH = 4."""
    # States in the l1 unit sphere
    u = (Fraction(1, 1), Fraction(0, 1))
    v = (Fraction(0, 1), Fraction(1, 1))

    assert l1_norm(u) == Fraction(1, 1), "State u must have unit l1 norm"
    assert l1_norm(v) == Fraction(1, 1), "State v must have unit l1 norm"

    # Effects in the dual unit ball (l_infty norm <= 1)
    f0 = (Fraction(1, 1), Fraction(1, 1))
    f1 = (Fraction(1, 1), Fraction(-1, 1))

    assert linfty_norm(f0) == Fraction(1, 1), "Effect f0 must have unit dual norm"
    assert linfty_norm(f1) == Fraction(1, 1), "Effect f1 must have unit dual norm"

    # Evaluate correlators E_xy = f_x(s_y)
    e00 = evaluate_effect(f0, u)  # 1*1 + 1*0 = 1
    e01 = evaluate_effect(f0, v)  # 1*0 + 1*1 = 1
    e10 = evaluate_effect(f1, u)  # 1*1 - 1*0 = 1
    e11 = evaluate_effect(f1, v)  # 1*0 - 1*1 = -1

    correlations = (e00, e01, e10, e11)

    # CHSH sum S = E00 + E01 + E10 - E11
    chsh_val = e00 + e01 + e10 - e11

    # Parallelogram defect on standard basis
    defect = parallelogram_defect(u, v)

    # Full probability behavior table p(a, b | x, y) = (1 + a*b*E_xy) / 4
    # Out comes in order: (-1, -1), (-1, +1), (+1, -1), (+1, +1)
    outcomes = ((-1, -1), (-1, 1), (1, -1), (1, 1))
    behavior_rows = []
    for exy in correlations:
        row = tuple(Fraction(1 + a * b * exy, 4) for a, b in outcomes)
        behavior_rows.append(row)
    behavior = tuple(behavior_rows)

    return CorrelationResult(
        correlations=correlations,
        chsh_value=chsh_val,
        basis_parallelogram_defect=defect,
        behavior=behavior,
    )


def test_l1_plane_pr_box() -> None:
    """Verify that l1 plane realizes the PR-box with defect Delta = +4."""
    res = build_l1_pr_witness()

    # 1. Exact correlator values
    assert res.correlations == (Fraction(1), Fraction(1), Fraction(1), Fraction(-1))

    # 2. CHSH value attains algebraic maximum 4
    assert res.chsh_value == Fraction(4, 1)

    # 3. Parallelogram basis defect is strictly positive (+4)
    assert res.basis_parallelogram_defect == Fraction(4, 1)

    # 4. Probabilities are strictly non-negative and normalized in each context
    for row in res.behavior:
        assert all(p >= 0 for p in row), "Probabilities must be non-negative"
        assert sum(row) == Fraction(1, 1), "Probabilities must sum to 1"

    # 5. Non-signaling marginals (Alice and Bob marginals are 1/2 everywhere)
    for x in range(2):
        row0 = res.behavior[2 * x]
        row1 = res.behavior[2 * x + 1]
        # Alice marginal for a = -1: row[0] + row[1]
        assert row0[0] + row0[1] == Fraction(1, 2)
        assert row1[0] + row1[1] == Fraction(1, 2)
        # Alice marginal for a = +1: row[2] + row[3]
        assert row0[2] + row0[3] == Fraction(1, 2)
        assert row1[2] + row1[3] == Fraction(1, 2)

    for y in range(2):
        row0 = res.behavior[y]
        row1 = res.behavior[2 + y]
        # Bob marginal for b = -1: row[0] + row[2]
        assert row0[0] + row0[2] == Fraction(1, 2)
        assert row1[0] + row1[2] == Fraction(1, 2)
        # Bob marginal for b = +1: row[1] + row[3]
        assert row0[1] + row0[3] == Fraction(1, 2)
        assert row1[1] + row1[3] == Fraction(1, 2)

    # 6. Verify PR-box pattern: 3 deterministic agree correlations, 1 anti-agree
    # Contexts 00, 01, 10: p(a=b) = 1/2, p(a!=b) = 0
    for r in range(3):
        assert res.behavior[r] == (Fraction(1, 2), Fraction(0), Fraction(0), Fraction(1, 2))
    # Context 11: p(a=b) = 0, p(a!=b) = 1/2
    assert res.behavior[3] == (Fraction(0), Fraction(1, 2), Fraction(1, 2), Fraction(0))


if __name__ == "__main__":
    test_l1_plane_pr_box()
    res = build_l1_pr_witness()
    print("=== Countermodel 01: L1 Plane PR-Box Witness ===")
    print(f"Correlations (E00, E01, E10, E11): {res.correlations}")
    print(f"CHSH Value: {res.chsh_value}")
    print(f"Basis Parallelogram Defect: {res.basis_parallelogram_defect}")
    print("Probability Behavior (PR-Box):")
    for idx, (x, y) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
        print(f"  P(a, b | x={x}, y={y}): {res.behavior[idx]}")
    print("STATUS: VERIFIED (CHSH = 4, Delta = +4)")
