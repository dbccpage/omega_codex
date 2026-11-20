"""Countermodel 02: L_infty Plane PR-Box Witness and Parallelogram Defect.

Demonstrates that, under the norm-only assumptions (a real normed plane, effects in the dual unit ball,
unbiased binary readout),
the l_infty plane (R^2, ||.||_infty)
admits contractive linear unit effects and normalized states achieving the algebraic
CHSH ceiling S = 4 (the Popescu-Rohrlich box), while exhibiting a negative basis
parallelogram defect Delta_basis = -2 (and state-pair defect Delta_uv = +4).

This countermodel shows that those assumptions without the parallelogram law do not
entail the Tsirelson ceiling 2*sqrt(2), and that dual polyhedral geometries
(l_infty dual to l1) both saturate the algebraic ceiling S = 4.
"""

from __future__ import annotations

from fractions import Fraction
from typing import NamedTuple


class LinftyCorrelationResult(NamedTuple):
    correlations: tuple[Fraction, Fraction, Fraction, Fraction]
    chsh_value: Fraction
    basis_parallelogram_defect: Fraction
    state_parallelogram_defect: Fraction
    behavior: tuple[tuple[Fraction, ...], ...]


def linfty_norm(v: tuple[Fraction, Fraction]) -> Fraction:
    """Exact l_infty norm on R^2: ||(x1, x2)||_infty = max(|x1|, |x2|)."""
    return max(abs(v[0]), abs(v[1]))


def l1_norm(f: tuple[Fraction, Fraction]) -> Fraction:
    """Exact dual l1 norm on (R^2)*: ||(f1, f2)||_1 = |f1| + |f2|."""
    return abs(f[0]) + abs(f[1])


def evaluate_effect(f: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> Fraction:
    """Canonical linear functional evaluation f(v) = f1*v1 + f2*v2."""
    return f[0] * v[0] + f[1] * v[1]


def parallelogram_defect_linfty(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> Fraction:
    """Compute ||u+v||^2 + ||u-v||^2 - 2(||u||^2 + ||v||^2) under l_infty norm."""
    plus = (u[0] + v[0], u[1] + v[1])
    minus = (u[0] - v[0], u[1] - v[1])
    norm_u = linfty_norm(u)
    norm_v = linfty_norm(v)
    norm_plus = linfty_norm(plus)
    norm_minus = linfty_norm(minus)
    return (norm_plus * norm_plus + norm_minus * norm_minus) - 2 * (norm_u * norm_u + norm_v * norm_v)


def build_linfty_pr_witness() -> LinftyCorrelationResult:
    """Construct states and linear unit effects on the l_infty plane attaining CHSH = 4."""
    # States in the l_infty unit sphere
    u = (Fraction(1, 1), Fraction(1, 1))
    v = (Fraction(1, 1), Fraction(-1, 1))

    assert linfty_norm(u) == Fraction(1, 1), "State u must have unit l_infty norm"
    assert linfty_norm(v) == Fraction(1, 1), "State v must have unit l_infty norm"

    # Effects in the dual unit ball (l1 norm <= 1)
    g0 = (Fraction(1, 1), Fraction(0, 1))
    g1 = (Fraction(0, 1), Fraction(1, 1))

    assert l1_norm(g0) == Fraction(1, 1), "Effect g0 must have unit dual l1 norm"
    assert l1_norm(g1) == Fraction(1, 1), "Effect g1 must have unit dual l1 norm"

    # Evaluate correlators E_xy = g_x(s_y)
    e00 = evaluate_effect(g0, u)  # 1*1 + 0*1 = 1
    e01 = evaluate_effect(g0, v)  # 1*1 + 0*(-1) = 1
    e10 = evaluate_effect(g1, u)  # 0*1 + 1*1 = 1
    e11 = evaluate_effect(g1, v)  # 0*1 + 1*(-1) = -1

    correlations = (e00, e01, e10, e11)

    # CHSH sum S = E00 + E01 + E10 - E11
    chsh_val = e00 + e01 + e10 - e11

    # Parallelogram defect on standard basis e1=(1,0), e2=(0,1)
    e1 = (Fraction(1, 1), Fraction(0, 1))
    e2 = (Fraction(0, 1), Fraction(1, 1))
    defect_basis = parallelogram_defect_linfty(e1, e2)

    # Parallelogram defect on the state pair (u, v)
    defect_states = parallelogram_defect_linfty(u, v)

    # Full probability behavior table p(a, b | x, y) = (1 + a*b*E_xy) / 4
    outcomes = ((-1, -1), (-1, 1), (1, -1), (1, 1))
    behavior_rows = []
    for exy in correlations:
        row = tuple(Fraction(1 + a * b * exy, 4) for a, b in outcomes)
        behavior_rows.append(row)
    behavior = tuple(behavior_rows)

    return LinftyCorrelationResult(
        correlations=correlations,
        chsh_value=chsh_val,
        basis_parallelogram_defect=defect_basis,
        state_parallelogram_defect=defect_states,
        behavior=behavior,
    )


def test_linfty_plane_pr_box() -> None:
    """Verify that l_infty plane realizes the PR-box with defect Delta_basis = -2."""
    res = build_linfty_pr_witness()

    # 1. Exact correlators
    assert res.correlations == (Fraction(1), Fraction(1), Fraction(1), Fraction(-1))

    # 2. CHSH value attains algebraic maximum 4
    assert res.chsh_value == Fraction(4, 1)

    # 3. Parallelogram basis defect is strictly negative (-2) on standard basis
    assert res.basis_parallelogram_defect == Fraction(-2, 1)

    # 4. Parallelogram defect on witness states is strictly positive (+4)
    assert res.state_parallelogram_defect == Fraction(4, 1)

    # 5. Probabilities are strictly non-negative and normalized in each context
    for row in res.behavior:
        assert all(p >= 0 for p in row), "Probabilities must be non-negative"
        assert sum(row) == Fraction(1, 1), "Probabilities must sum to 1"

    # 6. Non-signaling marginals
    for x in range(2):
        row0 = res.behavior[2 * x]
        row1 = res.behavior[2 * x + 1]
        assert row0[0] + row0[1] == Fraction(1, 2)
        assert row1[0] + row1[1] == Fraction(1, 2)
        assert row0[2] + row0[3] == Fraction(1, 2)
        assert row1[2] + row1[3] == Fraction(1, 2)

    for y in range(2):
        row0 = res.behavior[y]
        row1 = res.behavior[2 + y]
        assert row0[0] + row0[2] == Fraction(1, 2)
        assert row1[0] + row1[2] == Fraction(1, 2)
        assert row0[1] + row0[3] == Fraction(1, 2)
        assert row1[1] + row1[3] == Fraction(1, 2)

    # 7. Verify PR-box pattern
    for r in range(3):
        assert res.behavior[r] == (Fraction(1, 2), Fraction(0), Fraction(0), Fraction(1, 2))
    assert res.behavior[3] == (Fraction(0), Fraction(1, 2), Fraction(1, 2), Fraction(0))


if __name__ == "__main__":
    test_linfty_plane_pr_box()
    res = build_linfty_pr_witness()
    print("=== Countermodel 02: L_infty Plane PR-Box Witness ===")
    print(f"Correlations (E00, E01, E10, E11): {res.correlations}")
    print(f"CHSH Value: {res.chsh_value}")
    print(f"Basis Parallelogram Defect: {res.basis_parallelogram_defect}")
    print(f"State-pair Parallelogram Defect: {res.state_parallelogram_defect}")
    print("Probability Behavior (PR-Box):")
    for idx, (x, y) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
        print(f"  P(a, b | x={x}, y={y}): {res.behavior[idx]}")
    print("STATUS: VERIFIED (CHSH = 4, Delta_basis = -2, Delta_uv = +4)")
