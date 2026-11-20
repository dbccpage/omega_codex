"""Countermodel 03: Continuous Family of L_p Norms and Non-Tsirelson Ceilings.

Demonstrates that for any p in (1, infty) with p != 2, the 2D l_p plane (R^2, ||.||_p):
1. Strictly violates the parallelogram law on the standard basis, with defect
   Delta_p = 2^(1 + 2/p) - 4 != 0.
2. Admits explicit unit states and dual unit effects achieving a CHSH value of
   C(p) = max(2^(1 + 1/p), 2^(2 - 1/p)) > 2*sqrt(2).

The Tsirelson ceiling 2*sqrt(2) is attained as a global minimum across all p in [1, infty]
if and only if p = 2 (the Euclidean Hilbert plane). Any non-Euclidean l_p geometry
permits CHSH values strictly exceeding 2*sqrt(2).
"""

from __future__ import annotations

import math
from typing import NamedTuple


class LpWitnessResult(NamedTuple):
    p: float
    q: float
    basis_defect: float
    chsh_value: float
    tsirelson_bound: float
    chsh_exceeds_tsirelson: bool
    states: tuple[tuple[float, float], tuple[float, float]]
    effects: tuple[tuple[float, float], tuple[float, float]]


def lp_norm(v: tuple[float, float], p: float) -> float:
    """Compute ||v||_p = (|v1|^p + |v2|^p)^(1/p)."""
    return (abs(v[0]) ** p + abs(v[1]) ** p) ** (1.0 / p)


def dual_exponent(p: float) -> float:
    """Compute Holder conjugate exponent q such that 1/p + 1/q = 1."""
    if p == 1.0:
        return float("inf")
    if math.isinf(p):
        return 1.0
    return p / (p - 1.0)


def lp_parallelogram_defect(p: float) -> float:
    """Exact basis parallelogram defect on standard basis e1=(1,0), e2=(0,1):
    Delta_p = ||e1+e2||_p^2 + ||e1-e2||_p^2 - 2(||e1||_p^2 + ||e2||_p^2)
            = 2^(1 + 2/p) - 4.
    """
    return (2.0 ** (1.0 + 2.0 / p)) - 4.0


def lp_chsh_ceiling(p: float) -> float:
    """Theoretical maximum CHSH value in 2D l_p plane:
    C(p) = max(2^(1 + 1/p), 2^(2 - 1/p)).
    """
    return max(2.0 ** (1.0 + 1.0 / p), 2.0 ** (2.0 - 1.0 / p))


def build_lp_witness(p: float) -> LpWitnessResult:
    """Construct explicit unit states and dual unit effects realizing C(p)."""
    q = dual_exponent(p)
    defect = lp_parallelogram_defect(p)
    tsirelson = 2.0 * math.sqrt(2.0)

    if p <= 2.0:
        # For 1 < p <= 2: standard basis states attain 2^(1 + 1/p)
        u = (1.0, 0.0)
        v = (0.0, 1.0)
        # Dual effects in l_q normalizing (1, 1) and (1, -1)
        scale = 2.0 ** (-1.0 / q)
        f0 = (scale, scale)
        f1 = (scale, -scale)
    else:
        # For p > 2: diagonal states attain 2^(2 - 1/p)
        scale_state = 2.0 ** (-1.0 / p)
        u = (scale_state, scale_state)
        v = (scale_state, -scale_state)
        # Dual effects in l_q aligned with axes
        f0 = (1.0, 0.0)
        f1 = (0.0, 1.0)

    # Verify unit norms
    norm_u = lp_norm(u, p)
    norm_v = lp_norm(v, p)
    norm_f0 = lp_norm(f0, q)
    norm_f1 = lp_norm(f1, q)

    assert abs(norm_u - 1.0) < 1e-12, f"State u norm {norm_u} != 1 for p={p}"
    assert abs(norm_v - 1.0) < 1e-12, f"State v norm {norm_v} != 1 for p={p}"
    assert abs(norm_f0 - 1.0) < 1e-12, f"Effect f0 dual norm {norm_f0} != 1 for q={q}"
    assert abs(norm_f1 - 1.0) < 1e-12, f"Effect f1 dual norm {norm_f1} != 1 for q={q}"

    # Evaluate correlators
    e00 = f0[0] * u[0] + f0[1] * u[1]
    e01 = f0[0] * v[0] + f0[1] * v[1]
    e10 = f1[0] * u[0] + f1[1] * u[1]
    e11 = f1[0] * v[0] + f1[1] * v[1]

    chsh_val = e00 + e01 + e10 - e11
    expected_ceiling = lp_chsh_ceiling(p)
    assert abs(chsh_val - expected_ceiling) < 1e-12, (
        f"CHSH value {chsh_val} != expected ceiling {expected_ceiling} for p={p}"
    )

    return LpWitnessResult(
        p=p,
        q=q,
        basis_defect=defect,
        chsh_value=chsh_val,
        tsirelson_bound=tsirelson,
        chsh_exceeds_tsirelson=(chsh_val > tsirelson + 1e-10),
        states=(u, v),
        effects=(f0, f1),
    )


def test_lp_continuous_family() -> None:
    """Test family of l_p norms across p in (1, infty) \\ {2}."""
    test_p_values = [1.1, 1.25, 1.5, 1.75, 2.0, 2.5, 3.0, 4.0, 8.0]
    tsirelson = 2.0 * math.sqrt(2.0)

    for p in test_p_values:
        witness = build_lp_witness(p)
        expected_defect = (2.0 ** (1.0 + 2.0 / p)) - 4.0
        assert abs(witness.basis_defect - expected_defect) < 1e-12

        if p == 2.0:
            # At p = 2, parallelogram law holds and CHSH = 2*sqrt(2)
            assert abs(witness.basis_defect) < 1e-12, "Defect must be zero at p=2"
            assert abs(witness.chsh_value - tsirelson) < 1e-12, "CHSH must equal 2*sqrt(2) at p=2"
            assert not witness.chsh_exceeds_tsirelson
        else:
            # At p != 2, parallelogram law fails and CHSH strictly exceeds 2*sqrt(2)
            assert abs(witness.basis_defect) > 1e-4, f"Defect must be non-zero at p={p}"
            assert witness.chsh_value > tsirelson + 1e-6, (
                f"CHSH {witness.chsh_value} must strictly exceed 2*sqrt(2) for p={p}"
            )
            assert witness.chsh_exceeds_tsirelson

        # Check sign of defect
        if p < 2.0:
            assert witness.basis_defect > 0, f"Defect must be positive for p < 2 (p={p})"
        elif p > 2.0:
            assert witness.basis_defect < 0, f"Defect must be negative for p > 2 (p={p})"


if __name__ == "__main__":
    test_lp_continuous_family()
    print("=== Countermodel 03: Continuous Family of L_p Norms ===")
    print(f"{'p':>5} | {'q':>5} | {'Delta_p (Defect)':>16} | {'CHSH Ceiling':>14} | {'2*sqrt(2)':>10} | {'> Tsirelson':>12}")
    print("-" * 75)
    for p_val in [1.1, 1.25, 1.5, 1.75, 2.0, 2.5, 3.0, 4.0, 8.0, 16.0]:
        w = build_lp_witness(p_val)
        exceeds_str = "YES" if w.chsh_exceeds_tsirelson else ("NO (Exact)" if p_val == 2.0 else "NO")
        print(f"{p_val:5.2f} | {w.q:5.2f} | {w.basis_defect:16.8f} | {w.chsh_value:14.8f} | {w.tsirelson_bound:10.8f} | {exceeds_str:>12}")
    print("STATUS: VERIFIED (Parallelogram holds and Tsirelson attained iff p = 2)")
