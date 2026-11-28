"""Regge wall sums and an explicitly post-hoc 248 -> 137 comparison.

AuthorityEffect: None. Stdlib only (math).
"""

from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction
from itertools import combinations
from typing import Any

from gr_l1.domain.result import DomainError, Err, Ok, Result

PI = math.pi
QED_ALPHA_INV = 137.035999177
QED_ALPHA_INV_SOURCE = "https://physics.nist.gov/cuu/pdf/wallet_2022.pdf"


def deficit_units(k: int) -> int:
    """Deficit in units of pi/3: (6 - k). Flat interior k=6 gives 0."""
    return 6 - k


def eight_pi_cubed() -> float:
    """(2*pi)^3 = 8*pi^3."""
    return 8.0 * PI**3


def four_pi_cubed() -> float:
    return 4.0 * PI**3


def alpha_inv_pi_poly() -> float:
    """Hand-selected arithmetic expression 4*pi^3 + pi^2 + pi."""
    return 4.0 * PI**3 + PI**2 + PI


def three_cycle_D() -> float:
    return 1.0 - 9.0 / (PI**2)


def alpha_inv_4pi_over_D() -> float:
    return (4.0 * PI) / three_cycle_D()


_HEX_STEPS: tuple[tuple[int, int], ...] = (
    (1, 0),
    (0, 1),
    (-1, 1),
    (-1, 0),
    (0, -1),
    (1, -1),
)


def _hex_norm(q: int, r: int) -> int:
    return max(abs(q), abs(r), abs(q + r))


def hex_vertices(radius: int) -> frozenset[tuple[int, int]]:
    pts: set[tuple[int, int]] = set()
    for q in range(-radius, radius + 1):
        for r in range(-radius, radius + 1):
            if _hex_norm(q, r) <= radius:
                pts.add((q, r))
    return frozenset(pts)


def triangles_at(q: int, r: int, wall: frozenset[tuple[int, int]]) -> int:
    """Count how many of the six equilateral wedges at (q, r) are filled."""
    nbs = [(q + dq, r + dr) for dq, dr in _HEX_STEPS]
    k = 0
    for i in range(6):
        if nbs[i] in wall and nbs[(i + 1) % 6] in wall:
            k += 1
    return k


def hex_wall_deficit_units(radius: int) -> int:
    """Sum of (6 - k_v) over a hexagonal disk. Interior k=6 contributes 0."""
    if radius < 0:
        raise ValueError("radius")
    wall = hex_vertices(radius)
    return sum(6 - triangles_at(q, r, wall) for q, r in wall)


def hex_wall_deficit_radians(radius: int) -> float:
    return hex_wall_deficit_units(radius) * (PI / 3.0)


def hex_wall_report(max_r: int = 8) -> dict[str, Any]:
    rows = []
    for r in range(max_r + 1):
        units = hex_wall_deficit_units(r)
        rad = hex_wall_deficit_radians(r)
        rows.append(
            {
                "R": r,
                "deficit_units": units,
                "deficit_radians": rad,
                "per_R": rad / r if r else None,
                "over_two_pi": rad / (2.0 * PI),
            }
        )
    return {
        "rows": rows,
        "units_formula": "6+18R",
        "per_R_limit": 6.0 * PI,
        "gauss_bonnet_disk_constant": 2.0 * PI,
        "diverges": True,
        "interior_k6_deficit": 0,
    }


def transform_248_to_137() -> dict[str, Any]:
    raw = eight_pi_cubed()
    half = four_pi_cubed()
    triangle = PI**2 + PI
    out = half + triangle
    return {
        "two_pi_cubed": raw,
        "remembered_as": 245,
        "half": half,
        "triangle_pi_sq_plus_pi": triangle,
        "alpha_inv_poly": out,
        "qed_alpha_inv": QED_ALPHA_INV,
        "qed_alpha_inv_source": QED_ALPHA_INV_SOURCE,
        "poly_minus_qed": out - QED_ALPHA_INV,
        "old_4pi_over_D": alpha_inv_4pi_over_D(),
        "is_qed_theorem": False,
        "formula_selected_post_hoc": True,
        "wall_selects_formula": False,
    }


def observer_series_D_over_n_nplus1(n_max: int = 200) -> dict[str, Any]:
    """g_n = D / (n(n+1)), sums to D, not alpha."""
    d = three_cycle_D()
    partial = 0.0
    for n in range(1, n_max + 1):
        partial += d / (n * (n + 1))
    return {
        "partial": partial,
        "limit_D": d,
        "equals_alpha": False,
    }


def w_obstruction_removal(n: int) -> float:
    """Telescoping weight from the declared capacity ansatz c_n = 1/n."""
    if n < 1:
        raise ValueError("n")
    return 1.0 / (n * (n + 1))


def l1_unity(n_max: int = 10_000) -> dict[str, Any]:
    """Sum declared telescoping weights against 1/n^2 baseline."""
    s_l1 = 0.0
    s_born = 0.0
    for n in range(1, n_max + 1):
        s_l1 += w_obstruction_removal(n)
        s_born += 1.0 / (n * n)
    d = three_cycle_D()
    return {
        "sum_w_l1": s_l1,
        "sum_w_l1_limit": 1.0,
        "sum_born_1_over_n2": s_born,
        "sum_born_limit": PI**2 / 6.0,
        "leak_after_l1_unity": d * 1.0,
        "leak_after_born": d * (PI**2 / 6.0),
        "alpha_inv_if_4pi_on_l1": (4.0 * PI) / d,
        "c_lr": 1,
        "is_qed": False,
        "capacity_ansatz": "1/n",
        "capacity_ansatz_derived": False,
        "born_rule_derived": False,
    }


def rhombus_wall(n: int) -> Result[dict[str, object], DomainError]:
    """Compute exact Gauss-Bonnet intrinsic vs boundary turning deficits on n x n rhombus."""
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        return Err(
            DomainError("INVALID_RHOMBUS_SIZE", f"n must be integer >= 1, got {n!r}"),
            refusal=True,
        )
    faces = []
    for i in range(n):
        for j in range(n):
            a, b, c, d = (i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)
            faces.extend([(a, b, c), (b, d, c)])
    edge_uses = Counter(
        (min(e[0], e[1]), max(e[0], e[1])) for f in faces for e in combinations(f, 2)
    )
    incidence = Counter(v for f in faces for v in f)
    boundary = {v for e, uses in edge_uses.items() if uses == 1 for v in e}
    interior = set(incidence) - boundary
    intrinsic = {v: Fraction(2) - Fraction(incidence[v], 3) for v in interior}
    turning = {v: Fraction(1) - Fraction(incidence[v], 3) for v in boundary}
    naive_all = sum((Fraction(2) - Fraction(k, 3) for k in incidence.values()), Fraction(0))
    correct = sum(intrinsic.values(), Fraction(0)) + sum(turning.values(), Fraction(0))
    chi = len(incidence) - len(edge_uses) + len(faces)
    if chi != 1 or any(x != 0 for x in intrinsic.values()) or correct != 2 * chi:
        raise RuntimeError("Rhombus wall Gauss-Bonnet invariant mismatch")
    return Ok(
        {
            "n": n,
            "vertices": len(incidence),
            "edges": len(edge_uses),
            "faces": len(faces),
            "boundary_vertices": len(boundary),
            "euler_characteristic": chi,
            "intrinsic_deficit_over_pi": str(sum(intrinsic.values(), Fraction(0))),
            "correct_total_with_boundary_over_pi": str(correct),
            "naive_2pi_at_every_vertex_total_over_pi": str(naive_all),
            "spurious_boundary_total_over_pi": str(naive_all - correct),
            "authority_effect": "None",
        }
    )


def refinement_diagnostic() -> dict[str, object]:
    """Verify area-weighted hinge splitting keeps total invariant vs unweighted doubling."""
    deficit_in_pi = Fraction(1, 3)
    area = Fraction(1)
    split_areas = [Fraction(1, 4), Fraction(3, 4)]
    unweighted_before = abs(deficit_in_pi)
    unweighted_after = sum((abs(deficit_in_pi) for _ in split_areas), Fraction(0))
    weighted_before = area * abs(deficit_in_pi)
    weighted_after = sum((a * abs(deficit_in_pi) for a in split_areas), Fraction(0))
    if weighted_after != weighted_before or unweighted_after != 2 * unweighted_before:
        raise RuntimeError("Hinge refinement invariant mismatch")
    return {
        "type": "algebraic_hinge_partition_fixture_not_full_retriangulation",
        "deficit_over_pi": str(deficit_in_pi),
        "hinge_areas_before_after": [[str(area)], [str(a) for a in split_areas]],
        "unweighted_before_after_over_pi": [str(unweighted_before), str(unweighted_after)],
        "area_weighted_before_after_over_pi": [str(weighted_before), str(weighted_after)],
        "authority_effect": "None",
    }


def phase_closure_counterexample() -> dict[str, object]:
    """Demonstrate fixed phase closure sum(q)*theta/(2*pi) in Z does not imply sum(q)=0."""
    charges = [1, 1, 1]
    theta_over_2pi = Fraction(1, 3)
    total_charge = sum(charges)
    phase_turns = theta_over_2pi * total_charge
    if phase_turns.denominator != 1 or total_charge == 0:
        raise RuntimeError("Phase closure counterexample invariant failed")
    return {
        "charges": charges,
        "theta_over_2pi": str(theta_over_2pi),
        "product_phase_turns": str(phase_turns),
        "product_of_phases": 1,
        "sum_charges": total_charge,
        "verdict": "fixed_theta_closure_does_not_imply_zero_total_charge",
        "repair": (
            "require closure for every theta in an interval, "
            "or use an appropriate injectivity assumption"
        ),
        "authority_effect": "None",
    }


__all__ = [
    "PI",
    "QED_ALPHA_INV",
    "QED_ALPHA_INV_SOURCE",
    "alpha_inv_4pi_over_D",
    "alpha_inv_pi_poly",
    "deficit_units",
    "eight_pi_cubed",
    "four_pi_cubed",
    "hex_vertices",
    "hex_wall_deficit_radians",
    "hex_wall_deficit_units",
    "hex_wall_report",
    "l1_unity",
    "observer_series_D_over_n_nplus1",
    "phase_closure_counterexample",
    "refinement_diagnostic",
    "rhombus_wall",
    "three_cycle_D",
    "transform_248_to_137",
    "triangles_at",
    "w_obstruction_removal",
]
