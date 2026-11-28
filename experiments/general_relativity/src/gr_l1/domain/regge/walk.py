"""PD -> Regge walk: 0-simplex to leftovers, one admission at a time.

AuthorityEffect: None. Stdlib only.
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Any

from gr_l1.domain.regge.climb import su2_tetra_admissible
from gr_l1.domain.regge.freudenthal_bianchi import (
    compare_metric_return_reversal,
    evaluate_rational_metric_return,
    evaluate_spin2_lift_and_memory,
    exact_metric_returns,
    rational_metric_return_check,
    reverse_metric_return,
    spin_lift_order,
    spin_lift_test,
    verify_spin2_element,
    verify_spin2_lift,
)
from gr_l1.domain.regge.lorentz_norm import (
    evaluate_so3_frame_l1_dependence,
    frame_dependence_of_entrywise_l1,
)


def l1(v: tuple[int, ...]) -> int:
    return sum(abs(x) for x in v)


def d0(alpha: tuple[int, int, int]) -> tuple[int, int, int]:
    a, b, c = alpha
    return (b - a, c - b, a - c)


def phi_triangle(omega: tuple[int, int, int]) -> int:
    """Exact integer quotient residual for the oriented triangle."""
    return abs(sum(omega))


@dataclass(frozen=True)
class Rung:
    """Single walk rung recording admitted inputs, refused lifts, and payload."""

    index: int
    name: str
    simplex_dim: int
    admitted: tuple[str, ...]
    lifts_not_taken: tuple[str, ...]
    payload: Mapping[str, Any]

    def __post_init__(self) -> None:
        object.__setattr__(self, "payload", MappingProxyType(dict(self.payload)))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Rung):
            return False
        return (
            self.index == other.index
            and self.name == other.name
            and self.simplex_dim == other.simplex_dim
            and self.admitted == other.admitted
            and self.lifts_not_taken == other.lifts_not_taken
            and dict(self.payload) == dict(other.payload)
        )

    def __hash__(self) -> int:
        payload_key = tuple(sorted((k, repr(v)) for k, v in self.payload.items()))
        return hash(
            (
                self.index,
                self.name,
                self.simplex_dim,
                self.admitted,
                self.lifts_not_taken,
                payload_key,
            )
        )


@dataclass
class Walk:
    """Ordered sequence of walk rungs."""

    rungs: list[Rung] = field(default_factory=list)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Walk):
            return False
        return self.rungs == other.rungs

    def last(self) -> Rung:
        return self.rungs[-1]

    def payload(self, key: str) -> Any:
        for rung in reversed(self.rungs):
            if key in rung.payload:
                return rung.payload[key]
        raise KeyError(key)


def rung0_two_points() -> Rung:
    """0-simplex: two loci, a primitive difference, no geometry."""
    left, right = 1, -1
    delta = right - left
    return Rung(
        index=0,
        name="0-simplex: primitive difference",
        simplex_dim=0,
        admitted=("two loci", "integer values"),
        lifts_not_taken=("metric", "Hilbert space", "continuum"),
        payload={
            "left": left,
            "right": right,
            "delta": delta,
            "first_fire": l1((delta,)),
        },
    )


def rung1_edge(prev: Rung) -> Rung:
    """1-simplex: the two loci become the boundary of an edge."""
    delta = int(prev.payload["delta"])
    first_fire = int(prev.payload["first_fire"])
    omega_edge = (delta,)
    phi = l1(omega_edge)
    if phi != first_fire:
        raise ValueError(f"Edge L1 residual {phi} != first_fire {first_fire}")
    return Rung(
        index=1,
        name="1-simplex: transport and residual",
        simplex_dim=1,
        admitted=("edge", "coboundary as difference"),
        lifts_not_taken=("connection", "Lie algebra"),
        payload={
            "omega_edge": omega_edge,
            "phi_edge": phi,
            "unit": first_fire,
        },
    )


def lr_reachable(n_vertices: int, source: int, ticks: int) -> frozenset[int]:
    """Local update of radius 1: after t ticks, graph-distance <= t."""
    return frozenset(i for i in range(n_vertices) if abs(i - source) <= ticks)


def causal_speed_analogy(unit: int, holonomy: int, loop_inertia: int) -> dict[str, Any]:
    """Record assigned toy speeds and dimensionless comparisons."""
    v_lr = 1
    inertia_edge = loop_inertia // 3
    v_massive_num = unit
    v_massive_den = unit + inertia_edge
    d = 1.0 - 9.0 / (math.pi**2)
    alpha_inv_4pi = (4.0 * math.pi) / d
    return {
        "lr_speed_bound": v_lr,
        "propagation_dynamics_constructed": False,
        "assigned_massless_mode_speed": v_lr,
        "assigned_massless_mode_mass": 0,
        "assigned_inertial_mode_per_edge": inertia_edge,
        "assigned_inertial_mode_speed_num": v_massive_num,
        "assigned_inertial_mode_speed_den": v_massive_den,
        "named_inverse_coupling_lattice": 6 * v_lr,
        "named_inverse_coupling_3cycle_4pi": alpha_inv_4pi,
        "inverse_fine_structure_reference_2022": 137.035999177,
        "coupling_identification_proved": False,
        "phase_class": holonomy,
    }


def d1(omega: tuple[int, int, int]) -> int:
    """Filled face: coboundary of a 1-cochain is the sum of oriented edges."""
    return omega[0] + omega[1] + omega[2]


def face_inertia(omega: tuple[int, int, int]) -> int:
    """||d1* d1 omega||_1."""
    s = d1(omega)
    return l1((s, s, s))


def rung2_triangle(prev: Rung) -> Rung:
    """2-simplex face-attachment fixture with explicit interpretation fences."""
    unit = int(prev.payload["unit"])
    omega = (unit, 0, 0)
    phi = phi_triangle(omega)
    exact = (unit, unit, -2 * unit)
    phi_exact = phi_triangle(exact)
    deficit_k5 = 6 - 5
    holonomy = deficit_k5 % 6
    loop = (1, 1, 1)
    return Rung(
        index=2,
        name="2-simplex: face attachment and edge-loop stiffness",
        simplex_dim=2,
        admitted=("face", "d0", "d1", "2d equilateral deficit"),
        lifts_not_taken=("Hermitian SU(3)", "Higgs quartic"),
        payload={
            "omega_triangle": omega,
            "phi_triangle": phi,
            "phi_exact": phi_exact,
            "mass_gap": phi - phi_exact,
            "deficit_2d_units": deficit_k5,
            "u1_holonomy": holonomy,
            "unit": unit,
            "hollow_h1_rank": 1,
            "filled_h1_rank": 0,
            "face_attachment_increases_loop_stiffness": True,
            "physical_identifications_proved": False,
            "analogy_labels": {
                "face": "Higgs",
                "edges": ("W+", "W-", "Z"),
                "deficit_phase": "photon",
            },
            "loop_inertia_hollow": 0,
            "loop_inertia_filled": face_inertia(loop),
            "exact_inertia_filled": face_inertia(exact),
            **causal_speed_analogy(unit, holonomy, face_inertia(loop)),
        },
    )


def rung3_tetrahedron(prev: Rung) -> Rung:
    """3-simplex: SU(2) kinematics + 3d hinge deficit."""
    unit = int(prev.payload["unit"])
    spins = (2, 2, 2, 2, 2, 2)
    admissible = su2_tetra_admissible(spins)
    theta = math.acos(1.0 / 3.0)
    k_flat = 2.0 * math.pi / theta
    k = 5
    epsilon_3d = 2.0 * math.pi - k * theta
    return Rung(
        index=3,
        name="3-simplex: SU(2) and 3d deficit",
        simplex_dim=3,
        admitted=("tetrahedron", "SU(2) face triads", "regular tetra dihedral"),
        lifts_not_taken=("Ponzano-Regge continuum limit", "SU(3) Hermitian"),
        payload={
            "su2_spins": spins,
            "su2_admissible": admissible,
            "dihedral_cos": (1, 3),
            "k_flat_3d": k_flat,
            "epsilon_3d": epsilon_3d,
            "unit": unit,
        },
    )


def rung4_four_simplex(prev: Rung) -> Rung:
    """4-simplex: 4d hinge deficit."""
    unit = int(prev.payload["unit"])
    eps3 = float(prev.payload["epsilon_3d"])
    theta4 = math.acos(1.0 / 4.0)
    k_flat4 = 2.0 * math.pi / theta4
    k = 5
    epsilon_4d = 2.0 * math.pi - k * theta4
    n_under, n_flat = 5, 5
    mean_abs_eps = (n_under * abs(epsilon_4d) + n_flat * 0.0) / (n_under + n_flat)
    lambda_toy = mean_abs_eps / unit
    return Rung(
        index=4,
        name="4-simplex: 4d deficit and cosmological constant leftover",
        simplex_dim=4,
        admitted=("4-simplex", "regular 4-simplex dihedral"),
        lifts_not_taken=("Einstein equation", "continuum volume form"),
        payload={
            "epsilon_4d": epsilon_4d,
            "k_flat_4d": k_flat4,
            "lambda_toy": lambda_toy,
            "epsilon_3d_replayed": eps3,
            "unit": unit,
        },
    )


def leftovers(walk: Walk) -> dict[str, Any]:
    """Toy residuals plus non-derivational historical analogy labels."""
    unit = int(walk.payload("unit"))
    phi_tri = int(walk.payload("phi_triangle"))
    phi_exact = int(walk.payload("phi_exact"))
    holonomy = int(walk.payload("u1_holonomy"))
    lambda_toy = float(walk.payload("lambda_toy"))
    return {
        "inexact_cochain_residual_natural": phi_tri / unit,
        "inexact_cochain_residual_raw": phi_tri,
        "exact_cochain_residual": phi_exact,
        "isolated_edge_residual_natural": unit / unit,
        "isolated_edge_residual_raw": unit,
        "deficit_phase_class": holonomy,
        "mean_4d_deficit_natural": lambda_toy,
        "unit_first_fire": unit,
        "h1_rank_drop": (1, 0),
        "physical_identifications_proved": False,
        "analogy_labels": {
            "inexact_cochain": "neutrino",
            "isolated_edge": "dark matter",
            "mean_4d_deficit": "dark energy",
            "face": "Higgs",
            "edges": ("W+", "W-", "Z"),
            "deficit_phase": "photon",
        },
        "lr_speed_bound": int(walk.payload("lr_speed_bound")),
        "propagation_dynamics_constructed": bool(
            walk.payload("propagation_dynamics_constructed")
        ),
        "assigned_massless_mode_speed": int(walk.payload("assigned_massless_mode_speed")),
        "assigned_inertial_mode_speed_num": int(
            walk.payload("assigned_inertial_mode_speed_num")
        ),
        "assigned_inertial_mode_speed_den": int(
            walk.payload("assigned_inertial_mode_speed_den")
        ),
        "named_inverse_coupling_lattice": int(
            walk.payload("named_inverse_coupling_lattice")
        ),
        "named_inverse_coupling_3cycle_4pi": float(
            walk.payload("named_inverse_coupling_3cycle_4pi")
        ),
        "coupling_identification_proved": False,
        "next_lifts": (
            "Hermitian SU(3)",
            "Higgs quartic",
            "continuum Einstein",
            "MSSM superpartners",
        ),
    }


def run_walk() -> tuple[Walk, dict[str, Any]]:
    w = Walk()
    w.rungs.append(rung0_two_points())
    w.rungs.append(rung1_edge(w.last()))
    w.rungs.append(rung2_triangle(w.last()))
    w.rungs.append(rung3_tetrahedron(w.last()))
    w.rungs.append(rung4_four_simplex(w.last()))
    return w, leftovers(w)


def walk_is_consistent(w: Walk) -> bool:
    """Later rungs replay the first-fire unit. No 246, no 360."""
    unit = w.rungs[0].payload["first_fire"]
    if unit != 2:
        return False
    if w.rungs[1].payload["phi_edge"] != unit:
        return False
    if w.rungs[2].payload["unit"] != unit:
        return False
    if w.rungs[3].payload["unit"] != unit:
        return False
    if w.rungs[4].payload["unit"] != unit:
        return False
    blob = str(w)
    return not ("246" in blob or "360" in blob)


__all__ = [
    "Rung",
    "Walk",
    "causal_speed_analogy",
    "compare_metric_return_reversal",
    "d0",
    "d1",
    "evaluate_rational_metric_return",
    "evaluate_so3_frame_l1_dependence",
    "evaluate_spin2_lift_and_memory",
    "exact_metric_returns",
    "face_inertia",
    "frame_dependence_of_entrywise_l1",
    "l1",
    "leftovers",
    "lr_reachable",
    "phi_triangle",
    "rational_metric_return_check",
    "reverse_metric_return",
    "run_walk",
    "rung0_two_points",
    "rung1_edge",
    "rung2_triangle",
    "rung3_tetrahedron",
    "rung4_four_simplex",
    "spin_lift_order",
    "spin_lift_test",
    "verify_spin2_element",
    "verify_spin2_lift",
    "walk_is_consistent",
]
