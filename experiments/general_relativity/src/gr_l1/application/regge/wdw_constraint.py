"""Discrete Wheeler-DeWitt and hypersurface diffeomorphism constraint cochains.

AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

from gr_l1.application.solvers.dual_witness import DualCertifiedL1Solver
from gr_l1.domain.geometry.complex import SimplicialComplex
from gr_l1.domain.geometry.simplex import (
    regular_simplex_dihedral_angle,
    tetrahedron_dihedral_angle,
)


@dataclass
class CauchySlice3D:
    """A 3D spatial Cauchy slice with simplicial triangulation and canonical data."""

    complex_: SimplicialComplex
    edge_lengths: Dict[Tuple[int, int], float]
    conjugate_momenta: Dict[Tuple[int, int], float] = field(default_factory=dict)
    vertex_coords: Optional[Dict[int, np.ndarray]] = None

    def __post_init__(self) -> None:
        for edge in self.complex_.cells.get(1, []):
            can_e = (min(edge[0], edge[1]), max(edge[0], edge[1]))
            if can_e not in self.conjugate_momenta:
                self.conjugate_momenta[can_e] = 0.0

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CauchySlice3D):
            return False
        if (
            self.complex_ != other.complex_
            or self.edge_lengths != other.edge_lengths
            or self.conjugate_momenta != other.conjugate_momenta
        ):
            return False
        if self.vertex_coords is None or other.vertex_coords is None:
            return self.vertex_coords is other.vertex_coords
        if set(self.vertex_coords.keys()) != set(other.vertex_coords.keys()):
            return False
        return all(
            np.array_equal(self.vertex_coords[k], other.vertex_coords[k])
            for k in self.vertex_coords
        )


def compute_discrete_scalar_curvature(
    vertex_idx: int,
    incident_edges: List[Tuple[int, int]],
    edge_lengths: Dict[Tuple[int, int], float],
    deficit_angles: Dict[Tuple[int, int], float],
    dual_volume: float = 1.0,
    require_complete_data: bool = True,
) -> float:
    """Compute discrete scalar Ricci curvature R(v) = (2/V_v) sum_{e in star(v)} eps_e l_e."""
    if dual_volume <= 1e-14:
        raise ValueError("Dual cell volume must be positive")

    curv_sum = 0.0
    for e in incident_edges:
        can_e = (min(e[0], e[1]), max(e[0], e[1]))
        if require_complete_data:
            if can_e not in deficit_angles:
                raise KeyError(f"Missing edge {can_e} in deficit_angles dictionary")
            if can_e not in edge_lengths:
                raise KeyError(f"Missing edge {can_e} in edge_lengths dictionary")
            eps = deficit_angles[can_e]
            length = edge_lengths[can_e]
        else:
            eps = deficit_angles.get(can_e, 0.0)
            length = edge_lengths.get(can_e, 1.0)
        curv_sum += eps * length

    return float((2.0 / dual_volume) * curv_sum)


@dataclass
class DiscreteWDWConstraintSystem:
    """Discrete Wheeler-DeWitt Hamiltonian and momentum constraint cochain system."""

    slice_: CauchySlice3D
    deficit_angles: Dict[Tuple[int, int], float]

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DiscreteWDWConstraintSystem):
            return False
        return (self.slice_, self.deficit_angles) == (other.slice_, other.deficit_angles)

    def build_momentum_constraint_cochain(self) -> np.ndarray:
        """Assemble spatial diffeomorphism / momentum constraint 1-cochain in C^1."""
        edges = self.slice_.complex_.cells.get(1, [])
        cochain = np.zeros(len(edges), dtype=float)
        for idx, e in enumerate(edges):
            can_e = (min(e[0], e[1]), max(e[0], e[1]))
            cochain[idx] = self.slice_.conjugate_momenta.get(can_e, 0.0)
        return cochain

    def build_hamiltonian_constraint_cochain(self) -> np.ndarray:
        """Assemble discrete Wheeler-DeWitt scalar constraint 0-cochain H_perp in C^0."""
        vertices = self.slice_.complex_.cells.get(0, [])
        cochain = np.zeros(len(vertices), dtype=float)

        for idx, v_tuple in enumerate(vertices):
            v = v_tuple[0]
            incident = [
                (e[0], e[1])
                for e in self.slice_.complex_.cells.get(1, [])
                if v in e
            ]
            r_v = compute_discrete_scalar_curvature(
                v, incident, self.slice_.edge_lengths, self.deficit_angles
            )
            kinetic = sum(
                self.slice_.conjugate_momenta.get((min(e[0], e[1]), max(e[0], e[1])), 0.0) ** 2
                for e in incident
            )
            cochain[idx] = kinetic - r_v

        return cochain

    def build_total_constraint_cochain(self) -> np.ndarray:
        """Assemble combined constraint cochain diff + d_0 @ h_perp in C^1(Sigma)."""
        d0 = self.slice_.complex_.coboundary_matrix(0)
        h_perp = self.build_hamiltonian_constraint_cochain()
        diff = self.build_momentum_constraint_cochain()
        return np.asarray(diff + d0 @ h_perp, dtype=float)

    def build_joint_constraint_system(self) -> Tuple[np.ndarray, np.ndarray, float]:
        """Assemble joint constraint system in direct-sum space C^1(Sigma) (+) C^0(Sigma)."""
        d0 = self.slice_.complex_.coboundary_matrix(0)
        diff = self.build_momentum_constraint_cochain()
        h_perp = self.build_hamiltonian_constraint_cochain()

        _, n_verts = d0.shape
        omega_joint = np.concatenate([diff, h_perp])
        d0_joint = np.vstack([d0, np.zeros((len(h_perp), n_verts), dtype=float)])
        h_norm = float(np.sum(np.abs(h_perp)))
        return omega_joint, d0_joint, h_norm


def build_hamiltonian_scalar_constraint(
    vertices: Sequence[int],
    edges: Sequence[Tuple[int, int]],
    tetrahedra: Sequence[Tuple[int, int, int, int]],
    edge_lengths: Dict[Tuple[int, int], float],
    conjugate_momenta: Dict[Tuple[int, int], float],
    dual_vertex_volume: float = 1.0,
) -> Dict[int, float]:
    """Compute discrete Hamiltonian scalar constraint at each vertex on a 3-manifold."""
    edge_lens_arr = [
        edge_lengths.get((min(e[0], e[1]), max(e[0], e[1])), 1.0) for e in edges
    ]
    is_regular = len(edge_lens_arr) > 0 and np.allclose(
        edge_lens_arr, edge_lens_arr[0], atol=1e-12
    )

    edge_dihedrals: Dict[Tuple[int, int], List[float]] = {
        (min(e[0], e[1]), max(e[0], e[1])): [] for e in edges
    }
    theta_reg = regular_simplex_dihedral_angle(3)

    for tet in tetrahedra:
        tet_sq = {}
        for u, w in itertools.combinations(tet, 2):
            can_e = (min(u, w), max(u, w))
            tet_sq[can_e] = edge_lengths[can_e] ** 2

        v_to_local = {v: i for i, v in enumerate(tet)}
        local_sq = {
            (v_to_local[u], v_to_local[w]): tet_sq[(min(u, w), max(u, w))]
            for u, w in itertools.combinations(tet, 2)
        }

        for u, w in itertools.combinations(tet, 2):
            can_e = (min(u, w), max(u, w))
            if can_e in edge_dihedrals:
                if is_regular:
                    edge_dihedrals[can_e].append(theta_reg)
                else:
                    loc_u, loc_w = v_to_local[u], v_to_local[w]
                    loc_edge = (min(loc_u, loc_w), max(loc_u, loc_w))
                    edge_dihedrals[can_e].append(
                        tetrahedron_dihedral_angle(local_sq, loc_edge)
                    )

    deficit_angles: Dict[Tuple[int, int], float] = {}
    for e in edges:
        can_e = (min(e[0], e[1]), max(e[0], e[1]))
        dih_list = edge_dihedrals.get(can_e, [])
        deficit_angles[can_e] = 2.0 * math.pi - sum(dih_list)

    h_map: Dict[int, float] = {}
    for v in vertices:
        incident = [(min(e[0], e[1]), max(e[0], e[1])) for e in edges if v in e]
        r_v = compute_discrete_scalar_curvature(
            v, incident, edge_lengths, deficit_angles, dual_volume=dual_vertex_volume
        )
        kinetic = sum(conjugate_momenta.get(e, 0.0) ** 2 for e in incident)
        h_map[v] = kinetic - r_v

    return h_map


def build_momentum_vector_constraint(
    edges: Sequence[Tuple[int, int]],
    conjugate_momenta: Dict[Tuple[int, int], float],
) -> np.ndarray:
    """Return momentum constraint 1-cochain."""
    return np.array(
        [conjugate_momenta.get((min(e[0], e[1]), max(e[0], e[1])), 0.0) for e in edges],
        dtype=float,
    )


def build_total_constraint_cochain(
    vertices: Sequence[int],
    edges: Sequence[Tuple[int, int]],
    conjugate_momenta: Dict[Tuple[int, int], float],
    hamiltonian_cochain: Dict[int, float],
) -> Tuple[np.ndarray, np.ndarray]:
    """Assemble naive total constraint cochain omega = p + d0 H in C^1."""
    v_to_idx = {v: i for i, v in enumerate(vertices)}
    m = len(edges)
    n = len(vertices)
    d0 = np.zeros((m, n), dtype=float)
    for i, (u, w) in enumerate(edges):
        d0[i, v_to_idx[u]] = -1.0
        d0[i, v_to_idx[w]] = 1.0

    p = build_momentum_vector_constraint(edges, conjugate_momenta)
    h_vec = np.array([hamiltonian_cochain.get(v, 0.0) for v in vertices], dtype=float)
    return p + d0 @ h_vec, d0


def build_joint_constraint_system(
    vertices: Sequence[int],
    edges: Sequence[Tuple[int, int]],
    conjugate_momenta: Dict[Tuple[int, int], float],
    hamiltonian_cochain: Dict[int, float],
) -> Tuple[np.ndarray, np.ndarray, float]:
    """Assemble joint constraint system in C^1 (+) C^0: (Omega_joint, D_joint, H_norm)."""
    v_to_idx = {v: i for i, v in enumerate(vertices)}
    m = len(edges)
    n = len(vertices)
    d0 = np.zeros((m, n), dtype=float)
    for i, (u, w) in enumerate(edges):
        d0[i, v_to_idx[u]] = -1.0
        d0[i, v_to_idx[w]] = 1.0

    p = build_momentum_vector_constraint(edges, conjugate_momenta)
    h_vec = np.array([hamiltonian_cochain.get(v, 0.0) for v in vertices], dtype=float)
    omega_joint = np.concatenate([p, h_vec])
    d_joint = np.vstack([d0, np.zeros((n, n), dtype=float)])
    h_norm = float(np.sum(np.abs(h_vec)))
    return omega_joint, d_joint, h_norm


def solve_joint_wdw_constraints(
    vertices: Sequence[int],
    edges: Sequence[Tuple[int, int]],
    conjugate_momenta: Dict[Tuple[int, int], float],
    hamiltonian_cochain: Dict[int, float],
    tol: float = 1e-8,
) -> Dict[str, Any]:
    """Solve joint WDW constraints and return certified residual breakdown."""
    omega_joint, d_joint, h_norm = build_joint_constraint_system(
        vertices, edges, conjugate_momenta, hamiltonian_cochain
    )
    solver = DualCertifiedL1Solver(tol=tol)
    res = solver.solve(omega_joint, d_joint)

    check_atol = float(tol)
    alpha = getattr(res, "primal_alpha", None)
    w = getattr(res, "dual_witness", None)
    r = getattr(res, "primal_residual", None)
    gap = getattr(res, "duality_gap", None)
    div_norm = getattr(res, "dual_divergence_norm", None)

    if alpha is not None and w is not None and r is not None and gap is not None:
        alpha_arr = np.asarray(alpha, dtype=float)
        w_arr = np.asarray(w, dtype=float)
        r_arr = np.asarray(r, dtype=float)
        all_finite = (
            bool(np.all(np.isfinite(alpha_arr)))
            and bool(np.all(np.isfinite(w_arr)))
            and bool(np.all(np.isfinite(r_arr)))
            and math.isfinite(float(gap))
        )
        res_ok = all_finite and np.allclose(
            r_arr, omega_joint - d_joint @ alpha_arr, atol=check_atol, rtol=0.0
        )
        has_cols = bool(all_finite and w_arr.size and d_joint.shape[1])
        div_inf = float(np.linalg.norm(d_joint.T @ w_arr, ord=np.inf)) if has_cols else 0.0
        div_norm_ok = (
            div_norm is not None
            and math.isfinite(float(div_norm))
            and float(div_norm) <= check_atol
        )
        div_ok = all_finite and (div_norm_ok or div_inf <= check_atol)
        bounds_ok = all_finite and bool(np.all(np.abs(w_arr) <= 1.0 + check_atol))
        gap_ok = all_finite and (0.0 <= float(gap) <= check_atol)
        is_certified = bool(res_ok and div_ok and bounds_ok and gap_ok)
    else:
        is_certified = bool(getattr(res, "is_certified", False))

    return {
        "joint_quotient_distance": res.primal_obj,
        "momentum_quotient_distance": res.primal_obj - h_norm,
        "hamiltonian_l1_violation": h_norm,
        "is_closed": res.is_closed,
        "is_certified": is_certified,
        "constraint_model": "diagonal_kinetic_proxy_uncoupled_h_perp",
        "authority_effect": "None",
    }


__all__ = [
    "CauchySlice3D",
    "DiscreteWDWConstraintSystem",
    "build_hamiltonian_scalar_constraint",
    "build_joint_constraint_system",
    "build_momentum_vector_constraint",
    "build_total_constraint_cochain",
    "compute_discrete_scalar_curvature",
    "solve_joint_wdw_constraints",
]
