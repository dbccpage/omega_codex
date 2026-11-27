"""Discrete Wheeler-DeWitt and hypersurface diffeomorphism constraint cochains.

AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
from numpy.typing import NDArray

from gr_l1.application.solvers.dual_witness import DualCertifiedL1Solver
from gr_l1.domain.geometry.complex import SimplicialComplex
from gr_l1.domain.geometry.simplex import (
    cayley_menger_volume_sq,
    regular_simplex_dihedral_angle,
    tetrahedron_dihedral_angle,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.solvers.exact_lp import (
    ExactL1Result,
    solve_exact_l1_quotient_checked,
)


def _lookup_edge_value(
    mapping: Mapping[Tuple[int, int], float],
    edge: Tuple[int, int],
    default: float = 0.0,
) -> float:
    exact = (edge[0], edge[1])
    if exact in mapping:
        return mapping[exact]
    canon = (min(edge[0], edge[1]), max(edge[0], edge[1]))
    return mapping.get(canon, default)


@dataclass
class CauchySlice3D:
    """A 3D spatial Cauchy slice with simplicial triangulation and canonical data."""

    complex_: SimplicialComplex
    edge_lengths: Dict[Tuple[int, int], float]
    conjugate_momenta: Dict[Tuple[int, int], float] = field(default_factory=dict)
    vertex_coords: Optional[Dict[int, np.ndarray]] = None

    def __post_init__(self) -> None:
        for edge in self.complex_.cells.get(1, []):
            pair = (edge[0], edge[1])
            can_e = (min(edge[0], edge[1]), max(edge[0], edge[1]))
            if pair not in self.conjugate_momenta and can_e not in self.conjugate_momenta:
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
    """Compute vertex-partitioned scalar curvature R(v) = (1/V_v) sum_{e in star(v)} eps_e l_e."""
    del vertex_idx
    if (
        isinstance(dual_volume, bool)
        or not isinstance(dual_volume, (int, float))
        or not math.isfinite(float(dual_volume))
        or float(dual_volume) <= 1e-14
    ):
        raise ValueError("Dual cell volume must be positive and finite (not bool)")

    curv_sum = 0.0
    for e in incident_edges:
        can_e = (min(e[0], e[1]), max(e[0], e[1]))
        if require_complete_data:
            if (e[0], e[1]) not in deficit_angles and can_e not in deficit_angles:
                raise KeyError(f"Missing edge {can_e} in deficit_angles dictionary")
            if (e[0], e[1]) not in edge_lengths and can_e not in edge_lengths:
                raise KeyError(f"Missing edge {can_e} in edge_lengths dictionary")
            eps = _lookup_edge_value(deficit_angles, (e[0], e[1]))
            length = _lookup_edge_value(edge_lengths, (e[0], e[1]))
        else:
            eps = _lookup_edge_value(deficit_angles, (e[0], e[1]), 0.0)
            length = _lookup_edge_value(edge_lengths, (e[0], e[1]), 1.0)
        curv_sum += eps * length

    return float((1.0 / float(dual_volume)) * curv_sum)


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
            cochain[idx] = _lookup_edge_value(self.slice_.conjugate_momenta, (e[0], e[1]), 0.0)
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
                _lookup_edge_value(self.slice_.conjugate_momenta, e, 0.0) ** 2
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
        incident = [(e[0], e[1]) for e in edges if v in e]
        r_v = compute_discrete_scalar_curvature(
            v, incident, edge_lengths, deficit_angles, dual_volume=dual_vertex_volume
        )
        kinetic = sum(_lookup_edge_value(conjugate_momenta, e, 0.0) ** 2 for e in incident)
        h_map[v] = kinetic - r_v

    return h_map


def build_momentum_vector_constraint(
    edges: Sequence[Tuple[int, int]],
    conjugate_momenta: Dict[Tuple[int, int], float],
) -> np.ndarray:
    """Return momentum constraint 1-cochain, preserving oriented edge keys."""
    return np.array(
        [_lookup_edge_value(conjugate_momenta, e, 0.0) for e in edges],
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


def _freeze_ro(arr: NDArray[np.float64]) -> NDArray[np.float64]:
    out = np.array(arr, dtype=np.float64, copy=True)
    out.setflags(write=False)
    return out


@dataclass(frozen=True, slots=True)
class DeWittSupermetricResult:
    """Indefinite ADM DeWitt supermetric on a 3D tetrahedron."""

    g_lower: NDArray[np.float64]
    g_upper: NDArray[np.float64]
    metric_det: float
    sqrt_q: float
    supermetric_contravariant: NDArray[np.float64]
    eigenvalues: NDArray[np.float64]
    signature: Tuple[int, int]
    has_conformal_negative_mode: bool
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        object.__setattr__(self, "g_lower", _freeze_ro(self.g_lower))
        object.__setattr__(self, "g_upper", _freeze_ro(self.g_upper))
        object.__setattr__(
            self, "supermetric_contravariant", _freeze_ro(self.supermetric_contravariant)
        )
        object.__setattr__(self, "eigenvalues", _freeze_ro(self.eigenvalues))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DeWittSupermetricResult):
            return False
        return (
            bool(np.array_equal(self.g_lower, other.g_lower))
            and bool(np.array_equal(self.g_upper, other.g_upper))
            and self.metric_det == other.metric_det
            and self.sqrt_q == other.sqrt_q
            and bool(
                np.array_equal(self.supermetric_contravariant, other.supermetric_contravariant)
            )
            and bool(np.array_equal(self.eigenvalues, other.eigenvalues))
            and self.signature == other.signature
            and self.has_conformal_negative_mode == other.has_conformal_negative_mode
            and self.authority_effect == other.authority_effect
        )


@dataclass(frozen=True, slots=True)
class CoupledWDWSystemResult:
    """Coupled ADM Hamiltonian + covariant momentum divergence evaluation."""

    hamiltonian_residual: NDArray[np.float64]
    momentum_divergence: NDArray[np.float64]
    coupled_action_variation: float
    dirac_bracket_residual: float
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        object.__setattr__(
            self, "hamiltonian_residual", _freeze_ro(self.hamiltonian_residual)
        )
        object.__setattr__(
            self, "momentum_divergence", _freeze_ro(self.momentum_divergence)
        )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CoupledWDWSystemResult):
            return False
        return (
            bool(np.array_equal(self.hamiltonian_residual, other.hamiltonian_residual))
            and bool(np.array_equal(self.momentum_divergence, other.momentum_divergence))
            and self.coupled_action_variation == other.coupled_action_variation
            and self.dirac_bracket_residual == other.dirac_bracket_residual
            and self.authority_effect == other.authority_effect
        )


def _validate_positive_length(raw: object, label: str) -> Result[float, DomainError]:
    if isinstance(raw, bool) or not isinstance(raw, (int, float, np.floating, np.integer)):
        return Err(
            DomainError("INVALID_EDGE_LENGTH", f"{label} must be real numeric (not bool)"),
            refusal=True,
        )
    fval = float(raw)
    if not math.isfinite(fval) or fval <= 0.0:
        return Err(
            DomainError("INVALID_EDGE_LENGTH", f"{label} must be finite > 0, got {raw!r}"),
            refusal=True,
        )
    return Ok(fval)


def compute_barycentric_dual_volumes(
    tetrahedra: Sequence[Tuple[int, int, int, int]],
    edge_lengths: Mapping[Tuple[int, int], float],
    *,
    vol_tol: float = 1e-12,
) -> Result[Dict[int, float], DomainError]:
    """Compute barycentric dual vertex volumes V_v = (1/4) sum_{tau containing v} V_tau."""
    if not tetrahedra:
        return Err(DomainError("EMPTY_COMPLEX", "tetrahedra must be non-empty"), refusal=True)
    dual_vols: Dict[int, float] = {}
    for tet in tetrahedra:
        if len(tet) != 4 or len(set(tet)) != 4:
            return Err(
                DomainError("INVALID_TETRAHEDRON", f"Expected 4 distinct vertices, got {tet}"),
                refusal=True,
            )
        sq_mat = np.zeros((4, 4), dtype=np.float64)
        for i in range(4):
            for j in range(i + 1, 4):
                edge = (tet[i], tet[j])
                val_res = _validate_positive_length(
                    _lookup_edge_value(edge_lengths, edge, -1.0), f"edge {edge}"
                )
                if isinstance(val_res, Err):
                    return val_res
                sq = val_res.value * val_res.value
                sq_mat[i, j] = sq
                sq_mat[j, i] = sq
        try:
            vol_sq = cayley_menger_volume_sq(sq_mat)
        except ValueError as exc:
            return Err(DomainError("DEGENERATE_SIMPLEX", str(exc)), refusal=True)
        if not math.isfinite(vol_sq) or vol_sq <= vol_tol:
            return Err(
                DomainError("DEGENERATE_SIMPLEX", f"Tetrahedron {tet} has V^2={vol_sq:.3e}"),
                refusal=True,
            )
        quarter_vol = 0.25 * math.sqrt(vol_sq)
        for v in tet:
            dual_vols[v] = dual_vols.get(v, 0.0) + quarter_vol
    return Ok(dual_vols)


_SYM_BASIS: tuple[NDArray[np.float64], ...] = tuple(
    np.array(m, dtype=np.float64)
    for m in (
        [[1.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]],
        [[0.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 0.0]],
        [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 1.0]],
        [[0.0, math.sqrt(0.5), 0.0], [math.sqrt(0.5), 0.0, 0.0], [0.0, 0.0, 0.0]],
        [[0.0, 0.0, math.sqrt(0.5)], [0.0, 0.0, 0.0], [math.sqrt(0.5), 0.0, 0.0]],
        [[0.0, 0.0, 0.0], [0.0, 0.0, math.sqrt(0.5)], [0.0, math.sqrt(0.5), 0.0]],
    )
)


def _build_3metric_tetrahedron(
    edge_lengths: Mapping[Tuple[int, int], float],
    vertices: Sequence[int],
) -> Result[NDArray[np.float64], DomainError]:
    if len(vertices) != 4 or len(set(vertices)) != 4:
        return Err(
            DomainError("INVALID_TETRAHEDRON", "vertices must have 4 distinct indices"),
            refusal=True,
        )
    v0 = vertices[0]
    g_lower = np.zeros((3, 3), dtype=np.float64)
    for a in range(3):
        la_res = _validate_positive_length(
            _lookup_edge_value(edge_lengths, (v0, vertices[a + 1]), -1.0),
            f"({v0},{vertices[a + 1]})",
        )
        if isinstance(la_res, Err):
            return la_res
        for b in range(a, 3):
            lb_res = _validate_positive_length(
                _lookup_edge_value(edge_lengths, (v0, vertices[b + 1]), -1.0),
                f"({v0},{vertices[b + 1]})",
            )
            if isinstance(lb_res, Err):
                return lb_res
            lab = 0.0
            if a != b:
                lab_res = _validate_positive_length(
                    _lookup_edge_value(edge_lengths, (vertices[a + 1], vertices[b + 1]), -1.0),
                    f"({vertices[a + 1]},{vertices[b + 1]})",
                )
                if isinstance(lab_res, Err):
                    return lab_res
                lab = lab_res.value
            val = 0.5 * (la_res.value ** 2 + lb_res.value ** 2 - lab ** 2)
            g_lower[a, b] = val
            g_lower[b, a] = val
    return Ok(g_lower)


def dewitt_supermetric_tetrahedron(
    edge_lengths: Mapping[Tuple[int, int], float],
    vertices: Sequence[int] = (0, 1, 2, 3),
) -> Result[DeWittSupermetricResult, DomainError]:
    """Construct the indefinite (1, 5) 3D ADM DeWitt supermetric G^{ijkl}/sqrt(q)."""
    g_res = _build_3metric_tetrahedron(edge_lengths, vertices)
    if isinstance(g_res, Err):
        return g_res
    g_lower = g_res.value

    eigs_q = np.linalg.eigvalsh(g_lower)
    det_q = float(np.linalg.det(g_lower))
    if np.any(eigs_q <= 1e-12) or det_q <= 1e-12:
        return Err(
            DomainError("DEGENERATE_METRIC", f"3-metric is not SPD (det={det_q:.3e})"),
            refusal=True,
        )
    sqrt_q = math.sqrt(det_q)
    g_upper = np.asarray(np.linalg.inv(g_lower), dtype=np.float64)

    g_super = np.zeros((6, 6), dtype=np.float64)
    for alpha, e_a in enumerate(_SYM_BASIS):
        q_ea = g_lower @ e_a @ g_lower
        tr_ea = float(np.trace(g_lower @ e_a))
        for beta, e_b in enumerate(_SYM_BASIS):
            tr_eb = float(np.trace(g_lower @ e_b))
            frob = float(np.sum(q_ea * e_b))
            g_super[alpha, beta] = (frob - 0.5 * tr_ea * tr_eb) / sqrt_q

    sup_eigs = np.asarray(np.linalg.eigvalsh(g_super), dtype=np.float64)
    n_neg = int(np.sum(sup_eigs < -1e-12))
    n_pos = int(np.sum(sup_eigs > 1e-12))
    return Ok(
        DeWittSupermetricResult(
            g_lower=g_lower,
            g_upper=g_upper,
            metric_det=det_q,
            sqrt_q=sqrt_q,
            supermetric_contravariant=g_super,
            eigenvalues=sup_eigs,
            signature=(n_neg, n_pos),
            has_conformal_negative_mode=(n_neg == 1 and n_pos == 5),
        )
    )


def _accumulate_tet_divergence(
    tet: Tuple[int, ...],
    edge_lengths: Mapping[Tuple[int, int], float],
    pi_arr: NDArray[np.float64],
    vols: Mapping[int, float],
    v_to_idx: Mapping[int, int],
    div_vec: NDArray[np.float64],
) -> None:
    for a, va in enumerate(tet):
        local_flux = np.zeros(3, dtype=np.float64)
        for b, vb in enumerate(tet):
            if a == b:
                continue
            length = _lookup_edge_value(edge_lengths, (va, vb), 1.0)
            dir_vec = np.zeros(3, dtype=np.float64)
            dir_vec[(b - a) % 3] = 1.0 / length
            local_flux += pi_arr @ dir_vec
        div_vec[v_to_idx[va]] += local_flux / vols[va]


def compute_covariant_momentum_divergence(
    complex_: SimplicialComplex,
    edge_lengths: Mapping[Tuple[int, int], float],
    tensor_momenta: Mapping[Tuple[int, ...], NDArray[np.float64]],
    dual_volumes: Mapping[int, float] | None = None,
) -> Result[NDArray[np.float64], DomainError]:
    """Compute discrete covariant divergence (D_j pi^j_i)_v over 3-simplices."""
    tets = complex_.cells.get(3, [])
    verts = [v[0] for v in complex_.cells.get(0, [])]
    if not tets or not verts:
        return Err(DomainError("EMPTY_COMPLEX", "Need 0-vertices and 3-simplices"), refusal=True)

    if dual_volumes is None:
        dv_res = compute_barycentric_dual_volumes(
            [(t[0], t[1], t[2], t[3]) for t in tets], edge_lengths
        )
        if isinstance(dv_res, Err):
            return dv_res
        vols = dv_res.value
    else:
        vols = dict(dual_volumes)

    v_to_idx = {v: idx for idx, v in enumerate(verts)}
    div_vec = np.zeros((len(verts), 3), dtype=np.float64)
    for tet in tets:
        can_tet = tuple(sorted(tet))
        pi_t = tensor_momenta.get(can_tet, tensor_momenta.get(tet))
        if pi_t is None:
            return Err(
                DomainError("MISSING_MOMENTUM", f"Missing tensor momentum for {can_tet}"),
                refusal=True,
            )
        pi_arr = np.asarray(pi_t, dtype=np.float64)
        if pi_arr.shape != (3, 3) or not np.all(np.isfinite(pi_arr)):
            return Err(
                DomainError("INVALID_MOMENTUM", f"Momentum for {can_tet} must be finite 3x3"),
                refusal=True,
            )
        dm_res = dewitt_supermetric_tetrahedron(edge_lengths, tet)
        if isinstance(dm_res, Err):
            return dm_res
        _accumulate_tet_divergence(tet, edge_lengths, pi_arr, vols, v_to_idx, div_vec)
    return Ok(np.asarray(np.linalg.norm(div_vec, axis=1), dtype=np.float64))


def evaluate_dirac_bracket_residual(
    lapse_a: Mapping[int, float],
    lapse_b: Mapping[int, float],
    edge_lengths: Mapping[Tuple[int, int], float],
    edges: Sequence[Tuple[int, int]],
    hamiltonian_residuals: Mapping[int, float],
) -> Result[float, DomainError]:
    """Evaluate discrete ADM hypersurface-deformation bracket consistency residual."""
    if not edges:
        return Err(DomainError("EMPTY_EDGES", "edges must be non-empty"), refusal=True)
    bracket_sum = 0.0
    for u, v in edges:
        l_res = _validate_positive_length(_lookup_edge_value(edge_lengths, (u, v), -1.0), "edge")
        if isinstance(l_res, Err):
            return l_res
        na_u, na_v = float(lapse_a.get(u, 0.0)), float(lapse_a.get(v, 0.0))
        nb_u, nb_v = float(lapse_b.get(u, 0.0)), float(lapse_b.get(v, 0.0))
        if not all(math.isfinite(x) for x in (na_u, na_v, nb_u, nb_v)):
            return Err(DomainError("NON_FINITE_LAPSE", "Lapse values must be finite"), refusal=True)
        # Antisymmetric discrete bracket smear (N1 d N2 - N2 d N1) / l_uv
        smear = (na_u * (nb_v - nb_u) - nb_u * (na_v - na_u)) / l_res.value
        h_diff = float(hamiltonian_residuals.get(v, 0.0)) - float(hamiltonian_residuals.get(u, 0.0))
        bracket_sum += abs(smear * h_diff)
    return Ok(float(bracket_sum))


def evaluate_coupled_wdw_system(
    complex_: SimplicialComplex,
    edge_lengths: Mapping[Tuple[int, int], float],
    tensor_momenta: Mapping[Tuple[int, ...], NDArray[np.float64]],
    deficit_angles: Mapping[Tuple[int, int], float],
    lapse: Mapping[int, float] | None = None,
    shift_norm: Mapping[int, float] | None = None,
) -> Result[CoupledWDWSystemResult, DomainError]:
    """Evaluate coupled ADM scalar H_perp (with DeWitt kinetic term) and momentum divergence."""
    tets = complex_.cells.get(3, [])
    verts = [v[0] for v in complex_.cells.get(0, [])]
    edges = [(e[0], e[1]) for e in complex_.cells.get(1, [])]
    dv_res = compute_barycentric_dual_volumes(
        [(t[0], t[1], t[2], t[3]) for t in tets], edge_lengths
    )
    if isinstance(dv_res, Err):
        return dv_res
    dual_vols = dv_res.value

    div_res = compute_covariant_momentum_divergence(
        complex_, edge_lengths, tensor_momenta, dual_volumes=dual_vols
    )
    if isinstance(div_res, Err):
        return div_res

    h_vec = np.zeros(len(verts), dtype=np.float64)
    kinetic_v: Dict[int, float] = {v: 0.0 for v in verts}
    for tet in tets:
        dm_res = dewitt_supermetric_tetrahedron(edge_lengths, tet)
        if isinstance(dm_res, Err):
            return dm_res
        can_tet = tuple(sorted(tet))
        pi_arr = np.asarray(tensor_momenta.get(can_tet, tensor_momenta.get(tet)), dtype=np.float64)
        pi_q = dm_res.value.g_lower @ pi_arr
        kin_tet = float(np.sum(pi_q * pi_q.T) - 0.5 * (np.trace(pi_q) ** 2)) / dm_res.value.sqrt_q
        for v in tet:
            kinetic_v[v] += 0.25 * kin_tet

    h_map: Dict[int, float] = {}
    for idx, v in enumerate(verts):
        inc = [e for e in edges if v in e]
        r_v = compute_discrete_scalar_curvature(
            v, inc, dict(edge_lengths), dict(deficit_angles), dual_volume=dual_vols[v]
        )
        h_val = kinetic_v[v] - r_v
        h_vec[idx] = h_val
        h_map[v] = h_val

    n_map = lapse if lapse is not None else {v: 1.0 for v in verts}
    s_map = shift_norm if shift_norm is not None else {v: 0.0 for v in verts}
    coupled_var = float(
        sum(float(n_map.get(v, 1.0)) * h_map[v] for v in verts)
        + sum(float(s_map.get(v, 0.0)) * float(div_res.value[idx]) for idx, v in enumerate(verts))
    )
    dirac_res = evaluate_dirac_bracket_residual(
        n_map, {v: float(n_map.get(v, 1.0)) * 0.5 for v in verts}, edge_lengths, edges, h_map
    )
    if isinstance(dirac_res, Err):
        return dirac_res

    return Ok(
        CoupledWDWSystemResult(
            hamiltonian_residual=h_vec,
            momentum_divergence=div_res.value,
            coupled_action_variation=coupled_var,
            dirac_bracket_residual=dirac_res.value,
        )
    )


def solve_exact_wdw_quotient_checked(
    omega_joint_q: Sequence[Fraction | int],
    d_joint_q: Sequence[Sequence[Fraction | int]],
) -> Result[ExactL1Result, DomainError]:
    """Solve joint rational WDW constraint quotient via exact_lp (fail-closed)."""
    return solve_exact_l1_quotient_checked(omega_joint_q, d_joint_q)


__all__ = [
    "CauchySlice3D",
    "CoupledWDWSystemResult",
    "DeWittSupermetricResult",
    "DiscreteWDWConstraintSystem",
    "build_hamiltonian_scalar_constraint",
    "build_joint_constraint_system",
    "build_momentum_vector_constraint",
    "build_total_constraint_cochain",
    "compute_barycentric_dual_volumes",
    "compute_covariant_momentum_divergence",
    "compute_discrete_scalar_curvature",
    "dewitt_supermetric_tetrahedron",
    "evaluate_coupled_wdw_system",
    "evaluate_dirac_bracket_residual",
    "solve_exact_wdw_quotient_checked",
    "solve_joint_wdw_constraints",
]
