"""Regge Calculus Component Module (GR-002 / PO-012).

2D, 3D, and 4D Regge-Barbero-Immirzi Action Minimization and Curvature Deficits.
AuthorityEffect: None.
"""

from __future__ import annotations

import math
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from typing import Any, Dict, List, Literal, Optional

import numpy as np
from numpy.typing import NDArray
from scipy.optimize import linprog

from gr_l1.domain.geometry.complex import SimplicialComplex
from gr_l1.domain.geometry.simplex import (
    cayley_menger_volume_sq,
    compute_simplex_dihedral_angles,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.solvers.exact_lp import solve_exact_l1_quotient_checked
from gr_l1.domain.solvers.nonlinear_certificate import (
    NonlinearLowerBoundCertificate,
    evaluate_conditional_lower_bound,
)


def _freeze_array(arr: NDArray[np.float64]) -> NDArray[np.float64]:
    frozen = np.array(arr, dtype=np.float64, copy=True)
    frozen.setflags(write=False)
    return frozen


@dataclass(frozen=True, slots=True)
class ReggeGeometryEvaluation:
    """Immutable geometry, dihedral deficit, and Regge action evaluation."""

    dimension: int
    regge_action: float
    hinge_deficits: dict[tuple[int, ...], float]
    hinge_measures: dict[tuple[int, ...], float]
    min_normalized_volume_sq: float
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ReggeGeometryEvaluation):
            return False
        return (
            self.dimension,
            self.regge_action,
            self.hinge_deficits,
            self.hinge_measures,
            self.min_normalized_volume_sq,
            self.authority_effect,
        ) == (
            other.dimension,
            other.regge_action,
            other.hinge_deficits,
            other.hinge_measures,
            other.min_normalized_volume_sq,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class ReggeEquationEvaluation:
    """Immutable evaluation of Regge action residuals E_e = dS_R / dl_e."""

    dimension: int
    regge_action: float
    varied_edges: tuple[tuple[int, int], ...]
    residual: NDArray[np.float64]
    residual_l1: float
    hinge_deficits: dict[tuple[int, ...], float]
    hinge_measures: dict[tuple[int, ...], float]
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        object.__setattr__(self, "residual", _freeze_array(self.residual))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ReggeEquationEvaluation):
            return False
        return (
            self.dimension == other.dimension
            and self.regge_action == other.regge_action
            and self.varied_edges == other.varied_edges
            and bool(np.array_equal(self.residual, other.residual))
            and self.residual_l1 == other.residual_l1
            and self.hinge_deficits == other.hinge_deficits
            and self.hinge_measures == other.hinge_measures
            and self.authority_effect == other.authority_effect
        )


@dataclass(frozen=True, slots=True)
class ReggeL1StepResult:
    """Immutable result of a ball-constrained linearized L1 Regge update step."""

    dimension: int
    initial_residual: NDArray[np.float64]
    initial_residual_l1: float
    proposed_residual: NDArray[np.float64]
    proposed_residual_l1: float
    linearized_residual_l1: float
    dual_lower_bound: float
    duality_gap: float
    is_lp_certified: bool
    proposed_metric_admissible: bool
    nonlinear_improved: bool
    z_step: NDArray[np.float64]
    dual_witness: NDArray[np.float64]
    nonlinear_remainder: NDArray[np.float64]
    proposed_lengths: dict[tuple[int, int], float]
    lower_bound_certificate: NonlinearLowerBoundCertificate | None = None
    certificate_arithmetic_basis: str = "float64_linearization_converted_to_fraction"
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        object.__setattr__(self, "initial_residual", _freeze_array(self.initial_residual))
        object.__setattr__(self, "proposed_residual", _freeze_array(self.proposed_residual))
        object.__setattr__(self, "z_step", _freeze_array(self.z_step))
        object.__setattr__(self, "dual_witness", _freeze_array(self.dual_witness))
        object.__setattr__(self, "nonlinear_remainder", _freeze_array(self.nonlinear_remainder))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ReggeL1StepResult):
            return False
        return (
            self.dimension == other.dimension
            and bool(np.array_equal(self.initial_residual, other.initial_residual))
            and self.initial_residual_l1 == other.initial_residual_l1
            and bool(np.array_equal(self.proposed_residual, other.proposed_residual))
            and self.proposed_residual_l1 == other.proposed_residual_l1
            and self.linearized_residual_l1 == other.linearized_residual_l1
            and self.dual_lower_bound == other.dual_lower_bound
            and self.duality_gap == other.duality_gap
            and self.is_lp_certified == other.is_lp_certified
            and self.proposed_metric_admissible == other.proposed_metric_admissible
            and self.nonlinear_improved == other.nonlinear_improved
            and bool(np.array_equal(self.z_step, other.z_step))
            and bool(np.array_equal(self.dual_witness, other.dual_witness))
            and bool(np.array_equal(self.nonlinear_remainder, other.nonlinear_remainder))
            and self.proposed_lengths == other.proposed_lengths
            and self.lower_bound_certificate == other.lower_bound_certificate
            and self.certificate_arithmetic_basis == other.certificate_arithmetic_basis
            and self.authority_effect == other.authority_effect
        )


@dataclass(frozen=True, slots=True)
class ExternalBarberoImmirzi:
    """Externally supplied positive Barbero-Immirzi parameter with explicit source."""

    value: float
    source: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ExternalBarberoImmirzi):
            return False
        return (self.value, self.source) == (other.value, other.source)


@dataclass(frozen=True, slots=True)
class SineAnsatzDiagnostic:
    """Optional externally parameterized 4D sine-deficit diagnostic (not derived here)."""

    parameter: ExternalBarberoImmirzi
    correction: float
    trial_sum: float
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SineAnsatzDiagnostic):
            return False
        return (
            self.parameter,
            self.correction,
            self.trial_sum,
            self.authority_effect,
        ) == (
            other.parameter,
            other.correction,
            other.trial_sum,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class Fixed3DValencyEvaluation:
    """Zero-DOF evaluation of a fixed regular-tetrahedron 3D valency table."""

    hinge_valencies: tuple[int, ...]
    hinge_lengths: tuple[float, ...]
    dihedral_angle_rad: float
    flat_hinge_valency: float
    deficit_angles_rad: tuple[float, ...]
    signed_deficit_sum: float
    weighted_abs_deficit: float
    optimization_dof: int = 0
    is_optimization: bool = False
    model_scope: str = "fixed_valency_zero_dof_l1_evaluation"
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Fixed3DValencyEvaluation):
            return False
        return (
            self.hinge_valencies,
            self.hinge_lengths,
            self.dihedral_angle_rad,
            self.flat_hinge_valency,
            self.deficit_angles_rad,
            self.signed_deficit_sum,
            self.weighted_abs_deficit,
            self.optimization_dof,
            self.is_optimization,
            self.model_scope,
            self.authority_effect,
        ) == (
            other.hinge_valencies,
            other.hinge_lengths,
            other.dihedral_angle_rad,
            other.flat_hinge_valency,
            other.deficit_angles_rad,
            other.signed_deficit_sum,
            other.weighted_abs_deficit,
            other.optimization_dof,
            other.is_optimization,
            other.model_scope,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class Fixed4DValencyEvaluation:
    """Zero-DOF evaluation of a fixed regular-4-simplex valency table."""

    hinge_valencies_4d: tuple[int, ...]
    triangle_areas: tuple[float, ...]
    hyper_dihedral_angle_rad: float
    flat_4d_hinge_valency: float
    epsilon_4d_rad: tuple[float, ...]
    epsilon_dual: tuple[float, ...]
    classical_4d_action: float
    sine_ansatz: SineAnsatzDiagnostic | None = None
    optimization_dof: int = 0
    is_optimization: bool = False
    model_scope: str = "fixed_valency_zero_dof_4d_evaluation"
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Fixed4DValencyEvaluation):
            return False
        return (
            self.hinge_valencies_4d,
            self.triangle_areas,
            self.hyper_dihedral_angle_rad,
            self.flat_4d_hinge_valency,
            self.epsilon_4d_rad,
            self.epsilon_dual,
            self.classical_4d_action,
            self.sine_ansatz,
            self.optimization_dof,
            self.is_optimization,
            self.model_scope,
            self.authority_effect,
        ) == (
            other.hinge_valencies_4d,
            other.triangle_areas,
            other.hyper_dihedral_angle_rad,
            other.flat_4d_hinge_valency,
            other.epsilon_4d_rad,
            other.epsilon_dual,
            other.classical_4d_action,
            other.sine_ansatz,
            other.optimization_dof,
            other.is_optimization,
            other.model_scope,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class RationalBallStepResult:
    """Exact rational trust-ball affine L1 step certified by exact_lp."""

    ball: Literal["l1", "linf"]
    radius: Fraction
    direction: tuple[Fraction, ...]
    affine_residual_l1: Fraction
    affine_lower_bound: Fraction
    duality_gap: Fraction
    augmented_dual: tuple[Fraction, ...]
    slab_surcharge: Fraction
    is_certified: bool
    certificate_arithmetic_basis: str = "exact_rational_affine_trust_ball"
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, RationalBallStepResult):
            return False
        return (
            self.ball,
            self.radius,
            self.direction,
            self.affine_residual_l1,
            self.affine_lower_bound,
            self.duality_gap,
            self.augmented_dual,
            self.slab_surcharge,
            self.is_certified,
            self.certificate_arithmetic_basis,
            self.authority_effect,
        ) == (
            other.ball,
            other.radius,
            other.direction,
            other.affine_residual_l1,
            other.affine_lower_bound,
            other.duality_gap,
            other.augmented_dual,
            other.slab_surcharge,
            other.is_certified,
            other.certificate_arithmetic_basis,
            other.authority_effect,
        )


def _canonicalize_edge_lengths(
    edges: Sequence[tuple[int, ...]],
    edge_lengths: Mapping[tuple[int, int], float],
) -> Result[dict[tuple[int, int], float], DomainError]:
    canon: dict[tuple[int, int], float] = {}
    for edge, raw_val in edge_lengths.items():
        if len(edge) != 2 or edge[0] == edge[1]:
            return Err(
                DomainError("INVALID_EDGE", f"Edge key must be pair of distinct vertices: {edge}"),
                refusal=True,
            )
        if isinstance(raw_val, bool) or not isinstance(
            raw_val, (int, float, np.floating, np.integer)
        ):
            return Err(
                DomainError(
                    "INVALID_EDGE_LENGTH",
                    f"Edge {edge} has non-numeric length {raw_val!r}",
                ),
                refusal=True,
            )
        fval = float(raw_val)
        if not math.isfinite(fval) or fval <= 0.0:
            return Err(
                DomainError(
                    "INVALID_EDGE_LENGTH",
                    f"Edge {edge} length must be finite and > 0, got {raw_val!r}",
                ),
                refusal=True,
            )
        key: tuple[int, int] = (min(edge[0], edge[1]), max(edge[0], edge[1]))
        canon[key] = fval
    for c_edge in edges:
        if len(c_edge) != 2 or c_edge[0] == c_edge[1]:
            return Err(
                DomainError(
                    "INVALID_EDGE", f"Complex edge must have 2 distinct vertices: {c_edge}"
                ),
                refusal=True,
            )
        c_key = (min(c_edge[0], c_edge[1]), max(c_edge[0], c_edge[1]))
        if c_key not in canon:
            return Err(
                DomainError("MISSING_EDGE_LENGTH", f"Missing length for edge {c_key}"),
                refusal=True,
            )
    return Ok(canon)


def _simplex_sq_norm_and_lengths(
    s_verts: tuple[int, ...],
    canon_lengths: dict[tuple[int, int], float],
) -> tuple[NDArray[np.float64], dict[tuple[int, int], float]]:
    n_verts = len(s_verts)
    s_lengths: dict[tuple[int, int], float] = {}
    d_sq = np.zeros((n_verts, n_verts), dtype=np.float64)
    for i in range(n_verts):
        for j in range(i + 1, n_verts):
            key = (min(s_verts[i], s_verts[j]), max(s_verts[i], s_verts[j]))
            length = canon_lengths[key]
            s_lengths[key] = length
            sq = length * length
            d_sq[i, j] = sq
            d_sq[j, i] = sq
    max_s = float(np.max(d_sq))
    return d_sq / max_s, s_lengths


def _accumulate_simplex_angles(
    simplices: Sequence[tuple[int, ...]],
    dim: int,
    canon_lengths: dict[tuple[int, int], float],
    hinge_angle_sums: dict[tuple[int, ...], float],
    vol_tol: float,
) -> Result[float, DomainError]:
    min_norm_vol_sq = float("inf")
    for simplex in simplices:
        s_verts = tuple(simplex)
        d_sq_norm, s_lengths = _simplex_sq_norm_and_lengths(s_verts, canon_lengths)
        try:
            vol_sq_norm = cayley_menger_volume_sq(d_sq_norm)
        except ValueError as exc:
            return Err(
                DomainError("DEGENERATE_OR_UNREALIZABLE_SIMPLEX", str(exc)),
                refusal=True,
            )
        if not math.isfinite(vol_sq_norm) or vol_sq_norm <= vol_tol:
            return Err(
                DomainError(
                    "DEGENERATE_OR_UNREALIZABLE_SIMPLEX",
                    f"Simplex {s_verts} has degenerate normalized volume^2={vol_sq_norm:.3e}",
                ),
                refusal=True,
            )
        min_norm_vol_sq = min(min_norm_vol_sq, vol_sq_norm)
        try:
            dihedrals = compute_simplex_dihedral_angles(s_verts, s_lengths, dim=dim)
        except ValueError as exc:
            return Err(
                DomainError("DEGENERATE_OR_UNREALIZABLE_SIMPLEX", str(exc)),
                refusal=True,
            )
        for hinge, theta in dihedrals.items():
            hinge_angle_sums[tuple(sorted(hinge))] += theta
    return Ok(min_norm_vol_sq)


def _triangle_heron_area(
    tri: tuple[int, ...],
    canon_lengths: dict[tuple[int, int], float],
) -> Result[float, DomainError]:
    a, b, c = tri
    l_ab = canon_lengths[(min(a, b), max(a, b))]
    l_ac = canon_lengths[(min(a, c), max(a, c))]
    l_bc = canon_lengths[(min(b, c), max(b, c))]
    semi = 0.5 * (l_ab + l_ac + l_bc)
    area_sq = semi * (semi - l_ab) * (semi - l_ac) * (semi - l_bc)
    if area_sq <= 0.0 or not math.isfinite(area_sq):
        return Err(
            DomainError(
                "DEGENERATE_OR_UNREALIZABLE_SIMPLEX",
                f"Triangle hinge {tri} has non-positive Heron area^2={area_sq:.3e}",
            ),
            refusal=True,
        )
    return Ok(math.sqrt(area_sq))


def _compute_hinge_measures(
    dim: int,
    hinges: Sequence[tuple[int, ...]],
    canon_lengths: dict[tuple[int, int], float],
) -> Result[dict[tuple[int, ...], float], DomainError]:
    measures: dict[tuple[int, ...], float] = {}
    for hinge in hinges:
        can_h = tuple(sorted(hinge))
        if dim == 3:
            measures[can_h] = canon_lengths[(can_h[0], can_h[1])]
        else:
            area_res = _triangle_heron_area(can_h, canon_lengths)
            if isinstance(area_res, Err):
                return area_res
            measures[can_h] = area_res.value
    return Ok(measures)


def check_regge_metric_admissibility(
    complex_: SimplicialComplex,
    edge_lengths: Mapping[tuple[int, int], float],
    *,
    boundary_hinges: set[tuple[int, ...]] | None = None,
    vol_tol: float = 1e-12,
) -> Result[ReggeGeometryEvaluation, DomainError]:
    """Verify metric admissibility across all top simplices and evaluate S_R."""
    dim = complex_.max_dim
    if dim not in (3, 4):
        return Err(
            DomainError("UNSUPPORTED_DIMENSION", f"Expected 3D or 4D complex, got {dim}D"),
            refusal=True,
        )
    if isinstance(vol_tol, bool) or not math.isfinite(vol_tol) or vol_tol <= 0.0:
        return Err(
            DomainError("INVALID_TOLERANCE", f"vol_tol must be finite and > 0, got {vol_tol!r}"),
            refusal=True,
        )
    simplices = complex_.cells.get(dim, [])
    edges = complex_.cells.get(1, [])
    if not simplices or not edges:
        return Err(
            DomainError("EMPTY_COMPLEX", f"Complex must contain {dim}-simplices and 1-edges"),
            refusal=True,
        )
    len_res = _canonicalize_edge_lengths(edges, edge_lengths)
    if isinstance(len_res, Err):
        return len_res
    canon_lengths = len_res.value

    hinges = complex_.cells.get(dim - 2, [])
    hinge_angle_sums: dict[tuple[int, ...], float] = {tuple(sorted(h)): 0.0 for h in hinges}
    acc_res = _accumulate_simplex_angles(simplices, dim, canon_lengths, hinge_angle_sums, vol_tol)
    if isinstance(acc_res, Err):
        return acc_res
    measures_res = _compute_hinge_measures(dim, hinges, canon_lengths)
    if isinstance(measures_res, Err):
        return measures_res

    boundary_set = {tuple(sorted(h)) for h in boundary_hinges} if boundary_hinges else set()
    hinge_deficits: dict[tuple[int, ...], float] = {}
    regge_action = 0.0
    hinge_measures = measures_res.value
    for h_key, angle_sum in hinge_angle_sums.items():
        target = math.pi if h_key in boundary_set else 2.0 * math.pi
        deficit = target - angle_sum
        hinge_deficits[h_key] = deficit
        regge_action += hinge_measures[h_key] * deficit

    return Ok(
        ReggeGeometryEvaluation(
            dimension=dim,
            regge_action=regge_action,
            hinge_deficits=hinge_deficits,
            hinge_measures=hinge_measures,
            min_normalized_volume_sq=acc_res.value,
        )
    )


def _resolve_varied_edges(
    complex_: SimplicialComplex,
    varied_edges: Sequence[tuple[int, int]] | None,
) -> Result[tuple[tuple[int, int], ...], DomainError]:
    known_edges = {(min(e[0], e[1]), max(e[0], e[1])) for e in complex_.cells.get(1, [])}
    if varied_edges is None:
        return Ok(tuple(sorted(known_edges)))
    out: list[tuple[int, int]] = []
    for edge in varied_edges:
        can_e = (min(edge[0], edge[1]), max(edge[0], edge[1]))
        if can_e not in known_edges:
            return Err(
                DomainError("UNKNOWN_VARIED_EDGE", f"Edge {can_e} is not in complex"),
                refusal=True,
            )
        out.append(can_e)
    return Ok(tuple(out))


def _compute_4d_schlafli_residual_vec(
    complex_: SimplicialComplex,
    canon_lengths: dict[tuple[int, int], float],
    varied_edges: tuple[tuple[int, int], ...],
    hinge_deficits: dict[tuple[int, ...], float],
    hinge_measures: dict[tuple[int, ...], float],
) -> NDArray[np.float64]:
    res = np.zeros(len(varied_edges), dtype=np.float64)
    for idx, edge in enumerate(varied_edges):
        u, v = edge
        l1 = canon_lengths[edge]
        total = 0.0
        for tri in complex_.star(edge, 2):
            can_tri = tuple(sorted(tri))
            w = next(vert for vert in can_tri if vert != u and vert != v)
            l2 = canon_lengths[(min(u, w), max(u, w))]
            l3 = canon_lengths[(min(v, w), max(v, w))]
            area = hinge_measures[can_tri]
            d_area_dl = l1 * (l2 * l2 + l3 * l3 - l1 * l1) / (8.0 * area)
            total += d_area_dl * hinge_deficits[can_tri]
        res[idx] = total
    return res


def evaluate_regge_equations(
    complex_: SimplicialComplex,
    edge_lengths: Mapping[tuple[int, int], float],
    *,
    boundary_hinges: set[tuple[int, ...]] | None = None,
    varied_edges: Sequence[tuple[int, int]] | None = None,
) -> Result[ReggeEquationEvaluation, DomainError]:
    """Evaluate exact Schlafli Regge equation residual E_e = dS_R / dl_e."""
    geom_res = check_regge_metric_admissibility(
        complex_, edge_lengths, boundary_hinges=boundary_hinges
    )
    if isinstance(geom_res, Err):
        return geom_res
    geom = geom_res.value

    edges_res = _resolve_varied_edges(complex_, varied_edges)
    if isinstance(edges_res, Err):
        return edges_res
    v_edges = edges_res.value

    if geom.dimension == 3:
        res_arr = np.array([geom.hinge_deficits[e] for e in v_edges], dtype=np.float64)
    else:
        len_res = _canonicalize_edge_lengths(complex_.cells[1], edge_lengths)
        if isinstance(len_res, Err):
            return len_res
        res_arr = _compute_4d_schlafli_residual_vec(
            complex_,
            len_res.value,
            v_edges,
            geom.hinge_deficits,
            geom.hinge_measures,
        )

    return Ok(
        ReggeEquationEvaluation(
            dimension=geom.dimension,
            regge_action=geom.regge_action,
            varied_edges=v_edges,
            residual=res_arr,
            residual_l1=float(np.sum(np.abs(res_arr))),
            hinge_deficits=geom.hinge_deficits,
            hinge_measures=geom.hinge_measures,
        )
    )


def _compute_central_jacobian(
    complex_: SimplicialComplex,
    canon_lengths: dict[tuple[int, int], float],
    varied_edges: tuple[tuple[int, int], ...],
    basis: NDArray[np.float64],
    boundary_hinges: set[tuple[int, ...]] | None,
    fd_step: float,
) -> Result[NDArray[np.float64], DomainError]:
    m, k_cols = basis.shape
    jac = np.zeros((m, k_cols), dtype=np.float64)
    for j in range(k_cols):
        plus_len = dict(canon_lengths)
        minus_len = dict(canon_lengths)
        for i, edge in enumerate(varied_edges):
            delta = fd_step * float(basis[i, j])
            plus_len[edge] += delta
            minus_len[edge] -= delta
        ev_plus = evaluate_regge_equations(
            complex_, plus_len, boundary_hinges=boundary_hinges, varied_edges=varied_edges
        )
        if isinstance(ev_plus, Err):
            return ev_plus
        ev_minus = evaluate_regge_equations(
            complex_, minus_len, boundary_hinges=boundary_hinges, varied_edges=varied_edges
        )
        if isinstance(ev_minus, Err):
            return ev_minus
        jac[:, j] = (ev_plus.value.residual - ev_minus.value.residual) / (2.0 * fd_step)
    return Ok(jac)


def _solve_ball_l1_primal_lp(
    f0_vec: NDArray[np.float64],
    jac: NDArray[np.float64],
    radius_l1: float,
    tol: float,
) -> Result[NDArray[np.float64], DomainError]:
    m, k_cols = jac.shape
    c = np.concatenate([np.zeros(k_cols), np.ones(m), np.zeros(k_cols)])
    eye_m = np.eye(m, dtype=np.float64)
    eye_k = np.eye(k_cols, dtype=np.float64)
    zero_mk = np.zeros((m, k_cols), dtype=np.float64)
    zero_km = np.zeros((k_cols, m), dtype=np.float64)
    a_ub = np.vstack(
        [
            np.hstack([jac, -eye_m, zero_mk]),
            np.hstack([-jac, -eye_m, zero_mk]),
            np.hstack([eye_k, zero_km, -eye_k]),
            np.hstack([-eye_k, zero_km, -eye_k]),
            np.hstack([np.zeros((1, k_cols + m)), np.ones((1, k_cols))]),
        ]
    )
    b_ub = np.concatenate([-f0_vec, f0_vec, np.zeros(2 * k_cols), np.array([radius_l1])])
    bounds = [(None, None)] * k_cols + [(0.0, None)] * (m + k_cols)
    opts = {
        "primal_feasibility_tolerance": max(1e-10, tol),
        "dual_feasibility_tolerance": max(1e-10, tol),
    }
    res = linprog(c, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs", options=opts)
    if not bool(res.success):
        return Err(
            DomainError("LP_SOLVE_FAILED", f"Primal Regge L1 LP failed: {res.message}"),
            refusal=True,
        )
    return Ok(np.asarray(res.x[:k_cols], dtype=np.float64))


def _solve_ball_l1_dual_lp(
    f0_vec: NDArray[np.float64],
    jac: NDArray[np.float64],
    radius_l1: float,
    tol: float,
) -> Result[NDArray[np.float64], DomainError]:
    m, k_cols = jac.shape
    c = np.concatenate([-f0_vec, np.array([radius_l1], dtype=np.float64)])
    a_ub = np.vstack(
        [
            np.hstack([jac.T, -np.ones((k_cols, 1), dtype=np.float64)]),
            np.hstack([-jac.T, -np.ones((k_cols, 1), dtype=np.float64)]),
        ]
    )
    b_ub = np.zeros(2 * k_cols, dtype=np.float64)
    bounds = [(-1.0, 1.0)] * m + [(0.0, None)]
    opts = {
        "primal_feasibility_tolerance": max(1e-10, tol),
        "dual_feasibility_tolerance": max(1e-10, tol),
    }
    res = linprog(c, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs", options=opts)
    if not bool(res.success):
        return Err(
            DomainError("LP_SOLVE_FAILED", f"Dual Regge L1 LP failed: {res.message}"),
            refusal=True,
        )
    return Ok(np.asarray(res.x[:m], dtype=np.float64))


def _solve_step_lps(
    f0_vec: NDArray[np.float64],
    jac: NDArray[np.float64],
    radius_l1: float,
    tol: float,
) -> Result[tuple[NDArray[np.float64], NDArray[np.float64]], DomainError]:
    m, k_cols = jac.shape
    if k_cols == 0:
        y_zero_cols = np.where(f0_vec > 0.0, 1.0, np.where(f0_vec < 0.0, -1.0, 0.0))
        return Ok((np.zeros(0, dtype=np.float64), y_zero_cols))
    if m == 0:
        return Ok((np.zeros(k_cols, dtype=np.float64), np.zeros(0, dtype=np.float64)))
    p_res = _solve_ball_l1_primal_lp(f0_vec, jac, radius_l1, tol)
    if isinstance(p_res, Err):
        return p_res
    d_res = _solve_ball_l1_dual_lp(f0_vec, jac, radius_l1, tol)
    if isinstance(d_res, Err):
        return d_res
    return Ok((p_res.value, d_res.value))


def _build_step_lower_bound(
    f0_vec: NDArray[np.float64],
    jac: NDArray[np.float64],
    y_raw: NDArray[np.float64],
    radius_l1: float,
    remainder_M: object | None,
) -> Result[NonlinearLowerBoundCertificate | None, DomainError]:
    if remainder_M is None:
        return Ok(None)
    y_clamped = np.clip(y_raw, -1.0, 1.0)
    f0_q = [Fraction(float(v)) for v in f0_vec]
    jac_q = [[Fraction(float(jac[i, j])) for j in range(jac.shape[1])] for i in range(jac.shape[0])]
    wit_q = [Fraction(float(v)) for v in y_clamped]
    cert_res = evaluate_conditional_lower_bound(
        f0=f0_q,
        jacobian=jac_q,
        witness=wit_q,
        radius=Fraction(float(radius_l1)),
        remainder_M=remainder_M,
    )
    if isinstance(cert_res, Err):
        return cert_res
    return Ok(cert_res.value)


def _validate_step_scalars(radius_l1: float, fd_step: float, tol: float) -> DomainError | None:
    if isinstance(radius_l1, bool) or not math.isfinite(radius_l1) or radius_l1 < 0.0:
        return DomainError("INVALID_BUDGET", f"radius_l1 must be finite >= 0, got {radius_l1!r}")
    if isinstance(fd_step, bool) or not math.isfinite(fd_step) or fd_step <= 0.0:
        return DomainError("INVALID_STEP", f"fd_step must be finite > 0, got {fd_step!r}")
    if isinstance(tol, bool) or not math.isfinite(tol) or tol <= 0.0:
        return DomainError("INVALID_TOLERANCE", f"tol must be finite > 0, got {tol!r}")
    return None


def _finalize_regge_step_result(
    ev0: ReggeEquationEvaluation,
    ev_new: ReggeEquationEvaluation,
    jac: NDArray[np.float64],
    z_step: NDArray[np.float64],
    y_raw: NDArray[np.float64],
    proposed_lengths: dict[tuple[int, int], float],
    cert: NonlinearLowerBoundCertificate | None,
    radius_l1: float,
    tol: float,
) -> ReggeL1StepResult:
    m, k_cols = jac.shape
    lin_res = ev0.residual + (jac @ z_step if k_cols > 0 else np.zeros(m, dtype=np.float64))
    lin_l1 = float(np.sum(np.abs(lin_res)))
    eta_val = float(np.max(np.abs(jac.T @ y_raw))) if k_cols > 0 else 0.0
    dual_lb = float(np.dot(y_raw, ev0.residual) - radius_l1 * eta_val)
    gap = abs(lin_l1 - dual_lb)
    y_ok = float(np.max(np.abs(y_raw))) <= 1.0 + tol if y_raw.size else True
    is_cert = bool(
        gap <= tol and y_ok and float(np.sum(np.abs(z_step))) <= radius_l1 + tol
    )
    return ReggeL1StepResult(
        dimension=ev0.dimension,
        initial_residual=ev0.residual,
        initial_residual_l1=ev0.residual_l1,
        proposed_residual=ev_new.residual,
        proposed_residual_l1=ev_new.residual_l1,
        linearized_residual_l1=lin_l1,
        dual_lower_bound=dual_lb,
        duality_gap=gap,
        is_lp_certified=is_cert,
        proposed_metric_admissible=True,
        nonlinear_improved=bool(ev_new.residual_l1 < ev0.residual_l1),
        z_step=z_step,
        dual_witness=y_raw,
        nonlinear_remainder=ev_new.residual - lin_res,
        proposed_lengths=proposed_lengths,
        lower_bound_certificate=cert,
    )


def solve_regge_l1_step(
    complex_: SimplicialComplex,
    edge_lengths: Mapping[tuple[int, int], float],
    variation_basis: NDArray[np.float64] | Sequence[Sequence[float]],
    *,
    radius_l1: float = 0.1,
    boundary_hinges: set[tuple[int, ...]] | None = None,
    varied_edges: Sequence[tuple[int, int]] | None = None,
    remainder_M: object | None = None,
    fd_step: float = 1e-6,
    tol: float = 1e-8,
) -> Result[ReggeL1StepResult, DomainError]:
    """Propose a ball-constrained linearized L1 Regge step and verify nonlinearly."""
    scalar_err = _validate_step_scalars(radius_l1, fd_step, tol)
    if scalar_err is not None:
        return Err(scalar_err, refusal=True)

    ev0_res = evaluate_regge_equations(
        complex_, edge_lengths, boundary_hinges=boundary_hinges, varied_edges=varied_edges
    )
    if isinstance(ev0_res, Err):
        return ev0_res
    ev0 = ev0_res.value
    m = len(ev0.varied_edges)
    basis_arr = np.asarray(variation_basis, dtype=np.float64)
    if basis_arr.ndim != 2 or basis_arr.shape[0] != m or not np.all(np.isfinite(basis_arr)):
        return Err(
            DomainError(
                "INVALID_VARIATION_BASIS",
                "variation_basis must be finite 2D matching edges",
            ),
            refusal=True,
        )

    len_res = _canonicalize_edge_lengths(complex_.cells[1], edge_lengths)
    if isinstance(len_res, Err):
        return len_res
    canon_lengths = len_res.value

    jac_res = _compute_central_jacobian(
        complex_, canon_lengths, ev0.varied_edges, basis_arr, boundary_hinges, fd_step
    )
    if isinstance(jac_res, Err):
        return jac_res
    jac = jac_res.value

    lp_res = _solve_step_lps(ev0.residual, jac, float(radius_l1), float(tol))
    if isinstance(lp_res, Err):
        return lp_res
    z_step, y_raw = lp_res.value

    delta_len = basis_arr @ z_step if basis_arr.shape[1] > 0 else np.zeros(m, dtype=np.float64)
    proposed_lengths = dict(canon_lengths)
    for idx, edge in enumerate(ev0.varied_edges):
        proposed_lengths[edge] += float(delta_len[idx])

    ev_new_res = evaluate_regge_equations(
        complex_, proposed_lengths, boundary_hinges=boundary_hinges, varied_edges=ev0.varied_edges
    )
    if isinstance(ev_new_res, Err):
        return ev_new_res

    cert_res = _build_step_lower_bound(ev0.residual, jac, y_raw, float(radius_l1), remainder_M)
    if isinstance(cert_res, Err):
        return cert_res

    return Ok(
        _finalize_regge_step_result(
            ev0=ev0,
            ev_new=ev_new_res.value,
            jac=jac,
            z_step=z_step,
            y_raw=y_raw,
            proposed_lengths=proposed_lengths,
            cert=cert_res.value,
            radius_l1=float(radius_l1),
            tol=float(tol),
        )
    )


def compute_regge_valency_deficit(valency: int = 5) -> Dict[str, Any]:
    """Compute Regge deficit angle from minimal 2-simplex vertex valency defect."""
    flat_valency = 6
    angle_per_triangle = math.pi / 3.0
    deficit_angle = 2.0 * math.pi - valency * angle_per_triangle
    exact_fraction = (flat_valency - valency) / flat_valency

    return {
        "valency": valency,
        "flat_valency": flat_valency,
        "deficit_angle_exact": (
            "pi/3" if valency == 5 else f"{(flat_valency - valency)}*pi/3"
        ),
        "deficit_angle_radians": deficit_angle,
        "fractional_curvature": exact_fraction,
        "interpretation": "Point-like Regge curvature from discrete 2-simplex valency defect.",
    }


def _validate_valency_table(
    valencies: Sequence[int],
    measures: Sequence[float],
    dim: int,
    measure_name: str,
) -> Result[tuple[tuple[int, ...], tuple[float, ...], float, tuple[float, ...]], DomainError]:
    if not valencies or len(valencies) != len(measures):
        return Err(
            DomainError(
                "INVALID_VALENCY_TABLE",
                f"hinge_valencies and {measure_name} must be non-empty and aligned",
            ),
            refusal=True,
        )
    v_out: list[int] = []
    m_out: list[float] = []
    for idx, (k, w) in enumerate(zip(valencies, measures, strict=True)):
        if isinstance(k, bool) or not isinstance(k, int) or k <= 0:
            return Err(
                DomainError(
                    "INVALID_VALENCY",
                    f"hinge_valencies[{idx}] must be positive int (not bool)",
                ),
                refusal=True,
            )
        if isinstance(w, bool) or not isinstance(w, (int, float)) or not math.isfinite(float(w)):
            return Err(
                DomainError("INVALID_MEASURE", f"{measure_name}[{idx}] must be finite real"),
                refusal=True,
            )
        wf = float(w)
        if wf <= 0.0:
            return Err(
                DomainError("INVALID_MEASURE", f"{measure_name}[{idx}] must be > 0"),
                refusal=True,
            )
        v_out.append(k)
        m_out.append(wf)
    theta = math.acos(1.0 / float(dim))
    deficits = tuple(2.0 * math.pi - k * theta for k in v_out)
    return Ok((tuple(v_out), tuple(m_out), theta, deficits))


def evaluate_fixed_3d_valency_table(
    hinge_valencies: Sequence[int],
    hinge_lengths: Sequence[float],
) -> Result[Fixed3DValencyEvaluation, DomainError]:
    """Zero-DOF evaluation of a 3D regular-tetrahedron valency table (no optimization)."""
    parsed = _validate_valency_table(hinge_valencies, hinge_lengths, 3, "hinge_lengths")
    if isinstance(parsed, Err):
        return parsed
    v_tup, l_tup, theta, deficits = parsed.value
    signed_sum = float(math.fsum(length * eps for length, eps in zip(l_tup, deficits, strict=True)))
    abs_sum = float(
        math.fsum(length * abs(eps) for length, eps in zip(l_tup, deficits, strict=True))
    )
    return Ok(
        Fixed3DValencyEvaluation(
            hinge_valencies=v_tup,
            hinge_lengths=l_tup,
            dihedral_angle_rad=theta,
            flat_hinge_valency=2.0 * math.pi / theta,
            deficit_angles_rad=deficits,
            signed_deficit_sum=signed_sum,
            weighted_abs_deficit=abs_sum,
        )
    )


def evaluate_fixed_4d_valency_table(
    hinge_valencies_4d: Sequence[int],
    triangle_areas: Sequence[float],
    *,
    gamma: ExternalBarberoImmirzi | None = None,
) -> Result[Fixed4DValencyEvaluation, DomainError]:
    """Evaluate classical 4D hinge sum separately from optional external sine ansatz."""
    parsed = _validate_valency_table(hinge_valencies_4d, triangle_areas, 4, "triangle_areas")
    if isinstance(parsed, Err):
        return parsed
    v_tup, a_tup, theta, deficits = parsed.value
    eps_dual = tuple(math.sin(eps) for eps in deficits)
    classical = float(math.fsum(area * eps for area, eps in zip(a_tup, deficits, strict=True)))

    ansatz: SineAnsatzDiagnostic | None = None
    if gamma is not None:
        if (
            not isinstance(gamma, ExternalBarberoImmirzi)
            or isinstance(gamma.value, bool)
            or not isinstance(gamma.value, (int, float))
            or not math.isfinite(float(gamma.value))
            or float(gamma.value) <= 0.0
            or not isinstance(gamma.source, str)
            or not gamma.source.strip()
        ):
            return Err(
                DomainError(
                    "INVALID_IMMIRZI_GAMMA",
                    "gamma must be positive finite ExternalBarberoImmirzi with non-empty source",
                ),
                refusal=True,
            )
        gval = float(gamma.value)
        corr = float(
            math.fsum(area * (s_eps / gval) for area, s_eps in zip(a_tup, eps_dual, strict=True))
        )
        ansatz = SineAnsatzDiagnostic(
            parameter=ExternalBarberoImmirzi(value=gval, source=gamma.source),
            correction=corr,
            trial_sum=classical + corr,
        )

    return Ok(
        Fixed4DValencyEvaluation(
            hinge_valencies_4d=v_tup,
            triangle_areas=a_tup,
            hyper_dihedral_angle_rad=theta,
            flat_4d_hinge_valency=2.0 * math.pi / theta,
            epsilon_4d_rad=deficits,
            epsilon_dual=eps_dual,
            classical_4d_action=classical,
            sine_ansatz=ansatz,
        )
    )


def _to_exact_fraction(val: object, label: str) -> Result[Fraction, DomainError]:
    if isinstance(val, bool) or not isinstance(val, (int, Fraction)):
        return Err(
            DomainError("INVALID_RATIONAL_SCALAR", f"{label} must be int or Fraction"),
            refusal=True,
        )
    return Ok(Fraction(val))


def _parse_rational_matrix(
    jacobian_q: Sequence[Sequence[Fraction | int]],
    n: int,
) -> Result[list[list[Fraction]], DomainError]:
    m_out: list[list[Fraction]] = []
    for i, row in enumerate(jacobian_q):
        if len(row) != n:
            return Err(
                DomainError("RAGGED_MATRIX", f"jacobian_q row {i} has len {len(row)} != {n}"),
                refusal=True,
            )
        r_list: list[Fraction] = []
        for j, cell in enumerate(row):
            q_res = _to_exact_fraction(cell, f"jacobian_q[{i}][{j}]")
            if isinstance(q_res, Err):
                return q_res
            r_list.append(q_res.value)
        m_out.append(r_list)
    return Ok(m_out)


def _parse_rational_affine_inputs(
    b_vec: Sequence[Fraction | int],
    jacobian_q: Sequence[Sequence[Fraction | int]],
    radius_q: Fraction | int,
    ball: Literal["l1", "linf"],
) -> Result[tuple[list[Fraction], list[list[Fraction]], Fraction, int], DomainError]:
    if ball not in ("l1", "linf"):
        return Err(DomainError("INVALID_BALL", f"Unsupported ball {ball!r}"), refusal=True)
    r_res = _to_exact_fraction(radius_q, "radius_q")
    if isinstance(r_res, Err):
        return r_res
    if r_res.value < 0:
        return Err(DomainError("INVALID_BUDGET", "radius_q must be >= 0"), refusal=True)
    m = len(b_vec)
    if m == 0 or len(jacobian_q) != m or not jacobian_q[0]:
        return Err(
            DomainError("SHAPE_MISMATCH", "b_vec and jacobian_q must be non-empty and aligned"),
            refusal=True,
        )
    n = len(jacobian_q[0])
    if ball == "l1" and n > 10:
        return Err(
            DomainError("BALL_DIMENSION_LIMIT", "Exact l1 slab lift capped at n <= 10 edges"),
            refusal=True,
        )
    b_out: list[Fraction] = []
    for i, val in enumerate(b_vec):
        q_res = _to_exact_fraction(val, f"b_vec[{i}]")
        if isinstance(q_res, Err):
            return q_res
        b_out.append(q_res.value)
    m_res = _parse_rational_matrix(jacobian_q, n)
    if isinstance(m_res, Err):
        return m_res
    return Ok((b_out, m_res.value, r_res.value, n))


def solve_rational_affine_l1_ball_step(
    b_vec: Sequence[Fraction | int],
    jacobian_q: Sequence[Sequence[Fraction | int]],
    radius_q: Fraction | int,
    ball: Literal["l1", "linf"] = "l1",
) -> Result[RationalBallStepResult, DomainError]:
    """Solve min_{||p||_ball <= R} ||b + M p||_1 via exact rational slab lift + exact_lp."""
    parsed = _parse_rational_affine_inputs(b_vec, jacobian_q, radius_q, ball)
    if isinstance(parsed, Err):
        return parsed
    b_q, m_q, rad, n = parsed.value

    lip_l1 = max(sum((abs(row[j]) for row in m_q), Fraction(0)) for j in range(n))
    lam = Fraction(1) + lip_l1
    half_lam = lam / 2
    if ball == "linf":
        slabs = [
            [Fraction(1) if i == j else Fraction(0) for i in range(n)] for j in range(n)
        ]
    else:
        slabs = [
            [Fraction(1), *tail]
            for tail in product((Fraction(-1), Fraction(1)), repeat=n - 1)
        ]

    aug_b = list(b_q)
    aug_m = [list(row) for row in m_q]
    for slab in slabs:
        scaled_row = [half_lam * x for x in slab]
        aug_m.extend((scaled_row, list(scaled_row)))
        aug_b.extend((-half_lam * rad, half_lam * rad))

    d0_neg = [[-cell for cell in row] for row in aug_m]
    lp_res = solve_exact_l1_quotient_checked(aug_b, d0_neg)
    if isinstance(lp_res, Err):
        return lp_res
    lp = lp_res.value

    p_dir = tuple(lp.primal_alpha)
    ball_norm = (
        sum((abs(x) for x in p_dir), Fraction(0))
        if ball == "l1"
        else max(abs(x) for x in p_dir)
    )
    if ball_norm > rad:
        return Err(
            DomainError("PRIMAL_BALL_VIOLATION", f"Step norm {ball_norm} > radius {rad}"),
            refusal=True,
        )

    surcharge = lam * rad * len(slabs)
    res_orig = [
        b_q[i] + sum((m_q[i][j] * p_dir[j] for j in range(n)), Fraction(0))
        for i in range(len(b_q))
    ]
    orig_l1 = sum((abs(r) for r in res_orig), Fraction(0))
    lower_bound = lp.dual_obj - surcharge
    gap = abs(orig_l1 - lower_bound)
    if not lp.is_certified or gap != 0:
        return Err(
            DomainError("DUALITY_GAP_NONZERO", f"Exact ball gap {gap} != 0"),
            refusal=True,
        )
    return Ok(
        RationalBallStepResult(
            ball=ball,
            radius=rad,
            direction=p_dir,
            affine_residual_l1=orig_l1,
            affine_lower_bound=lower_bound,
            duality_gap=gap,
            augmented_dual=lp.dual_witness,
            slab_surcharge=surcharge,
            is_certified=True,
        )
    )


def compute_3d_regge_action_minimization(
    hinge_valencies: Optional[List[int]] = None,
    hinge_lengths: Optional[List[float]] = None,
    *,
    hinge_areas: Optional[List[float]] = None,
) -> Dict[str, Any]:
    """Evaluate fixed 3D regular-tetrahedron valency table (zero-DOF closed form)."""
    vals = [5, 4, 6, 5] if hinge_valencies is None else hinge_valencies
    lengths = (
        hinge_lengths
        if hinge_lengths is not None
        else ([1.0, 1.0, 1.0, 1.0] if hinge_areas is None else hinge_areas)
    )
    ev_res = evaluate_fixed_3d_valency_table(vals, lengths)
    if isinstance(ev_res, Err):
        raise ValueError(ev_res.error.message)
    ev = ev_res.value
    total_len = float(math.fsum(ev.hinge_lengths))
    boundary_curvature_scaling = ev.signed_deficit_sum / total_len
    return {
        "dihedral_angle_rad": ev.dihedral_angle_rad,
        "flat_hinge_valency": ev.flat_hinge_valency,
        "hinge_valencies": list(ev.hinge_valencies),
        "hinge_lengths": list(ev.hinge_lengths),
        "deficit_angles_rad": list(ev.deficit_angles_rad),
        "total_regge_action": ev.signed_deficit_sum,
        "weighted_abs_deficit": ev.weighted_abs_deficit,
        "boundary_curvature_scaling": boundary_curvature_scaling,
        "optimization_dof": ev.optimization_dof,
        "is_optimization": ev.is_optimization,
        "model_scope": ev.model_scope,
        "authority": "None",
        "authority_effect": "None",
    }


def compute_4d_barbero_immirzi_regge_action(
    hinge_valencies_4d: Optional[List[int]] = None,
    triangle_areas: Optional[List[float]] = None,
    immirzi_gamma: float | ExternalBarberoImmirzi = 0.274066,
) -> Dict[str, Any]:
    """Evaluate 4D spacetime triangle hinge valencies with separate classical and sine terms."""
    vals = [5, 4, 5, 4] if hinge_valencies_4d is None else hinge_valencies_4d
    areas = [1.0, 1.0, 1.0, 1.0] if triangle_areas is None else triangle_areas
    gamma_obj = (
        immirzi_gamma
        if isinstance(immirzi_gamma, ExternalBarberoImmirzi)
        else ExternalBarberoImmirzi(
            value=float(immirzi_gamma)
            if not isinstance(immirzi_gamma, bool) and isinstance(immirzi_gamma, (int, float))
            else float("nan"),
            source="caller_parameter_or_legacy_default",
        )
    )
    ev_res = evaluate_fixed_4d_valency_table(vals, areas, gamma=gamma_obj)
    if isinstance(ev_res, Err):
        raise ValueError(ev_res.error.message)
    ev = ev_res.value
    sine_diag = ev.sine_ansatz
    total_4d = sine_diag.trial_sum if sine_diag is not None else ev.classical_4d_action
    total_area = float(math.fsum(ev.triangle_areas))
    return {
        "hyper_dihedral_angle_rad": ev.hyper_dihedral_angle_rad,
        "flat_4d_hinge_valency": ev.flat_4d_hinge_valency,
        "hinge_valencies_4d": list(ev.hinge_valencies_4d),
        "triangle_areas": list(ev.triangle_areas),
        "epsilon_4d_rad": list(ev.epsilon_4d_rad),
        "epsilon_dual": list(ev.epsilon_dual),
        "immirzi_gamma": gamma_obj.value,
        "gamma_source": gamma_obj.source,
        "classical_4d_action": ev.classical_4d_action,
        "sine_ansatz_correction": sine_diag.correction if sine_diag is not None else 0.0,
        "total_4d_action": total_4d,
        "boundary_4d_curvature_density": total_4d / total_area,
        "optimization_dof": ev.optimization_dof,
        "is_optimization": ev.is_optimization,
        "model_scope": ev.model_scope,
        "authority": "None",
        "authority_effect": "None",
    }


__all__ = [
    "ExternalBarberoImmirzi",
    "Fixed3DValencyEvaluation",
    "Fixed4DValencyEvaluation",
    "RationalBallStepResult",
    "ReggeEquationEvaluation",
    "ReggeGeometryEvaluation",
    "ReggeL1StepResult",
    "SineAnsatzDiagnostic",
    "check_regge_metric_admissibility",
    "compute_3d_regge_action_minimization",
    "compute_4d_barbero_immirzi_regge_action",
    "compute_regge_valency_deficit",
    "evaluate_fixed_3d_valency_table",
    "evaluate_fixed_4d_valency_table",
    "evaluate_regge_equations",
    "solve_rational_affine_l1_ball_step",
    "solve_regge_l1_step",
]
