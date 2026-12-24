"""L1 Topological Defects & Inertia Component Module (GR-002 / PO-012).

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction
from typing import Any, Dict, List, Optional

import numpy as np

from gr_l1.domain.result import Err
from gr_l1.domain.solvers.exact_lp import solve_exact_l1_quotient_checked

_C3_D0_INT: tuple[tuple[int, int, int], ...] = (
    (-1, 1, 0),
    (0, -1, 1),
    (1, 0, -1),
)


def _validate_real_scalar(value: object, label: str) -> float:
    if isinstance(value, bool):
        raise ValueError(f"{label} must be a finite real number, got bool {value!r}")
    if isinstance(value, (Fraction, int, float, np.floating, np.integer)):
        try:
            fval = float(value)
        except OverflowError as exc:
            raise ValueError(f"{label} exceeds finite float range, got {value!r}") from exc
        if not math.isfinite(fval):
            raise ValueError(f"{label} must be finite, got {value!r}")
        return fval
    raise ValueError(f"{label} has unsupported scalar type {type(value).__name__}")


def _safe_fraction_to_float(value: Fraction, label: str) -> float:
    try:
        fval = float(value)
    except OverflowError as exc:
        raise ValueError(f"{label} exceeds finite float range, got {value!r}") from exc
    if not math.isfinite(fval):
        raise ValueError(f"{label} must be finite, got {value!r}")
    return fval


def _validate_positive_float(value: object, label: str) -> float:
    fval = _validate_real_scalar(value, label)
    if fval <= 0.0:
        raise ValueError(f"{label} must be strictly positive, got {fval!r}")
    return fval


def _validate_exact_or_finite_cochain(
    values: Sequence[object], label: str, expected_len: int
) -> tuple[list[object], list[float]]:
    if len(values) != expected_len:
        raise ValueError(f"{label} must have length {expected_len}, got {len(values)}")
    exact_seq: list[object] = []
    float_seq: list[float] = []
    for idx, val in enumerate(values):
        fval = _validate_real_scalar(val, f"{label}[{idx}]")
        exact_seq.append(val if isinstance(val, (int, Fraction)) else fval)
        float_seq.append(fval)
    return exact_seq, float_seq


def evaluate_2simplex_face_inertia_transition() -> Dict[str, Any]:
    """Evaluate topological transition when attaching a 2-cell face to partial Delta^2."""
    d1_filled = np.array([[1.0, 1.0, 1.0]])
    omega_loop = np.array([1.0, 1.0, 1.0])
    curvature_f = float((d1_filled @ omega_loop)[0])
    d1_t_d1_omega = d1_filled.T @ (d1_filled @ omega_loop)
    mass_inertia_gap = float(np.sum(np.abs(d1_t_d1_omega)))

    return {
        "hollow_h1_rank": 1,
        "filled_h1_rank": 0,
        "hollow_massless_inertia": 0.0,
        "face_curvature_f": curvature_f,
        "mass_inertia_gap": mass_inertia_gap,
        "interpretation": (
            "Attaching 2-cell face f caps the 1-cycle (H^1 rank 1 -> 0) while leaving "
            "nonzero 2-cochain curvature d1(omega) = 3; toy cochain model, not a "
            "physical particle mass gap."
        ),
        "authority": "None",
    }


def evaluate_c3_hodge_split_inflation(
    cochain_omega: Optional[Sequence[float | Fraction]] = None,
) -> Dict[str, Any]:
    """Evaluate worst-case L1 Hodge split bookkeeping inflation on 3-cycle C_3."""
    raw_omega: Sequence[object] = (
        [0.0, 1.0, 0.0] if cochain_omega is None else cochain_omega
    )
    exact_seq, float_seq = _validate_exact_or_finite_cochain(
        raw_omega, "cochain_omega", expected_len=3
    )

    omega = np.asarray(float_seq, dtype=float)
    d0_matrix = np.asarray(_C3_D0_INT, dtype=float)

    alpha_l2, _, _, _ = np.linalg.lstsq(d0_matrix, omega, rcond=None)
    d0_alpha = d0_matrix @ alpha_l2
    h_l2 = omega - d0_alpha

    norm_omega_l1 = float(np.sum(np.abs(omega)))
    norm_d0_alpha_l1 = float(np.sum(np.abs(d0_alpha)))
    norm_h_l1 = float(np.sum(np.abs(h_l2)))

    exact_res = solve_exact_l1_quotient_checked(exact_seq, _C3_D0_INT)
    if isinstance(exact_res, Err):
        raise ValueError(exact_res.error.message)
    lp_res = exact_res.value
    phi_1 = _safe_fraction_to_float(lp_res.primal_obj, "lp_res.primal_obj")
    phi_2 = float(np.linalg.norm(h_l2))
    r_split = (
        (norm_d0_alpha_l1 + norm_h_l1) / norm_omega_l1
        if norm_omega_l1 > 0.0
        else 0.0
    )
    r_rep = norm_h_l1 / phi_1 if phi_1 > 0.0 else 1.0

    return {
        "cochain_omega": omega.tolist(),
        "d0_alpha_l2": d0_alpha.tolist(),
        "h_l2_harmonic": h_l2.tolist(),
        "norm_omega_l1": norm_omega_l1,
        "norm_d0_alpha_l1": norm_d0_alpha_l1,
        "norm_h_l1": norm_h_l1,
        "r_split": r_split,
        "r_split_analytic_ceiling": 7.0 / 3.0,
        "r_rep": r_rep,
        "phi_1": phi_1,
        "phi_1_exact": str(lp_res.primal_obj),
        "phi_2": phi_2,
        "is_certified": lp_res.is_certified,
        "duality_gap": _safe_fraction_to_float(lp_res.duality_gap, "lp_res.duality_gap"),
        "is_sharp_c3_ceiling": abs(r_split - 7.0 / 3.0) < 1e-12,
        "interpretation": (
            "R_split hits the 7/3 sharp analytic ceiling on C_3 for single-edge "
            "indicator; R_rep = 1 when the L2 residual is L1-optimal."
        ),
        "authority": "None",
    }


def compute_4d_chiral_winding_number(
    phase_angles: Optional[List[float]] = None,
) -> Dict[str, Any]:
    """Compute integer winding number W(Sigma) for discrete 4D chiral transport."""
    angles = (
        [math.pi / 2.0, math.pi / 2.0, math.pi / 2.0, math.pi / 2.0]
        if phase_angles is None
        else phase_angles
    )
    validated = [
        _validate_real_scalar(ang, f"phase_angles[{idx}]")
        for idx, ang in enumerate(angles)
    ]

    total_circulation = float(sum(validated))
    raw_winding = total_circulation / (2.0 * math.pi)
    integer_winding = int(round(raw_winding))
    return {
        "phase_angles_rad": validated,
        "total_circulation_rad": total_circulation,
        "raw_winding_float": raw_winding,
        "topological_winding_number": integer_winding,
        "chiral_winding_L": integer_winding,
        "chiral_winding_R": -integer_winding,
        "is_topologically_quantized": abs(raw_winding - integer_winding) < 1e-12,
        "authority": "None",
    }


def compute_non_resonant_defect_fraction(
    n_edges: int = 3,
    n_states_per_edge: int = 2,
) -> Dict[str, Any]:
    """Calculate non-resonant (boundary-frustrated) defect state fraction on N-edge cell."""
    if isinstance(n_edges, bool) or not isinstance(n_edges, int) or n_edges < 1:
        raise ValueError(f"n_edges must be an integer >= 1, got {n_edges!r}")
    if (
        isinstance(n_states_per_edge, bool)
        or not isinstance(n_states_per_edge, int)
        or n_states_per_edge < 1
    ):
        raise ValueError(
            f"n_states_per_edge must be an integer >= 1, got {n_states_per_edge!r}"
        )
    total_configs = n_states_per_edge**n_edges
    resonant_configs = n_states_per_edge ** (n_edges - 1)
    non_resonant_configs = total_configs - resonant_configs
    return {
        "n_edges": n_edges,
        "total_configurations": total_configs,
        "resonant_configurations": resonant_configs,
        "non_resonant_configurations": non_resonant_configs,
        "non_resonant_fraction": non_resonant_configs / total_configs,
        "interpretation": (
            "Boundary-frustrated non-resonant state count on an N-edge toy cell."
        ),
        "authority": "None",
    }


def derive_fermion_mass_spectrum_lggr(
    cochain_1cycle: Optional[Sequence[float | Fraction]] = None,
    v_ew_gev: Optional[float] = None,
) -> Dict[str, Any]:
    """Compute discrete L1 residual hierarchy on a 2-simplex Delta^2."""
    raw_cycle: Sequence[object] = (
        [1.0, 1.0, 1.0] if cochain_1cycle is None else cochain_1cycle
    )
    exact_seq, float_seq = _validate_exact_or_finite_cochain(
        raw_cycle, "cochain_1cycle", expected_len=3
    )
    scale_gev = (
        None if v_ew_gev is None else _validate_positive_float(v_ew_gev, "v_ew_gev")
    )

    exact_res = solve_exact_l1_quotient_checked(exact_seq, _C3_D0_INT)
    if isinstance(exact_res, Err):
        raise ValueError(exact_res.error.message)
    lp_res = exact_res.value
    if not lp_res.is_certified or lp_res.duality_gap != 0:
        raise RuntimeError(
            "Exact L1 solver returned an uncertified result in "
            "derive_fermion_mass_spectrum_lggr"
        )
    phi_l1_residual = _safe_fraction_to_float(lp_res.primal_obj, "lp_res.primal_obj")

    face_inertia = evaluate_2simplex_face_inertia_transition()
    m_face_stiffness = math.sqrt(float(face_inertia["mass_inertia_gap"]))
    z3_eigenvalues = [
        abs(
            1.0
            - math.cos(2.0 * math.pi * k / 3.0)
            - 1j * math.sin(2.0 * math.pi * k / 3.0)
        )
        for k in range(3)
    ]
    raw_residual_mass_gaps = [
        float(phi_l1_residual * lam * m_face_stiffness) for lam in z3_eigenvalues
    ]
    scaled_masses_gev = (
        [float(m * scale_gev) for m in raw_residual_mass_gaps]
        if scale_gev is not None
        else None
    )

    return {
        "input_cochain_omega": float_seq,
        "phi_l1_primitive_difference": phi_l1_residual,
        "phi_l1_exact": str(lp_res.primal_obj),
        "is_certified": lp_res.is_certified,
        "duality_gap": _safe_fraction_to_float(lp_res.duality_gap, "lp_res.duality_gap"),
        "face_stiffness_multiplier": m_face_stiffness,
        "z3_spectral_eigenvalues": z3_eigenvalues,
        "raw_residual_mass_gaps": raw_residual_mass_gaps,
        "scaled_masses_gev": scaled_masses_gev,
        "v_ew_gev_input": scale_gev,
        "is_pure_topological_derivation": False,
        "track_a_classification": (
            "Toy C_3 L1 quotient scaled by Z_3 circulant eigenvalues "
            "(0, sqrt(3), sqrt(3))"
        ),
        "track_b_receipt": (
            "Toy model only: no Standard Model chirality, gauge structure, "
            "or physical fermion mass derivation."
        ),
        "authority": "None",
    }


def derive_cosmological_constant_residual(
    hinge_valencies_4d: Optional[List[int]] = None,
    immirzi_gamma: float = 0.274066,
    cell_volume_l_p4: float = 1.0,
) -> Dict[str, Any]:
    """Compute un-repaired global L1 residual density across a 4D Regge mesh."""
    valencies = [5, 4, 5, 4] if hinge_valencies_4d is None else hinge_valencies_4d
    if not valencies:
        raise ValueError("hinge_valencies_4d must be non-empty")
    for idx, n_val in enumerate(valencies):
        if isinstance(n_val, bool) or not isinstance(n_val, int) or n_val < 0:
            raise ValueError(
                f"hinge_valencies_4d[{idx}] must be a non-negative integer, got {n_val!r}"
            )
    gamma = _validate_positive_float(immirzi_gamma, "immirzi_gamma")
    vol_per_cell = _validate_positive_float(cell_volume_l_p4, "cell_volume_l_p4")

    theta_hyper = math.acos(1.0 / 4.0)
    epsilon_4d = [2.0 * math.pi - n_val * theta_hyper for n_val in valencies]
    signed_action_terms = [
        eps + (1.0 / gamma) * math.sin(eps) for eps in epsilon_4d
    ]
    action_terms = [abs(term) for term in signed_action_terms]

    total_l1_residual = float(sum(action_terms))
    total_cell_volume = float(len(valencies)) * vol_per_cell
    lambda_residual_density = total_l1_residual / total_cell_volume
    signed_mean_action = float(sum(signed_action_terms)) / total_cell_volume

    return {
        "hinge_valencies_4d": valencies,
        "epsilon_4d_rad": epsilon_4d,
        "immirzi_gamma": gamma,
        "signed_action_terms": signed_action_terms,
        "signed_mean_action": signed_mean_action,
        "is_dark_energy_derived": False,
        "total_l1_residual": total_l1_residual,
        "total_cell_volume_l_p4": total_cell_volume,
        "lambda_residual_density": lambda_residual_density,
        "interpretation": (
            "Mean unsigned 4D Regge-Barbero-Immirzi hinge action density |s_k| / V "
            "across a finite valency list; toy summary only."
        ),
        "track_a_classification": (
            "Toy 4D Regge-Barbero-Immirzi unsigned action density over finite "
            "hinge valencies"
        ),
        "track_b_receipt": (
            "Negative control: toy valency sum does not derive cosmological "
            "constant or physical vacuum energy."
        ),
        "authority": "None",
    }


__all__ = [
    "compute_4d_chiral_winding_number",
    "compute_non_resonant_defect_fraction",
    "derive_cosmological_constant_residual",
    "derive_fermion_mass_spectrum_lggr",
    "evaluate_2simplex_face_inertia_transition",
    "evaluate_c3_hodge_split_inflation",
]
