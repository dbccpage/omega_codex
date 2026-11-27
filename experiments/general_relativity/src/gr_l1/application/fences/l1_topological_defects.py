"""L1 Topological Defects & Inertia Component Module (GR-002 / PO-012).

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from typing import Any, Dict, List, Optional

import numpy as np
import scipy.optimize as opt

from gr_l1.application.solvers.dual_witness import DualCertifiedL1Solver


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
            "Attaching 2-cell face f caps the 1-cycle, generating discrete inertia / "
            "mass gap M_inertia > 0."
        ),
        "authority": "None",
    }


def evaluate_c3_hodge_split_inflation(
    cochain_omega: Optional[List[float]] = None,
) -> Dict[str, Any]:
    """Evaluate worst-case L1 Hodge split bookkeeping inflation on 3-cycle C_3."""
    if cochain_omega is None:
        cochain_omega = [0.0, 1.0, 0.0]

    omega = np.asarray(cochain_omega, dtype=float)
    d0_matrix = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])

    alpha_l2, _, _, _ = np.linalg.lstsq(d0_matrix, omega, rcond=None)
    d0_alpha = d0_matrix @ alpha_l2
    h_l2 = omega - d0_alpha

    norm_omega_l1 = float(np.sum(np.abs(omega)))
    norm_d0_alpha_l1 = float(np.sum(np.abs(d0_alpha)))
    norm_h_l1 = float(np.sum(np.abs(h_l2)))

    phi_1 = float(DualCertifiedL1Solver().solve(omega, d0_matrix).primal_obj)
    phi_2 = float(np.linalg.norm(h_l2))
    r_split = (norm_d0_alpha_l1 + norm_h_l1) / max(1e-12, norm_omega_l1)
    r_rep = float(np.sum(np.abs(h_l2))) / max(1e-12, phi_1)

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
        "phi_2": phi_2,
        "is_sharp_c3_ceiling": abs(r_split - 7.0 / 3.0) < 1e-12,
        "interpretation": (
            "R_split hits the 7/3 sharp analytic ceiling on C_3 for single-edge indicator; "
            "R_rep = 1 when the L2 residual is L1-optimal."
        ),
        "authority": "None",
    }


def compute_4d_chiral_winding_number(
    phase_angles: Optional[List[float]] = None,
) -> Dict[str, Any]:
    """Compute integer winding number W(Sigma) for discrete 4D chiral transport."""
    if phase_angles is None:
        phase_angles = [math.pi / 2.0, math.pi / 2.0, math.pi / 2.0, math.pi / 2.0]

    total_circulation = float(sum(phase_angles))
    raw_winding = total_circulation / (2.0 * math.pi)
    integer_winding = int(round(raw_winding))
    return {
        "phase_angles_rad": phase_angles,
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
    total_configs = n_states_per_edge**n_edges
    resonant_configs = n_states_per_edge ** (n_edges - 1)
    non_resonant_configs = total_configs - resonant_configs
    return {
        "n_edges": n_edges,
        "total_configurations": total_configs,
        "resonant_configurations": resonant_configs,
        "non_resonant_configurations": non_resonant_configs,
        "non_resonant_fraction": non_resonant_configs / total_configs,
        "interpretation": "Boundary-frustrated non-resonant states experiencing Regge curvature.",
    }


def derive_fermion_mass_spectrum_lggr(
    cochain_1cycle: Optional[List[float]] = None,
    v_ew_gev: Optional[float] = None,
) -> Dict[str, Any]:
    """Compute discrete L1 residual hierarchy on a 2-simplex Delta^2."""
    if cochain_1cycle is None:
        cochain_1cycle = [1.0, 1.0, 1.0]

    omega = np.asarray(cochain_1cycle, dtype=float)
    d0_matrix = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])

    n_e, n_v = d0_matrix.shape
    c = np.concatenate([np.zeros(n_v), np.ones(n_e)])
    i_e = np.eye(n_e)
    a_ub = np.vstack([np.hstack([d0_matrix, -i_e]), np.hstack([-d0_matrix, -i_e])])
    b_ub = np.concatenate([omega, -omega])
    bounds = [(None, None)] * n_v + [(0, None)] * n_e
    res = opt.linprog(c, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        raise RuntimeError(f"LP failed in derive_fermion_mass_spectrum_lggr: {res.message}")
    phi_l1_residual = float(res.fun)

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
        [float(m * v_ew_gev) for m in raw_residual_mass_gaps]
        if v_ew_gev is not None
        else None
    )

    return {
        "lean4_proof_witness": (
            "ObstructionCore.PrimitiveDifference.localGreenGlobalRed_pair_obstruction"
        ),
        "input_cochain_omega": omega.tolist(),
        "phi_l1_primitive_difference": phi_l1_residual,
        "face_stiffness_multiplier": m_face_stiffness,
        "z3_spectral_eigenvalues": z3_eigenvalues,
        "raw_residual_mass_gaps": raw_residual_mass_gaps,
        "scaled_masses_gev": scaled_masses_gev,
        "v_ew_gev_input": v_ew_gev,
        "is_pure_topological_derivation": True,
        "track_a_classification": (
            "Track A Climb: Z_3 spectral mode L1 defect hierarchy under LGGR pair obstruction"
        ),
        "track_b_receipt": (
            "Track B Kill: Pure L1 residual generates dimensionless relative mass ratios "
            "(0 : 1.732 : 1.732); physical GeV values require external scale input"
        ),
        "authority": "None",
    }


def derive_cosmological_constant_residual(
    hinge_valencies_4d: Optional[List[int]] = None,
    immirzi_gamma: float = 0.274066,
    cell_volume_l_p4: float = 1.0,
) -> Dict[str, Any]:
    """Compute un-repaired global L1 residual density across a 4D Regge mesh."""
    if hinge_valencies_4d is None:
        hinge_valencies_4d = [5, 4, 5, 4]

    theta_hyper = math.acos(1.0 / 4.0)
    epsilon_4d = [2.0 * math.pi - n_val * theta_hyper for n_val in hinge_valencies_4d]
    signed_action_terms = [
        eps + (1.0 / max(1e-6, immirzi_gamma)) * math.sin(eps) for eps in epsilon_4d
    ]
    action_terms = [abs(term) for term in signed_action_terms]

    total_l1_residual = float(sum(action_terms))
    total_cell_volume = float(len(hinge_valencies_4d)) * cell_volume_l_p4
    lambda_residual_density = total_l1_residual / max(1e-12, total_cell_volume)
    signed_mean_action = float(sum(signed_action_terms)) / max(1e-12, total_cell_volume)

    return {
        "lean4_proof_witness": (
            "ObstructionCore.PrimitiveDifferenceFinite.deltaFactorOn_exists_iff_deltaCongruentOn"
        ),
        "hinge_valencies_4d": hinge_valencies_4d,
        "epsilon_4d_rad": epsilon_4d,
        "immirzi_gamma": immirzi_gamma,
        "signed_action_terms": signed_action_terms,
        "signed_mean_action": signed_mean_action,
        "is_dark_energy_derived": False,
        "total_l1_residual": total_l1_residual,
        "total_cell_volume_l_p4": total_cell_volume,
        "lambda_residual_density": lambda_residual_density,
        "interpretation": (
            "Cosmological constant Lambda as un-repaired mean L1 defect density per 4-volume"
        ),
        "track_a_classification": (
            "Track A Climb: Dark energy as irreducible mean L1 residual of 4D "
            "Regge-Barbero-Immirzi mesh"
        ),
        "track_b_receipt": (
            "Track B Kill: Continuum value 10^-122 M_P^4 requires explicit lattice volume "
            "calibration"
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
