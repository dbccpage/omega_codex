"""Regge Calculus Component Module (GR-002 / PO-012).

2D, 3D, and 4D Regge-Barbero-Immirzi Action Minimization and Curvature Deficits.
AuthorityEffect: None.
"""

from __future__ import annotations

import math
from typing import Any, Dict, List, Optional

import numpy as np
from scipy.optimize import linprog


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


def compute_3d_regge_action_minimization(
    hinge_valencies: Optional[List[int]] = None,
    hinge_areas: Optional[List[float]] = None,
) -> Dict[str, Any]:
    """Evaluate 3D simplicial block valency deficits under Regge action minimization."""
    if hinge_valencies is None:
        hinge_valencies = [5, 4, 6, 5]
    if hinge_areas is None:
        hinge_areas = [1.0, 1.0, 1.0, 1.0]

    theta_dihedral = math.acos(1.0 / 3.0)
    flat_hinge_valency = 2.0 * math.pi / theta_dihedral

    epsilon_list = [2.0 * math.pi - k * theta_dihedral for k in hinge_valencies]
    total_regge_action = float(
        sum(eps * area for eps, area in zip(epsilon_list, hinge_areas, strict=True))
    )

    c = np.array(hinge_areas)
    a_eq = np.eye(len(hinge_valencies))
    b_eq = np.abs(epsilon_list)
    res = linprog(c, A_eq=a_eq, b_eq=b_eq, method="highs")

    minimized_action = float(res.fun) if res.success else total_regge_action
    total_area = float(sum(hinge_areas))
    boundary_curvature_scaling = total_regge_action / max(1e-12, total_area)

    return {
        "dihedral_angle_rad": theta_dihedral,
        "flat_hinge_valency": flat_hinge_valency,
        "hinge_valencies": hinge_valencies,
        "deficit_angles_rad": epsilon_list,
        "total_regge_action": total_regge_action,
        "minimized_regge_action": minimized_action,
        "boundary_curvature_scaling": boundary_curvature_scaling,
        "lp_solver_success": res.success,
        "model_scope": "fixed_valency_zero_dof_l1_evaluation",
        "authority": "None",
    }


def compute_4d_barbero_immirzi_regge_action(
    hinge_valencies_4d: Optional[List[int]] = None,
    triangle_areas: Optional[List[float]] = None,
    immirzi_gamma: float = 0.274066,
) -> Dict[str, Any]:
    """Evaluate 4D spacetime triangle hinge valencies under Regge-Barbero-Immirzi action."""
    if hinge_valencies_4d is None:
        hinge_valencies_4d = [5, 4, 5, 4]
    if triangle_areas is None:
        triangle_areas = [1.0, 1.0, 1.0, 1.0]

    theta_hyper = math.acos(1.0 / 4.0)
    flat_4d_valency = 2.0 * math.pi / theta_hyper

    epsilon_4d = [2.0 * math.pi - n_val * theta_hyper for n_val in hinge_valencies_4d]
    epsilon_dual = [math.sin(eps) for eps in epsilon_4d]

    action_4d_terms = [
        area * (eps + (1.0 / max(1e-6, immirzi_gamma)) * eps_d)
        for area, eps, eps_d in zip(
            triangle_areas, epsilon_4d, epsilon_dual, strict=True
        )
    ]
    total_4d_action = float(sum(action_4d_terms))
    total_area = float(sum(triangle_areas))
    boundary_4d_curvature_density = total_4d_action / max(1e-12, total_area)

    return {
        "hyper_dihedral_angle_rad": theta_hyper,
        "flat_4d_hinge_valency": flat_4d_valency,
        "hinge_valencies_4d": hinge_valencies_4d,
        "epsilon_4d_rad": epsilon_4d,
        "epsilon_dual": epsilon_dual,
        "immirzi_gamma": immirzi_gamma,
        "total_4d_action": total_4d_action,
        "boundary_4d_curvature_density": boundary_4d_curvature_density,
        "authority": "None",
    }


__all__ = [
    "compute_3d_regge_action_minimization",
    "compute_4d_barbero_immirzi_regge_action",
    "compute_regge_valency_deficit",
]
