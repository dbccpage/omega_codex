"""Ponzano-Regge semiclassical asymptotics and L1 phase envelope bounds.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, Optional, Sequence, Tuple, Union

from gr_l1.domain.geometry.simplex import regular_simplex_dihedral_angle
from gr_l1.domain.regge.ponzano_regge_6j import wigner_6j_exact


@dataclass(frozen=True)
class PonzanoReggeAsymptotics:
    """Asymptotic evaluation data for a tetrahedron 6j symbol."""

    spins: Tuple[int, int, int, int, int, int]
    exact_6j: Union[Fraction, float, str]
    semiclassical_phase: float
    l1_spin_norm: int
    l1_phase_envelope: float
    tetrahedron_volume: float
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, PonzanoReggeAsymptotics):
            return False
        return (
            self.spins,
            self.exact_6j,
            self.semiclassical_phase,
            self.l1_spin_norm,
            self.l1_phase_envelope,
            self.tetrahedron_volume,
            self.authority_effect,
        ) == (
            other.spins,
            other.exact_6j,
            other.semiclassical_phase,
            other.l1_spin_norm,
            other.l1_phase_envelope,
            other.tetrahedron_volume,
            other.authority_effect,
        )


def evaluate_semiclassical_regge_phase(
    spins: Sequence[int | float],
    dihedral_angles: Optional[Sequence[float]] = None,
    require_geometric_angles: bool = False,
) -> float:
    """Evaluate discrete Regge action phase S_Regge = sum_{e=1}^6 (j_e + 1/2) * theta_e."""
    if len(spins) != 6:
        raise ValueError(f"Tetrahedron requires 6 edge spins, got {len(spins)}")

    if dihedral_angles is None:
        if require_geometric_angles and len(set(spins)) > 1:
            raise ValueError(
                "Non-regular spins require explicit geometric dihedral angles "
                "when require_geometric_angles=True."
            )
        theta = regular_simplex_dihedral_angle(3)
        angles = [theta] * 6
    else:
        if len(dihedral_angles) != 6:
            raise ValueError("Must provide 6 dihedral angles")
        angles = list(dihedral_angles)

    phase = sum((float(j) + 0.5) * th for j, th in zip(spins, angles, strict=True))
    return float(phase)


def compute_l1_phase_envelope(
    spins: Sequence[int | float],
    max_dihedral_angle: Optional[float] = None,
    include_shift: bool = True,
) -> float:
    """Compute upper bound on Regge phase via L1 norm."""
    if max_dihedral_angle is None:
        max_dihedral_angle = regular_simplex_dihedral_angle(3)
    if include_shift:
        l1_norm = sum(abs(float(j) + 0.5) for j in spins)
    else:
        l1_norm = sum(abs(float(j)) for j in spins)
    return float(l1_norm * max_dihedral_angle)


def verify_regge_action_lipschitz_bound(
    spins1: Sequence[int],
    spins2: Sequence[int],
    dihedral_angles: Optional[Sequence[float]] = None,
) -> Dict[str, Any]:
    """Verify that |S(j1) - S(j2)| <= ||j1 - j2||_1 * ||theta||_inf."""
    if len(spins1) != 6 or len(spins2) != 6:
        raise ValueError("Both configurations must have 6 edge spins")

    if dihedral_angles is None:
        theta_val = regular_simplex_dihedral_angle(3)
        angles = [theta_val] * 6
    else:
        angles = list(dihedral_angles)

    phase1 = evaluate_semiclassical_regge_phase(spins1, angles)
    phase2 = evaluate_semiclassical_regge_phase(spins2, angles)

    actual_diff = abs(phase1 - phase2)
    l1_diff = sum(abs(j1 - j2) for j1, j2 in zip(spins1, spins2, strict=True))
    max_theta = max(abs(th) for th in angles)
    upper_bound = l1_diff * max_theta

    return {
        "bound_holds": actual_diff <= upper_bound + 1e-12,
        "actual_difference": actual_diff,
        "l1_spin_difference": l1_diff,
        "max_dihedral_angle": max_theta,
        "lipschitz_upper_bound": upper_bound,
        "authority_effect": "None",
    }


def evaluate_schlafli_path_bound(
    lengths1: Sequence[float],
    lengths2: Sequence[float],
    sup_dihedral_angle: float,
) -> Dict[str, Any]:
    """Evaluate the geometric Schlafli path bound between two edge length configurations."""
    if len(lengths1) != 6 or len(lengths2) != 6:
        raise ValueError("Both configurations must have 6 edge lengths")

    l1_diff = float(
        sum(abs(j1 - j2) for j1, j2 in zip(lengths1, lengths2, strict=True))
    )
    return {
        "l1_length_difference": l1_diff,
        "sup_dihedral_angle": sup_dihedral_angle,
        "path_bound": l1_diff * sup_dihedral_angle,
        "pi_universal_bound": l1_diff * math.pi,
        "authority_effect": "None",
    }


__all__ = [
    "PonzanoReggeAsymptotics",
    "compute_l1_phase_envelope",
    "evaluate_schlafli_path_bound",
    "evaluate_semiclassical_regge_phase",
    "verify_regge_action_lipschitz_bound",
    "wigner_6j_exact",
]
