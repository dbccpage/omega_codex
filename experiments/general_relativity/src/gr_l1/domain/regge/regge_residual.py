"""Tetrahedron Schlafli Regge residual and metric admissibility step evaluator.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

import numpy as np

from gr_l1.domain.geometry.simplex import (
    cayley_menger_volume_sq,
    compute_simplex_dihedral_angles,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result

_TETRA_EDGES: tuple[tuple[int, int], ...] = (
    (0, 1),
    (0, 2),
    (0, 3),
    (1, 2),
    (1, 3),
    (2, 3),
)


@dataclass(frozen=True, slots=True)
class ReggeEquationStepResult:
    """Immutable result of evaluating a 3D tetrahedron Regge metric update step."""

    updated_lengths: tuple[float, ...]
    volume_sq: float
    dihedral_angles: tuple[float, ...]
    residual: tuple[float, ...]
    residual_norm: float
    nonlinear_residual: tuple[float, ...]
    is_nondegenerate: bool = True
    admissible: bool = True
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ReggeEquationStepResult):
            return False
        return (
            self.updated_lengths,
            self.volume_sq,
            self.dihedral_angles,
            self.residual,
            self.residual_norm,
            self.nonlinear_residual,
            self.is_nondegenerate,
            self.admissible,
            self.authority_effect,
        ) == (
            other.updated_lengths,
            other.volume_sq,
            other.dihedral_angles,
            other.residual,
            other.residual_norm,
            other.nonlinear_residual,
            other.is_nondegenerate,
            other.admissible,
            other.authority_effect,
        )


def _to_finite_float(val: object, label: str) -> Result[float, DomainError]:
    if isinstance(val, bool) or not isinstance(val, (int, float, Fraction)):
        return Err(
            DomainError("INVALID_SCALAR", f"{label} must be real numeric (not bool)"),
            refusal=True,
        )
    try:
        fval = float(val)
    except OverflowError as exc:
        return Err(DomainError("INVALID_SCALAR", f"{label} overflow: {exc}"), refusal=True)
    if not math.isfinite(fval):
        return Err(
            DomainError("INVALID_SCALAR", f"{label} must be finite, got {val!r}"),
            refusal=True,
        )
    return Ok(fval)


def _compute_updated_lengths(
    lengths: Sequence[int | float | Fraction],
    step: Sequence[int | float | Fraction] | None,
    vol_tol: float,
) -> Result[list[float], DomainError]:
    if len(lengths) != 6:
        return Err(
            DomainError("INVALID_LENGTHS", f"Expected 6 edge lengths, got {len(lengths)}"),
            refusal=True,
        )
    if step is not None and len(step) != 6:
        return Err(
            DomainError("INVALID_STEP", f"Expected 6 step components, got {len(step)}"),
            refusal=True,
        )
    if isinstance(vol_tol, bool) or not math.isfinite(vol_tol) or vol_tol <= 0.0:
        return Err(
            DomainError("INVALID_TOLERANCE", f"vol_tol must be finite > 0, got {vol_tol!r}"),
            refusal=True,
        )
    updated: list[float] = []
    for idx in range(6):
        l_res = _to_finite_float(lengths[idx], f"lengths[{idx}]")
        if isinstance(l_res, Err):
            return l_res
        s_val = 0.0
        if step is not None:
            s_res = _to_finite_float(step[idx], f"step[{idx}]")
            if isinstance(s_res, Err):
                return s_res
            s_val = s_res.value
        new_len = l_res.value + s_val
        if not math.isfinite(new_len) or new_len <= 0.0:
            return Err(
                DomainError(
                    "DEGENERATE_METRIC_STEP",
                    f"Updated edge {idx} length {new_len} must be > 0",
                ),
                refusal=True,
            )
        updated.append(new_len)
    return Ok(updated)


def evaluate_regge_equation_step(
    lengths: Sequence[int | float | Fraction],
    step: Sequence[int | float | Fraction] | None = None,
    *,
    vol_tol: float = 1e-12,
) -> Result[ReggeEquationStepResult, DomainError]:
    """Evaluate single-tetrahedron Schlafli Regge residual E_e after l -> l + step."""
    upd_res = _compute_updated_lengths(lengths, step, vol_tol)
    if isinstance(upd_res, Err):
        return upd_res
    updated = upd_res.value

    sq_mat = np.zeros((4, 4), dtype=float)
    for (u, v), length in zip(_TETRA_EDGES, updated, strict=True):
        sq_mat[u, v] = length * length
        sq_mat[v, u] = length * length
    try:
        vol_sq = cayley_menger_volume_sq(sq_mat)
    except ValueError as exc:
        return Err(DomainError("DEGENERATE_METRIC_STEP", str(exc)), refusal=True)

    if not math.isfinite(vol_sq) or vol_sq <= vol_tol:
        return Err(
            DomainError(
                "DEGENERATE_METRIC_STEP",
                f"Updated tetrahedron has non-positive Cayley-Menger V^2={vol_sq:.3e}",
            ),
            refusal=True,
        )

    edge_map = dict(zip(_TETRA_EDGES, updated, strict=True))
    try:
        dihedrals = compute_simplex_dihedral_angles((0, 1, 2, 3), edge_map, dim=3)
    except ValueError as exc:
        return Err(DomainError("DEGENERATE_METRIC_STEP", str(exc)), refusal=True)

    angles = tuple(dihedrals[e] for e in _TETRA_EDGES)
    # Boundary turning residual dS_R/dl_e = pi - theta_e for an isolated 3-simplex
    residual = tuple(math.pi - th for th in angles)
    residual_norm = float(sum(abs(r) for r in residual))
    return Ok(
        ReggeEquationStepResult(
            updated_lengths=tuple(updated),
            volume_sq=vol_sq,
            dihedral_angles=angles,
            residual=residual,
            residual_norm=residual_norm,
            nonlinear_residual=residual,
            is_nondegenerate=True,
            admissible=True,
            authority_effect="None",
        )
    )


__all__ = ["ReggeEquationStepResult", "evaluate_regge_equation_step"]
