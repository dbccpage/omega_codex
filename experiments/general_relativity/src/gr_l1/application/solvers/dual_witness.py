"""Dual-certified L1 quotient solver for discrete constraint closure.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np
from numpy.typing import NDArray

from gr_l1.application.solvers._dual_witness_core import (
    arr_key,
    freeze_f64,
    solve_certified_l1_core,
    verify_primal_dual_witness_core,
)


@dataclass(frozen=True)
class L1QuotientResult:
    """Certified result of L1 quotient minimization."""

    primal_obj: float
    dual_obj: float
    duality_gap: float
    is_closed: bool
    is_certified: bool
    primal_alpha: NDArray[np.float64]
    primal_residual: NDArray[np.float64]
    dual_witness: NDArray[np.float64]
    dual_divergence_norm: float
    solver_status: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        object.__setattr__(self, "primal_alpha", freeze_f64(self.primal_alpha))
        object.__setattr__(self, "primal_residual", freeze_f64(self.primal_residual))
        object.__setattr__(self, "dual_witness", freeze_f64(self.dual_witness))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, L1QuotientResult):
            return False
        return (
            self.primal_obj == other.primal_obj
            and self.dual_obj == other.dual_obj
            and self.duality_gap == other.duality_gap
            and self.is_closed == other.is_closed
            and self.is_certified == other.is_certified
            and bool(np.array_equal(self.primal_alpha, other.primal_alpha))
            and bool(np.array_equal(self.primal_residual, other.primal_residual))
            and bool(np.array_equal(self.dual_witness, other.dual_witness))
            and self.dual_divergence_norm == other.dual_divergence_norm
            and self.solver_status == other.solver_status
            and self.authority_effect == other.authority_effect
        )

    def __hash__(self) -> int:
        return hash(
            (
                self.primal_obj,
                self.dual_obj,
                self.duality_gap,
                self.is_closed,
                self.is_certified,
                arr_key(self.primal_alpha),
                arr_key(self.primal_residual),
                arr_key(self.dual_witness),
                self.dual_divergence_norm,
                self.solver_status,
                self.authority_effect,
            )
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "primal_obj": self.primal_obj,
            "dual_obj": self.dual_obj,
            "duality_gap": self.duality_gap,
            "is_closed": self.is_closed,
            "is_certified": self.is_certified,
            "primal_alpha": self.primal_alpha.tolist(),
            "primal_residual": self.primal_residual.tolist(),
            "dual_witness": self.dual_witness.tolist(),
            "dual_divergence_norm": self.dual_divergence_norm,
            "num_edges": len(self.primal_residual),
            "num_vertices": len(self.primal_alpha),
            "solver_status": self.solver_status,
            "authority_effect": self.authority_effect,
        }


class DualCertifiedL1Solver:
    """Solver computing L1 quotient distance and certified dual circulation witnesses."""

    def __init__(self, tol: float = 1e-10) -> None:
        self.tol = tol

    def solve(
        self,
        omega: NDArray[np.float64],
        d0: NDArray[np.float64],
        weights: NDArray[np.float64] | None = None,
    ) -> L1QuotientResult:
        payload = solve_certified_l1_core(
            omega=omega,
            d_mat=d0,
            tol=self.tol,
            weights=weights,
            solver_label="L1",
        )
        return L1QuotientResult(
            primal_obj=payload.primal_obj,
            dual_obj=payload.dual_obj,
            duality_gap=payload.duality_gap,
            is_closed=payload.is_closed,
            is_certified=payload.is_certified,
            primal_alpha=payload.primal_vars,
            primal_residual=payload.primal_residual,
            dual_witness=payload.dual_witness,
            dual_divergence_norm=payload.dual_divergence_norm,
            solver_status=payload.solver_status,
        )


def verify_primal_dual_witness(
    omega: NDArray[np.float64],
    d0: NDArray[np.float64],
    alpha: NDArray[np.float64],
    w: NDArray[np.float64],
    tol: float = 1e-10,
    weights: NDArray[np.float64] | None = None,
) -> bool:
    """Verify primal/dual KKT feasibility and duality gap strictly against tol."""
    return verify_primal_dual_witness_core(
        omega=omega,
        d_mat=d0,
        primal_vars=alpha,
        w=w,
        tol=tol,
        weights=weights,
    )


def compute_l1_quotient_with_dual_witness(
    omega: NDArray[np.float64],
    d0: NDArray[np.float64],
    tol: float = 1e-10,
    weights: NDArray[np.float64] | None = None,
) -> L1QuotientResult:
    """Compute certified L1 quotient distance and dual witness."""
    return DualCertifiedL1Solver(tol=tol).solve(omega, d0, weights=weights)


DualWitnessL1Solver = DualCertifiedL1Solver

__all__ = [
    "DualCertifiedL1Solver",
    "DualWitnessL1Solver",
    "L1QuotientResult",
    "compute_l1_quotient_with_dual_witness",
    "verify_primal_dual_witness",
]
