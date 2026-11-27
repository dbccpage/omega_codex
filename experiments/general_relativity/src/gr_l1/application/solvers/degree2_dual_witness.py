"""Dual-certified L1 quotient solver for degree-2 cochains in 4D Regge calculus.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

import numpy as np
from numpy.typing import NDArray
from scipy.optimize import linprog

from gr_l1.domain.cochain.l1_seminorm import canonical_float_array_hash_key


def _freeze_f64(arr: NDArray[np.float64]) -> NDArray[np.float64]:
    frozen = np.array(arr, dtype=np.float64, copy=True)
    frozen.setflags(write=False)
    return frozen


def _arr_key(arr: NDArray[np.float64]) -> tuple[object, ...] | None:
    return canonical_float_array_hash_key(arr)


@dataclass(frozen=True)
class Degree2L1QuotientResult:
    """Certified result of degree-2 L1 quotient minimization."""

    primal_obj: float
    dual_obj: float
    duality_gap: float
    is_closed: bool
    is_certified: bool
    primal_beta: NDArray[np.float64]
    primal_residual: NDArray[np.float64]
    dual_witness: NDArray[np.float64]
    dual_divergence_norm: float
    solver_status: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        object.__setattr__(self, "primal_beta", _freeze_f64(self.primal_beta))
        object.__setattr__(self, "primal_residual", _freeze_f64(self.primal_residual))
        object.__setattr__(self, "dual_witness", _freeze_f64(self.dual_witness))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Degree2L1QuotientResult):
            return False
        return (
            self.primal_obj == other.primal_obj
            and self.dual_obj == other.dual_obj
            and self.duality_gap == other.duality_gap
            and self.is_closed == other.is_closed
            and self.is_certified == other.is_certified
            and bool(np.array_equal(self.primal_beta, other.primal_beta))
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
                _arr_key(self.primal_beta),
                _arr_key(self.primal_residual),
                _arr_key(self.dual_witness),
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
            "primal_beta": self.primal_beta.tolist(),
            "primal_residual": self.primal_residual.tolist(),
            "dual_witness": self.dual_witness.tolist(),
            "dual_divergence_norm": self.dual_divergence_norm,
            "num_triangles": len(self.primal_residual),
            "num_edges": len(self.primal_beta),
            "solver_status": self.solver_status,
            "authority_effect": self.authority_effect,
        }


class Degree2DualCertifiedL1Solver:
    """Solver computing degree-2 L1 quotient distance and certified dual 2-cycle witnesses."""

    def __init__(self, tol: float = 1e-10) -> None:
        self.tol = tol

    def solve(self, omega: np.ndarray, d1: np.ndarray) -> Degree2L1QuotientResult:
        n2, n1 = d1.shape
        omega_vec = np.asarray(omega, dtype=float).flatten()
        if len(omega_vec) != n2:
            raise ValueError(f"Length of omega ({len(omega_vec)}) must match rows of d1 ({n2})")

        if np.all(omega_vec == 0.0):
            return Degree2L1QuotientResult(
                primal_obj=0.0,
                dual_obj=0.0,
                duality_gap=0.0,
                is_closed=True,
                is_certified=True,
                primal_beta=np.zeros(n1, dtype=float),
                primal_residual=np.zeros(n2, dtype=float),
                dual_witness=np.zeros(n2, dtype=float),
                dual_divergence_norm=0.0,
                solver_status="OPTIMAL_ZERO",
            )

        solver_opts = {
            "primal_feasibility_tolerance": max(1e-10, float(self.tol)),
            "dual_feasibility_tolerance": max(1e-10, float(self.tol)),
        }
        c_primal = np.zeros(n1 + n2, dtype=float)
        c_primal[n1:] = 1.0
        a_ub = np.vstack([np.hstack([-d1, -np.eye(n2)]), np.hstack([d1, -np.eye(n2)])])
        b_ub = np.concatenate([-omega_vec, omega_vec])
        bounds = [(None, None)] * n1 + [(0.0, None)] * n2

        res_primal = linprog(
            c_primal, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs", options=solver_opts
        )
        if not res_primal.success:
            raise RuntimeError(f"Primal degree-2 L1 solver failed: {res_primal.message}")

        beta_opt = res_primal.x[:n1]
        residual = omega_vec - d1 @ beta_opt
        primal_obj = float(np.sum(np.abs(residual)))

        res_dual = linprog(
            -omega_vec,
            A_eq=d1.T,
            b_eq=np.zeros(n1),
            bounds=[(-1.0, 1.0)] * n2,
            method="highs",
            options=solver_opts,
        )
        if not res_dual.success:
            raise RuntimeError(f"Dual degree-2 L1 solver failed: {res_dual.message}")

        w_opt = res_dual.x
        dual_obj = float(np.dot(w_opt, omega_vec))
        div_w = d1.T @ w_opt
        dual_div_norm = float(np.linalg.norm(div_w, ord=np.inf))
        duality_gap = abs(primal_obj - dual_obj)
        is_closed = bool(primal_obj <= self.tol)

        is_certified = bool(
            res_primal.success
            and res_dual.success
            and verify_degree2_primal_dual_witness(omega_vec, d1, beta_opt, w_opt, tol=self.tol)
        )

        return Degree2L1QuotientResult(
            primal_obj=primal_obj,
            dual_obj=dual_obj,
            duality_gap=duality_gap,
            is_closed=is_closed,
            is_certified=is_certified,
            primal_beta=beta_opt,
            primal_residual=residual,
            dual_witness=w_opt,
            dual_divergence_norm=dual_div_norm,
            solver_status="OPTIMAL" if is_certified else "UNCERTIFIED",
        )


def verify_degree2_primal_dual_witness(
    omega: np.ndarray,
    d1: np.ndarray,
    beta: np.ndarray,
    w: np.ndarray,
    tol: float = 1e-10,
) -> bool:
    """Verify degree-2 primal/dual KKT feasibility and duality gap strictly against tol."""
    if not math.isfinite(tol) or tol <= 0.0:
        return False
    omega_vec = np.asarray(omega, dtype=float).flatten()
    beta_vec = np.asarray(beta, dtype=float).flatten()
    w_vec = np.asarray(w, dtype=float).flatten()
    d1_mat = np.asarray(d1, dtype=float)
    if d1_mat.ndim != 2 or omega_vec.shape[0] != d1_mat.shape[0]:
        return False
    if beta_vec.shape[0] != d1_mat.shape[1] or w_vec.shape[0] != d1_mat.shape[0]:
        return False
    residual = omega_vec - d1_mat @ beta_vec
    primal_obj = float(np.sum(np.abs(residual)))
    dual_obj = float(np.dot(w_vec, omega_vec))
    dual_div_norm = (
        float(np.linalg.norm(d1_mat.T @ w_vec, ord=np.inf)) if d1_mat.shape[1] > 0 else 0.0
    )
    return bool(
        dual_div_norm <= tol
        and bool(np.all(np.abs(w_vec) <= 1.0 + tol))
        and dual_obj <= primal_obj + tol
        and abs(primal_obj - dual_obj) <= tol
    )


def compute_degree2_l1_quotient_with_dual_witness(
    omega: np.ndarray,
    d1: np.ndarray,
    tol: float = 1e-10,
) -> Degree2L1QuotientResult:
    """Compute certified degree-2 L1 quotient distance and dual witness."""
    return Degree2DualCertifiedL1Solver(tol=tol).solve(omega, d1)


Degree2DualWitnessSolver = Degree2DualCertifiedL1Solver

__all__ = [
    "Degree2DualCertifiedL1Solver",
    "Degree2DualWitnessSolver",
    "Degree2L1QuotientResult",
    "compute_degree2_l1_quotient_with_dual_witness",
    "verify_degree2_primal_dual_witness",
]
