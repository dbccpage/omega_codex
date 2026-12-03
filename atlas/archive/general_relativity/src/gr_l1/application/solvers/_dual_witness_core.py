"""Shared internal LP solver and KKT verifier for dual-certified L1 quotients.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np
from numpy.typing import NDArray
from scipy.optimize import linprog

from gr_l1.domain.cochain.l1_seminorm import canonical_float_array_hash_key


def freeze_f64(arr: NDArray[np.float64]) -> NDArray[np.float64]:
    """Return an immutable float64 copy of an array."""
    frozen = np.array(arr, dtype=np.float64, copy=True)
    frozen.setflags(write=False)
    return frozen


def arr_key(arr: NDArray[np.float64]) -> tuple[object, ...] | None:
    """Return canonical hash key normalizing signed zeros."""
    return canonical_float_array_hash_key(arr)


@dataclass(frozen=True, slots=True)
class QuotientPayload:
    """Internal result payload shared by degree-1 and degree-2 quotient results."""

    primal_obj: float
    dual_obj: float
    duality_gap: float
    is_closed: bool
    is_certified: bool
    primal_vars: NDArray[np.float64]
    primal_residual: NDArray[np.float64]
    dual_witness: NDArray[np.float64]
    dual_divergence_norm: float
    solver_status: str


def _contains_bool(value: object) -> bool:
    if isinstance(value, (bool, np.bool_)):
        return True
    if isinstance(value, np.ndarray):
        return bool(
            np.issubdtype(value.dtype, np.bool_)
            or (
                value.dtype == object
                and any(isinstance(item, (bool, np.bool_)) for item in value.flat)
            )
        )
    if isinstance(value, (list, tuple)):
        return any(_contains_bool(item) for item in value)
    raw = np.asarray(value)
    return bool(
        np.issubdtype(raw.dtype, np.bool_)
        or (raw.dtype == object and any(isinstance(item, (bool, np.bool_)) for item in raw.flat))
    )


def _coerce_real_array(value: object, name: str) -> NDArray[np.float64]:
    if _contains_bool(value):
        raise ValueError(f"{name} must contain finite real values, not bool")
    try:
        arr = np.asarray(value, dtype=float)
    except (TypeError, ValueError) as exc:
        raise ValueError(f"{name} must contain finite real values") from exc
    return arr


def _is_valid_positive_tol(tol: object) -> bool:
    if isinstance(tol, (bool, np.bool_)) or not isinstance(
        tol, (int, float, np.integer, np.floating)
    ):
        return False
    return bool(math.isfinite(tol) and tol > 0.0)


def _parse_weights_array(
    weights: NDArray[np.float64] | None, m: int
) -> NDArray[np.float64] | None:
    if weights is None:
        return None
    w_arr = _coerce_real_array(weights, "weights").flatten()
    if w_arr.shape != (m,):
        raise ValueError(f"Length of weights ({w_arr.shape[0]}) must match rows ({m})")
    if not np.all(np.isfinite(w_arr)):
        raise ValueError("weights must contain finite values")
    if np.any(w_arr <= 0.0):
        raise ValueError("weights must be strictly positive")
    return w_arr


def _validate_solve_inputs(
    omega: NDArray[np.float64],
    d_mat: NDArray[np.float64],
    tol: float,
    weights: NDArray[np.float64] | None,
) -> tuple[NDArray[np.float64], NDArray[np.float64], NDArray[np.float64] | None]:
    if not _is_valid_positive_tol(tol):
        raise ValueError(f"tol must be finite and > 0, got {tol!r}")
    d_arr = _coerce_real_array(d_mat, "d_mat")
    if d_arr.ndim != 2:
        raise ValueError(f"d_mat must be 2D, got {d_arr.ndim}D")
    m = d_arr.shape[0]
    omega_vec = _coerce_real_array(omega, "omega").flatten()
    if omega_vec.shape[0] != m:
        raise ValueError(
            f"Length of omega ({omega_vec.shape[0]}) must match rows of matrix ({m})"
        )
    if not (np.all(np.isfinite(omega_vec)) and np.all(np.isfinite(d_arr))):
        raise ValueError("omega and matrix inputs must contain only finite values")
    w_arr = _parse_weights_array(weights, m)
    return omega_vec, d_arr, w_arr


def verify_primal_dual_witness_core(
    omega: NDArray[np.float64],
    d_mat: NDArray[np.float64],
    primal_vars: NDArray[np.float64],
    w: NDArray[np.float64],
    tol: float = 1e-10,
    weights: NDArray[np.float64] | None = None,
) -> bool:
    """Verify primal/dual KKT feasibility and duality gap strictly against tol."""
    if not _is_valid_positive_tol(tol):
        return False
    try:
        omega_vec = _coerce_real_array(omega, "omega").flatten()
        x_vec = _coerce_real_array(primal_vars, "primal_vars").flatten()
        w_vec = _coerce_real_array(w, "w").flatten()
        d_arr = _coerce_real_array(d_mat, "d_mat")
        if d_arr.ndim != 2:
            return False
        m, n = d_arr.shape
        w_bound = (
            np.ones(m, dtype=float)
            if weights is None
            else _coerce_real_array(weights, "weights").flatten()
        )
    except ValueError:
        return False
    if omega_vec.shape[0] != m or x_vec.shape[0] != n or w_vec.shape[0] != m:
        return False
    if not (
        np.all(np.isfinite(omega_vec))
        and np.all(np.isfinite(x_vec))
        and np.all(np.isfinite(w_vec))
        and np.all(np.isfinite(d_arr))
    ):
        return False
    if w_bound.shape != (m,) or not np.all(np.isfinite(w_bound)) or bool(np.any(w_bound <= 0.0)):
        return False

    residual = omega_vec - d_arr @ x_vec if n > 0 else omega_vec
    primal_obj = float(np.sum(w_bound * np.abs(residual)))
    dual_obj = float(np.dot(w_vec, omega_vec))
    dual_div_norm = float(np.linalg.norm(d_arr.T @ w_vec, ord=np.inf)) if n > 0 else 0.0
    return bool(
        dual_div_norm <= tol
        and bool(np.all(np.abs(w_vec) <= w_bound + tol))
        and dual_obj <= primal_obj + tol
        and abs(primal_obj - dual_obj) <= tol
    )


def _solve_zero_column_case(
    omega_vec: NDArray[np.float64],
    d_arr: NDArray[np.float64],
    w_bound: NDArray[np.float64],
    tol: float,
) -> QuotientPayload:
    m = omega_vec.shape[0]
    x_opt = np.zeros(0, dtype=float)
    residual = omega_vec.copy()
    primal_obj = float(np.sum(w_bound * np.abs(residual)))
    w_opt = np.where(omega_vec > 0.0, w_bound, np.where(omega_vec < 0.0, -w_bound, 0.0))
    dual_obj = float(np.dot(w_opt, omega_vec))
    duality_gap = abs(primal_obj - dual_obj)
    is_closed = bool(primal_obj <= tol)
    is_certified = bool(
        m == 0
        or verify_primal_dual_witness_core(
            omega_vec, d_arr, x_opt, w_opt, tol=tol, weights=w_bound
        )
    )
    return QuotientPayload(
        primal_obj=primal_obj,
        dual_obj=dual_obj,
        duality_gap=duality_gap,
        is_closed=is_closed,
        is_certified=is_certified,
        primal_vars=x_opt,
        primal_residual=residual,
        dual_witness=w_opt,
        dual_divergence_norm=0.0,
        solver_status="OPTIMAL" if is_certified else "UNCERTIFIED",
    )


def solve_certified_l1_core(
    omega: NDArray[np.float64],
    d_mat: NDArray[np.float64],
    tol: float = 1e-10,
    weights: NDArray[np.float64] | None = None,
    solver_label: str = "L1",
) -> QuotientPayload:
    """Solve primal and dual weighted L1 quotient LPs via HiGHS and verify KKT."""
    omega_vec, d_arr, w_arr = _validate_solve_inputs(omega, d_mat, tol, weights)
    m, n = d_arr.shape
    w_bound = np.ones(m, dtype=float) if w_arr is None else w_arr

    if m == 0 or bool(np.all(omega_vec == 0.0)):
        return QuotientPayload(
            primal_obj=0.0,
            dual_obj=0.0,
            duality_gap=0.0,
            is_closed=True,
            is_certified=True,
            primal_vars=np.zeros(n, dtype=float),
            primal_residual=np.zeros(m, dtype=float),
            dual_witness=np.zeros(m, dtype=float),
            dual_divergence_norm=0.0,
            solver_status="OPTIMAL_ZERO",
        )

    if n == 0:
        return _solve_zero_column_case(omega_vec, d_arr, w_bound, tol)

    solver_opts = {
        "primal_feasibility_tolerance": max(1e-10, float(tol)),
        "dual_feasibility_tolerance": max(1e-10, float(tol)),
    }
    c_primal = np.concatenate([np.zeros(n, dtype=float), w_bound])
    a_ub = np.vstack([np.hstack([-d_arr, -np.eye(m)]), np.hstack([d_arr, -np.eye(m)])])
    b_ub = np.concatenate([-omega_vec, omega_vec])
    bounds = [(None, None)] * n + [(0.0, None)] * m

    res_primal = linprog(
        c_primal, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs", options=solver_opts
    )
    if not res_primal.success:
        raise RuntimeError(f"Primal {solver_label} solver failed: {res_primal.message}")

    x_opt = np.asarray(res_primal.x[:n], dtype=float)
    residual = omega_vec - d_arr @ x_opt
    primal_obj = float(np.sum(w_bound * np.abs(residual)))

    dual_bounds = [(-float(wi), float(wi)) for wi in w_bound]
    res_dual = linprog(
        -omega_vec,
        A_eq=d_arr.T,
        b_eq=np.zeros(n),
        bounds=dual_bounds,
        method="highs",
        options=solver_opts,
    )
    if not res_dual.success:
        raise RuntimeError(f"Dual {solver_label} solver failed: {res_dual.message}")

    w_opt = np.asarray(res_dual.x, dtype=float)
    dual_obj = float(np.dot(w_opt, omega_vec))
    dual_div_norm = float(np.linalg.norm(d_arr.T @ w_opt, ord=np.inf))
    duality_gap = abs(primal_obj - dual_obj)
    is_closed = bool(primal_obj <= tol)
    is_certified = bool(
        res_primal.success
        and res_dual.success
        and verify_primal_dual_witness_core(
            omega_vec, d_arr, x_opt, w_opt, tol=tol, weights=w_bound
        )
    )
    return QuotientPayload(
        primal_obj=primal_obj,
        dual_obj=dual_obj,
        duality_gap=duality_gap,
        is_closed=is_closed,
        is_certified=is_certified,
        primal_vars=x_opt,
        primal_residual=residual,
        dual_witness=w_opt,
        dual_divergence_norm=dual_div_norm,
        solver_status="OPTIMAL" if is_certified else "UNCERTIFIED",
    )


__all__ = [
    "QuotientPayload",
    "arr_key",
    "freeze_f64",
    "solve_certified_l1_core",
    "verify_primal_dual_witness_core",
]
