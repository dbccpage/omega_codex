"""Pure LP solvers for Paper 000 cohomological L1 witnesses."""

from __future__ import annotations

from typing import Optional, Tuple

import numpy as np
from scipy.optimize import linprog

from gr_l1.domain.cochain.dual_certificate import DivergenceFreeDual, PhiCertificate
from gr_l1.domain.cochain.l1_seminorm import EdgeCochain
from gr_l1.domain.result import Err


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


def _coerce_real_array(value: object, name: str) -> np.ndarray:
    if _contains_bool(value):
        raise ValueError(f"{name} must contain finite real values, not bool")
    try:
        arr = np.asarray(value, dtype=float)
    except (TypeError, ValueError) as exc:
        raise ValueError(f"{name} must contain finite real values") from exc
    if not np.all(np.isfinite(arr)):
        raise ValueError(f"{name} must contain finite values")
    return arr


def _validate_phi_inputs(
    B: np.ndarray,
    omega: np.ndarray,
    weights: Optional[np.ndarray],
) -> tuple[np.ndarray, np.ndarray, int, int, np.ndarray]:
    b_arr = _coerce_real_array(B, "B")
    omega_arr = _coerce_real_array(omega, "omega")
    if b_arr.ndim != 2:
        raise ValueError("B must be a 2D array")
    if omega_arr.ndim != 1:
        raise ValueError("omega must be a 1D array")
    if b_arr.shape[0] != omega_arr.shape[0]:
        raise ValueError(
            f"Shape mismatch: B has {b_arr.shape[0]} rows "
            f"but omega has {omega_arr.shape[0]} elements"
        )
    m, n = b_arr.shape
    if weights is None:
        return b_arr, omega_arr, m, n, np.ones(m, dtype=float)
    w = _coerce_real_array(weights, "weights")
    if w.shape != (m,):
        raise ValueError(f"weights length {w.shape} does not match edge count {m}")
    if np.any(w < 0):
        raise ValueError("weights must be finite and non-negative")
    return b_arr, omega_arr, m, n, w


def solve_phi(
    B: np.ndarray,
    omega: np.ndarray,
    weights: Optional[np.ndarray] = None,
) -> Tuple[np.ndarray, np.ndarray, PhiCertificate]:
    """Solve the weighted L1 obstruction Phi1 = min_f ||omega - B f||_{1,w}.

    ``weights`` (per-edge, length ``B.shape[0]``) defaults to ``None`` == unit
    weights ``w_e = 1``, which is the classical unweighted Phi1. The dual of
    weighted-L1 is weighted-Linf, so the returned dual witness satisfies
    ``|phi_e| <= w_e``. ``cert.phi1`` is a float estimate until ``cert.verify()``
    succeeds.
    """
    b_arr, omega_arr, m, n, w = _validate_phi_inputs(B, omega, weights)

    if m == 0:
        f_star = np.zeros(n, dtype=float)
        h1 = np.zeros(0, dtype=float)
        phi_vec = np.zeros(0, dtype=float)
        dual_res = DivergenceFreeDual.try_create(
            b_arr, phi_vec, tol=1e-6, weights=None if weights is None else w
        )
        if isinstance(dual_res, Err):
            raise RuntimeError(f"Dual witness validation failed: {dual_res.error.message}")
        cert = PhiCertificate(
            phi1=0.0,
            residual=EdgeCochain(h1),
            dual=dual_res.value,
            dual_value=0.0,
            B=b_arr,
            tol=1e-6,
            weights=None if weights is None else w,
            omega=EdgeCochain(omega_arr),
            alpha=f_star,
        )
        return f_star, h1, cert

    c = np.r_[np.zeros(n), w]
    A_ub = np.vstack([np.c_[-b_arr, -np.eye(m)], np.c_[b_arr, -np.eye(m)]])

    scale = np.max(np.abs(omega_arr))
    omega_scaled = omega_arr / scale if scale > 0 else omega_arr

    b_ub = np.r_[-omega_scaled, omega_scaled]
    bounds = [(None, None)] * n + [(0, None)] * m

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success or res.x is None:
        raise RuntimeError(f"LP failed: {res.message}")

    f_star_scaled = res.x[:n]
    h1_scaled = omega_scaled - b_arr @ f_star_scaled
    phi1_val_scaled = float(np.sum(w * np.abs(h1_scaled)))

    marginal_ub = res.ineqlin.marginals
    y1 = -marginal_ub[:m]
    y2 = -marginal_ub[m:]
    phi_vec = y2 - y1

    if (
        not np.allclose(b_arr.T @ phi_vec, 0, atol=1e-7)
        or np.any(np.abs(phi_vec) > w + 1e-7)
        or abs(np.dot(phi_vec, omega_scaled) - phi1_val_scaled) > 1e-6
    ):
        phi_vec = solve_dual(b_arr, h1_scaled, weights=w)

    f_star = f_star_scaled * scale if scale > 0 else f_star_scaled
    h1 = h1_scaled * scale if scale > 0 else h1_scaled
    phi1_val = phi1_val_scaled * scale if scale > 0 else phi1_val_scaled

    dual_res = DivergenceFreeDual.try_create(
        b_arr, phi_vec, tol=1e-6, weights=None if weights is None else w
    )
    if isinstance(dual_res, Err):
        raise RuntimeError(f"Dual witness validation failed: {dual_res.error.message}")
    dual = dual_res.value

    cert = PhiCertificate(
        phi1=phi1_val,
        residual=EdgeCochain(h1),
        dual=dual,
        dual_value=float(np.dot(phi_vec, omega_arr)),
        B=b_arr,
        tol=1e-6,
        weights=None if weights is None else w,
        omega=EdgeCochain(omega_arr),
        alpha=f_star,
    )

    return f_star, h1, cert


def solve_dual(
    B: np.ndarray,
    h1: np.ndarray,
    weights: Optional[np.ndarray] = None,
) -> np.ndarray:
    """Solve max <phi, h1> subject to |phi_e| <= w_e and B.T phi = 0."""
    b_arr, h1_arr, m, n, w = _validate_phi_inputs(B, h1, weights)
    if m == 0:
        return np.zeros(0, dtype=float)
    res = linprog(
        -h1_arr,
        A_eq=b_arr.T,
        b_eq=np.zeros(n),
        bounds=[(-float(w[e]), float(w[e])) for e in range(m)],
        method="highs",
    )
    if not res.success or res.x is None:
        raise RuntimeError(f"Dual LP failed: {res.message}")
    return np.asarray(res.x, dtype=float)


__all__ = ["solve_dual", "solve_phi"]
