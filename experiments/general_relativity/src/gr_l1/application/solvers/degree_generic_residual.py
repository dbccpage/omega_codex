"""Degree-generic residual engine over SimplexComplex carriers.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any, Optional

import numpy as np
from scipy.optimize import linprog

from gr_l1.domain.geometry.higher_simplex_assembly import (
    SimplexComplex,
    assemble_from_network,
    boundary_matrix,
)


@dataclass
class ResidualReport:
    """Certificate-bearing result for degree-generic residual evaluation."""

    phi: float
    gamma: float
    chi: float
    degree: int
    residual_cochain: dict[tuple[Any, ...], float]
    potentials: dict[tuple[Any, ...], float]
    coexact_coeffs: dict[tuple[Any, ...], float]
    cell_counts: dict[int, int]
    method: str = "l1_gauge"
    duality_gap: Optional[float] = None
    unrecognized_mass: float = 0.0
    is_certified: bool = False
    is_upper_bound: bool = False
    lp_success: bool = True
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ResidualReport):
            return False
        return (
            self.phi,
            self.gamma,
            self.chi,
            self.degree,
            self.residual_cochain,
            self.potentials,
            self.coexact_coeffs,
            self.cell_counts,
            self.method,
            self.duality_gap,
            self.unrecognized_mass,
            self.is_certified,
            self.is_upper_bound,
            self.lp_success,
            self.authority_effect,
        ) == (
            other.phi,
            other.gamma,
            other.chi,
            other.degree,
            other.residual_cochain,
            other.potentials,
            other.coexact_coeffs,
            other.cell_counts,
            other.method,
            other.duality_gap,
            other.unrecognized_mass,
            other.is_certified,
            other.is_upper_bound,
            other.lp_success,
            other.authority_effect,
        )

    def as_triple(self) -> tuple[float, float, float]:
        return (self.phi, self.gamma, self.chi)


def _solve_l1_linear_system(
    A: np.ndarray,
    b: np.ndarray,
    atol: float = 1e-9,
) -> tuple[np.ndarray, np.ndarray, float, bool]:
    del atol
    if (
        np.issubdtype(A.dtype, np.bool_)
        or np.issubdtype(b.dtype, np.bool_)
        or not np.all(np.isfinite(A))
        or not np.all(np.isfinite(b))
    ):
        raise ValueError("Linear system matrix A and vector b must contain finite values")
    n_rows, n_cols = A.shape
    if n_cols == 0 or n_rows == 0:
        return np.zeros(n_cols), b.copy(), float(np.sum(np.abs(b))), True

    c = np.zeros(n_cols + n_rows)
    c[n_cols:] = 1.0
    eye_m = np.eye(n_rows)
    a_ub = np.block([[A, -eye_m], [-A, -eye_m]])
    b_ub = np.concatenate([b, -b])
    bounds = [(None, None)] * n_cols + [(0.0, None)] * n_rows
    res = linprog(c, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if res.success:
        x_opt = res.x[:n_cols]
        residual_vec = b - A @ x_opt
        return x_opt, residual_vec, float(np.sum(np.abs(residual_vec))), True
    return np.zeros(n_cols), b.copy(), float(np.sum(np.abs(b))), False


def simplex_permutation_sign(cell: tuple[Any, ...]) -> tuple[tuple[Any, ...], int]:
    """Return (sorted_cell, sign) or (sorted_cell, 0) for degenerate simplex."""
    n = len(cell)
    if len(set(cell)) < n:
        return tuple(sorted(cell)), 0
    inversions = sum(1 for i in range(n) for j in range(i + 1, n) if cell[i] > cell[j])
    return tuple(sorted(cell)), (-1 if inversions % 2 != 0 else 1)


def _validate_cochain_values(cochain: Mapping[tuple[Any, ...], float]) -> None:
    for val in cochain.values():
        if isinstance(val, (bool, np.bool_)) or not math.isfinite(float(val)):
            raise ValueError("cochain values must be finite real numbers")


def _extract_cochain_vector(
    cochain: Mapping[tuple[Any, ...], float],
    cells_k: list[tuple[Any, ...]],
) -> tuple[np.ndarray, float]:
    cell_index_k = {cell: idx for idx, cell in enumerate(cells_k)}
    w_vec = np.zeros(len(cells_k), dtype=float)
    unrecognized = 0.0
    for cell, val in cochain.items():
        sorted_cell, sgn = simplex_permutation_sign(cell)
        if sgn == 0:
            continue
        if sorted_cell in cell_index_k:
            w_vec[cell_index_k[sorted_cell]] += sgn * val
        else:
            unrecognized += abs(val)
    return w_vec, unrecognized


def evaluate_residual(
    complex_obj: SimplexComplex,
    degree: int,
    cochain: Mapping[tuple[Any, ...], float],
    method: str = "l1_gauge",
    tol: float = 1e-6,
) -> ResidualReport:
    """Core degree-generic residual evaluation engine operating on a SimplexComplex."""
    if method not in ("l1_gauge", "l1_joint"):
        raise ValueError(f"Unknown method: {method!r}; expected 'l1_gauge' or 'l1_joint'")
    if isinstance(tol, (bool, np.bool_)) or not math.isfinite(float(tol)) or float(tol) < 0.0:
        raise ValueError(f"tol must be finite and non-negative, got {tol!r}")
    _validate_cochain_values(cochain)
    cells_k = complex_obj.cells.get(degree, [])
    n_k = len(cells_k)
    cell_counts = {dim: len(c) for dim, c in complex_obj.cells.items()}

    if n_k == 0:
        unrec = sum(abs(v) for v in cochain.values())
        return ResidualReport(
            phi=unrec,
            gamma=0.0,
            chi=unrec,
            degree=degree,
            residual_cochain={},
            potentials={},
            coexact_coeffs={},
            cell_counts=cell_counts,
            method=method,
            unrecognized_mass=unrec,
        )

    w_vec, unrecognized_mass = _extract_cochain_vector(cochain, cells_k)
    cells_km1 = complex_obj.cells.get(degree - 1, [])
    B_km1 = boundary_matrix(cells_k, cells_km1).T if cells_km1 else np.zeros((n_k, 0), dtype=float)
    cells_kp1 = complex_obj.cells.get(degree + 1, [])
    D_k = boundary_matrix(cells_kp1, cells_k).T if cells_kp1 else np.zeros((0, n_k), dtype=float)

    potentials_dict: dict[tuple[Any, ...], float] = {}
    coexact_dict: dict[tuple[Any, ...], float] = {}
    lp_success = True
    is_upper_bound = False

    if method == "l1_gauge":
        alpha, res_vec, phi, lp_success = _solve_l1_linear_system(B_km1, w_vec)
        is_upper_bound = not lp_success
        potentials_dict = {cells_km1[i]: float(alpha[i]) for i in range(len(cells_km1))}
    elif method == "l1_joint":
        coexact_mat = (
            boundary_matrix(cells_kp1, cells_k) if cells_kp1 else np.zeros((n_k, 0), dtype=float)
        )
        x_joint, res_vec, phi, lp_success = _solve_l1_linear_system(
            np.block([B_km1, coexact_mat]), w_vec
        )
        is_upper_bound = not lp_success
        n_pot = B_km1.shape[1]
        alpha, beta = x_joint[:n_pot], x_joint[n_pot:]
        potentials_dict = {cells_km1[i]: float(alpha[i]) for i in range(len(cells_km1))}
        coexact_dict = {cells_kp1[i]: float(beta[i]) for i in range(len(cells_kp1))}
    else:
        raise ValueError(f"Unknown method: {method!r}; expected 'l1_gauge' or 'l1_joint'")

    gamma = float(np.sum(np.abs(D_k @ res_vec))) if D_k.shape[0] > 0 else 0.0
    phi_total = phi + unrecognized_mass
    chi = phi_total if gamma < tol else unrecognized_mass
    res_cochain = {cells_k[i]: float(res_vec[i]) for i in range(n_k)}
    return ResidualReport(
        phi=phi_total,
        gamma=gamma,
        chi=chi,
        degree=degree,
        residual_cochain=res_cochain,
        potentials=potentials_dict,
        coexact_coeffs=coexact_dict,
        cell_counts=cell_counts,
        method=method,
        duality_gap=None,
        unrecognized_mass=unrecognized_mass,
        is_certified=False,
        is_upper_bound=is_upper_bound,
        lp_success=lp_success,
    )


def evaluate_residual_on_network(
    network: Any,
    degree: int,
    cochain_values: Mapping[tuple[Any, ...], float],
    method: str = "l1_gauge",
    max_dim: Optional[int] = None,
    tol: float = 1e-6,
) -> ResidualReport:
    """Assemble SimplexComplex from Network and evaluate residual."""
    if method not in ("l1_gauge", "l1_joint"):
        raise ValueError(f"Unknown method: {method!r}; expected 'l1_gauge' or 'l1_joint'")
    _validate_cochain_values(cochain_values)
    target_dim = max(degree + 1, max_dim if max_dim is not None else 0)
    complex_obj = assemble_from_network(network, max_dim=target_dim)
    return evaluate_residual(complex_obj, degree, cochain_values, method=method, tol=tol)


def residual_triple_for_lift(
    network: Any,
    degree: int,
    cochain_values: Mapping[tuple[Any, ...], float],
    method: str = "l1_gauge",
) -> tuple[float, float, float]:
    """Return the (phi, gamma, chi) residual triple expected by lift_or_terminate."""
    return evaluate_residual_on_network(network, degree, cochain_values, method=method).as_triple()


__all__ = [
    "MappingProxyType",
    "ResidualReport",
    "evaluate_residual",
    "evaluate_residual_on_network",
    "residual_triple_for_lift",
    "simplex_permutation_sign",
]
