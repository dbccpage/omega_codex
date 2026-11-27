"""Application-layer LP gauge-fixing solvers over discrete Network topologies.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any

import numpy as np
from scipy.optimize import linprog, minimize

from gr_l1.domain.cochain.network import (
    Network,
    build_face_boundary,
    build_incidence,
)


@dataclass(frozen=True, slots=True)
class GaugeFixResult:
    """Immutable result of a gauge-fixing optimization."""

    residual_size: float
    residual_entries: tuple[tuple[Any, float], ...]
    potential_entries: tuple[tuple[Any, float], ...]
    is_pure_gauge: bool

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, GaugeFixResult):
            return False
        return (
            self.residual_size,
            self.residual_entries,
            self.potential_entries,
            self.is_pure_gauge,
        ) == (
            other.residual_size,
            other.residual_entries,
            other.potential_entries,
            other.is_pure_gauge,
        )

    @classmethod
    def from_dicts(
        cls,
        *,
        residual_size: float,
        residual: Mapping[Any, float],
        potentials: Mapping[Any, float],
        is_pure_gauge: bool,
    ) -> GaugeFixResult:
        return cls(
            residual_size=residual_size,
            residual_entries=tuple(residual.items()),
            potential_entries=tuple(potentials.items()),
            is_pure_gauge=is_pure_gauge,
        )

    @property
    def residual(self) -> Mapping[Any, float]:
        return MappingProxyType(dict(self.residual_entries))

    @property
    def potentials(self) -> Mapping[Any, float]:
        return MappingProxyType(dict(self.potential_entries))

    @property
    def gauge_values(self) -> Mapping[Any, float]:
        return self.potentials

    def __getitem__(self, key: str) -> Any:
        if not isinstance(key, str):
            raise TypeError(f"GaugeFixResult keys must be str, got {type(key).__name__}")
        try:
            return getattr(self, key)
        except AttributeError as exc:
            raise KeyError(key) from exc

    def __contains__(self, key: object) -> bool:
        return isinstance(key, str) and hasattr(self, key)

    def get(self, key: str, default: Any = None) -> Any:
        return getattr(self, key, default)


def _validate_real_mapping(values: Mapping[Any, float], name: str) -> None:
    for val in values.values():
        if isinstance(val, (bool, np.bool_)) or not math.isfinite(float(val)):
            raise ValueError(f"{name} must contain finite real values")


def _is_bool_array(raw: np.ndarray) -> bool:
    if np.issubdtype(raw.dtype, np.bool_):
        return True
    if raw.dtype == object:
        return any(isinstance(item, (bool, np.bool_)) for item in raw.flat)
    return False


def _validate_vector_mapping(vector_edge_values: Mapping[Any, Any]) -> None:
    expected_dim: int | None = None
    for vec in vector_edge_values.values():
        raw = np.asarray(vec)
        if _is_bool_array(raw):
            raise ValueError("vector_edge_values must contain finite real numeric entries")
        arr = np.asarray(raw, dtype=float)
        if arr.ndim != 1:
            raise ValueError(f"vector_edge_values entries must be 1D vectors, got {arr.ndim}D")
        if expected_dim is None:
            expected_dim = arr.shape[0]
        elif arr.shape[0] != expected_dim:
            raise ValueError(
                f"vector_edge_values dimension mismatch: "
                f"expected {expected_dim}, got {arr.shape[0]}"
            )
        if not np.all(np.isfinite(arr)):
            raise ValueError("vector_edge_values must contain finite entries")


def _solve_l1_lp(design: np.ndarray, target: np.ndarray) -> tuple[np.ndarray, np.ndarray, float]:
    if not (np.all(np.isfinite(design)) and np.all(np.isfinite(target))):
        raise ValueError("Design matrix and target vector must contain finite values")
    n_rows, n_cols = design.shape
    c = np.concatenate([np.zeros(n_cols), np.ones(n_rows)])
    eye = np.eye(n_rows)
    a_ub = np.vstack([np.hstack([design, -eye]), np.hstack([-design, -eye])])
    b_ub = np.concatenate([target, -target])
    bounds = [(None, None)] * n_cols + [(0, None)] * n_rows
    res = linprog(c, A_ub=a_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success or res.x is None:
        raise RuntimeError(f"L1 gauge-fix LP failed: {res.message}")
    coeffs = np.asarray(res.x[:n_cols], dtype=float)
    residual = target - design @ coeffs
    return coeffs, residual, float(np.sum(np.abs(residual)))


def residual_c2_after_gauge_fix(
    network: Network,
    face_values: Mapping[tuple[Any, Any, Any], float],
) -> GaugeFixResult:
    """Extract 1-cochain potential beta minimizing ||c2 - d1^T @ beta|| under L1 norm."""
    _validate_real_mapping(face_values, "face_values")
    faces = network.faces or ()
    if not faces:
        return GaugeFixResult.from_dicts(
            residual_size=0.0, residual={}, potentials={}, is_pure_gauge=True
        )
    d1 = build_face_boundary(network)
    c2 = np.array([face_values.get(f, 0.0) for f in faces], dtype=float)
    if not (np.all(np.isfinite(c2)) and np.all(np.isfinite(d1))):
        raise ValueError("face_values and boundary matrix must contain finite values")
    beta, residual_vec, size = _solve_l1_lp(d1.T, c2)
    residual = {f: float(residual_vec[j]) for j, f in enumerate(faces)}
    pots = {e: float(beta[i]) for i, e in enumerate(network.edges)}
    return GaugeFixResult.from_dicts(
        residual_size=size, residual=residual, potentials=pots, is_pure_gauge=size < 1e-8
    )


def residual_after_gauge_fix(
    network: Network,
    edge_values: Mapping[tuple[Any, Any], float],
    method: str = "l1",
) -> GaugeFixResult:
    """Extract potential field alpha minimizing ||h - d0 @ alpha|| under L1 or L2 norm."""
    if method not in ("l1", "l2"):
        raise ValueError(f"Unknown gauge-fix method {method!r}; expected 'l1' or 'l2'")
    _validate_real_mapping(edge_values, "edge_values")
    if not network.edges:
        return GaugeFixResult.from_dicts(
            residual_size=0.0, residual={}, potentials={}, is_pure_gauge=True
        )
    d0, node_idx = build_incidence(network)
    h = np.array([edge_values.get(e, 0.0) for e in network.edges], dtype=float)
    if not (np.all(np.isfinite(h)) and np.all(np.isfinite(d0))):
        raise ValueError("edge_values and incidence matrix must contain finite values")
    if method == "l1":
        alpha, residual_vec, size = _solve_l1_lp(d0, h)
    else:
        alpha, _, _, _ = np.linalg.lstsq(d0, h, rcond=None)
        residual_vec = h - d0 @ alpha
        size = float(np.linalg.norm(residual_vec))
    residual = {e: float(residual_vec[i]) for i, e in enumerate(network.edges)}
    pots = {n: float(alpha[node_idx[n]]) for n in network.nodes}
    return GaugeFixResult.from_dicts(
        residual_size=size, residual=residual, potentials=pots, is_pure_gauge=size < 1e-8
    )


def multi_cycle_l1_joint(
    network: Network,
    edge_values: Mapping[tuple[Any, Any], float],
) -> dict[str, Any]:
    """Joint multi-cycle L1 descent minimizing ||h - d0 @ alpha - d1 @ beta||_1."""
    _validate_real_mapping(edge_values, "edge_values")
    if not network.edges:
        return {
            "residual_size": 0.0,
            "residual": {},
            "potentials": {},
            "cycle_coeffs": {},
            "is_zero": True,
        }
    faces = network.faces or ()
    if not faces:
        res = residual_after_gauge_fix(network, edge_values, method="l1")
        return {
            "residual_size": res.residual_size,
            "residual": dict(res.residual),
            "potentials": dict(res.potentials),
            "cycle_coeffs": {},
            "is_zero": res.residual_size < 1e-8,
        }

    d0, node_idx = build_incidence(network)
    d1 = build_face_boundary(network)
    n_v, n_f = len(network.nodes), len(faces)
    h = np.array([edge_values.get(e, 0.0) for e in network.edges], dtype=float)
    if not (np.all(np.isfinite(h)) and np.all(np.isfinite(d0)) and np.all(np.isfinite(d1))):
        raise ValueError("edge_values and incidence/boundary matrices must contain finite values")
    joint_coeffs, residual_vec, size = _solve_l1_lp(np.hstack([d0, d1]), h)
    alpha = joint_coeffs[:n_v]
    beta = joint_coeffs[n_v : n_v + n_f]
    return {
        "residual_size": size,
        "residual": {e: float(residual_vec[i]) for i, e in enumerate(network.edges)},
        "potentials": {n: float(alpha[node_idx[n]]) for n in network.nodes},
        "cycle_coeffs": {f: float(beta[j]) for j, f in enumerate(faces)},
        "is_zero": size < 1e-8,
    }


def _solve_vector_gauge_l1(
    d0: np.ndarray, h_mat: np.ndarray, n_v: int, k_dim: int
) -> np.ndarray:
    if n_v == 0:
        return np.zeros((0, k_dim), dtype=float)

    def objective(x_flat: np.ndarray) -> float:
        alpha = x_flat.reshape((n_v, k_dim))
        return float(np.sum(np.linalg.norm(h_mat - d0 @ alpha, axis=1)))

    opt_res = minimize(objective, np.zeros(n_v * k_dim), method="BFGS")
    if opt_res.x is None or not np.all(np.isfinite(opt_res.x)):
        raise RuntimeError(f"Vector gauge-fix optimizer failed: {opt_res.message}")
    return np.asarray(opt_res.x, dtype=float).reshape((n_v, k_dim))


def vector_residual_after_gauge_fix(
    network: Network,
    vector_edge_values: Mapping[tuple[Any, Any], np.ndarray],
    method: str = "so_k_l2",
) -> dict[str, Any]:
    """Extract vector potential field alpha minimizing edge residuals under SO(k) norms."""
    if method not in ("so_k_l2", "so_k_l1"):
        raise ValueError(
            f"Unknown vector gauge-fix method {method!r}; expected 'so_k_l2' or 'so_k_l1'"
        )
    _validate_vector_mapping(vector_edge_values)
    if not network.edges:
        return {"residual_size": 0.0, "residual": {}, "potentials": {}, "is_pure_gauge": True}
    if not vector_edge_values:
        return {
            "residual_size": 0.0,
            "residual": {e: np.zeros(0, dtype=float) for e in network.edges},
            "potentials": {n: np.zeros(0, dtype=float) for n in network.nodes},
            "is_pure_gauge": True,
        }
    d0, node_idx = build_incidence(network)
    n_v, n_e = len(network.nodes), len(network.edges)
    k_dim = len(next(iter(vector_edge_values.values())))
    if k_dim == 0:
        return {
            "residual_size": 0.0,
            "residual": {e: np.zeros(0, dtype=float) for e in network.edges},
            "potentials": {n: np.zeros(0, dtype=float) for n in network.nodes},
            "is_pure_gauge": True,
        }
    h_mat = np.zeros((n_e, k_dim))
    for i, e in enumerate(network.edges):
        h_mat[i, :] = vector_edge_values.get(e, np.zeros(k_dim))

    if not (np.all(np.isfinite(h_mat)) and np.all(np.isfinite(d0))):
        raise ValueError("vector_edge_values and incidence matrix must contain finite entries")

    if method == "so_k_l2":
        alpha_mat, _, _, _ = np.linalg.lstsq(d0, h_mat, rcond=None)
    else:
        alpha_mat = _solve_vector_gauge_l1(d0, h_mat, n_v, k_dim)

    residual_mat = h_mat - d0 @ alpha_mat
    size = float(np.sum(np.linalg.norm(residual_mat, axis=1)))
    return {
        "residual_size": size,
        "residual": {e: residual_mat[i, :] for i, e in enumerate(network.edges)},
        "potentials": {n: alpha_mat[node_idx[n], :] for n in network.nodes},
        "is_pure_gauge": size < 1e-8,
    }


__all__ = [
    "GaugeFixResult",
    "multi_cycle_l1_joint",
    "residual_after_gauge_fix",
    "residual_c2_after_gauge_fix",
    "vector_residual_after_gauge_fix",
]
