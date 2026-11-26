"""Immutable primal/dual L1 obstruction certificates and exact-rational verifier.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

import numpy as np
from numpy.typing import NDArray

from gr_l1.domain.cochain.l1_seminorm import EdgeCochain, canonical_float_array_hash_key
from gr_l1.domain.result import DomainError, Err, Ok, Result


def _freeze_array(arr: NDArray[np.float64]) -> NDArray[np.float64]:
    frozen = np.array(arr, dtype=np.float64, copy=True)
    frozen.setflags(write=False)
    return frozen


def _array_hash_key(arr: NDArray[np.float64] | None) -> tuple[object, ...] | None:
    return canonical_float_array_hash_key(arr)


def _arrays_equal(left: NDArray[np.float64] | None, right: NDArray[np.float64] | None) -> bool:
    if left is None or right is None:
        return left is right
    return bool(np.array_equal(left, right))


@dataclass(frozen=True, slots=True)
class DivergenceFreeDual:
    """Dual witness phi for the weighted L1 obstruction problem."""

    values: NDArray[np.float64]
    weights: NDArray[np.float64] | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "values", _freeze_array(self.values))
        if self.weights is not None:
            object.__setattr__(self, "weights", _freeze_array(self.weights))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DivergenceFreeDual):
            return False
        return bool(np.array_equal(self.values, other.values)) and _arrays_equal(
            self.weights, other.weights
        )

    def __hash__(self) -> int:
        return hash((_array_hash_key(self.values), _array_hash_key(self.weights)))

    @classmethod
    def try_create(
        cls,
        B: NDArray[np.float64],
        values: NDArray[np.float64],
        tol: float = 1e-7,
        weights: NDArray[np.float64] | None = None,
    ) -> Result[DivergenceFreeDual, DomainError]:
        """Validate divergence-free and box constraints, returning an explicit ROP Result."""
        b_arr = np.asarray(B, dtype=np.float64)
        v_arr = np.asarray(values, dtype=np.float64)
        if b_arr.ndim != 2 or v_arr.ndim != 1 or b_arr.shape[0] != v_arr.shape[0]:
            return Err(
                DomainError("SHAPE_MISMATCH", "B rows must match dual vector length"),
                refusal=True,
            )
        div = b_arr.T @ v_arr
        if np.any(np.abs(div) > tol):
            max_div = float(np.max(np.abs(div)))
            return Err(
                DomainError(
                    "NON_ZERO_DIVERGENCE",
                    f"dual witness is not divergence-free. Max div: {max_div}",
                ),
                refusal=True,
            )
        w = np.ones_like(v_arr) if weights is None else np.asarray(weights, dtype=np.float64)
        if w.shape != v_arr.shape:
            return Err(
                DomainError(
                    "WEIGHTS_SHAPE_MISMATCH",
                    f"weights shape {w.shape} does not match dual values shape {v_arr.shape}",
                ),
                refusal=True,
            )
        if np.any(np.abs(v_arr) > w + tol):
            max_excess = float(np.max(np.abs(v_arr) - w))
            return Err(
                DomainError(
                    "DUAL_BOX_VIOLATION",
                    f"dual witness violates per-edge box ||phi_e|| <= w_e "
                    f"(max excess: {max_excess})",
                ),
                refusal=True,
            )
        return Ok(cls(v_arr, None if weights is None else w))

    @classmethod
    def create(
        cls,
        B: NDArray[np.float64],
        values: NDArray[np.float64],
        tol: float = 1e-7,
        weights: NDArray[np.float64] | None = None,
    ) -> DivergenceFreeDual:
        res = cls.try_create(B=B, values=values, tol=tol, weights=weights)
        if isinstance(res, Err):
            raise ValueError(res.error.message)
        return res.value

    def pairing(self, omega: EdgeCochain) -> float:
        """Evaluate the dual objective <phi, omega>."""
        return float(np.dot(self.values, omega.values))

    def is_feasible(self, B: NDArray[np.float64], tol: float = 1e-7) -> bool:
        """Re-check dual feasibility from B (divergence-free + per-edge box)."""
        div = B.T @ self.values
        if np.any(np.abs(div) > tol):
            return False
        w = np.ones_like(self.values) if self.weights is None else self.weights
        return bool(not np.any(np.abs(self.values) > w + tol))


@dataclass(frozen=True, slots=True)
class PhiCertificate:
    """Checkable primal/dual certificate for Phi1 = min_f ||omega - B f||_{1,w}."""

    phi1: float
    residual: EdgeCochain
    dual: DivergenceFreeDual
    dual_value: float
    B: NDArray[np.float64] | None = None
    tol: float = 1e-6
    weights: NDArray[np.float64] | None = None
    omega: EdgeCochain | None = None

    def __post_init__(self) -> None:
        if self.B is not None:
            object.__setattr__(self, "B", _freeze_array(self.B))
        if self.weights is not None:
            object.__setattr__(self, "weights", _freeze_array(self.weights))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, PhiCertificate):
            return False
        return (
            self.phi1 == other.phi1
            and self.residual == other.residual
            and self.dual == other.dual
            and self.dual_value == other.dual_value
            and self.tol == other.tol
            and _arrays_equal(self.B, other.B)
            and _arrays_equal(self.weights, other.weights)
            and self.omega == other.omega
        )

    def __hash__(self) -> int:
        return hash(
            (
                self.phi1,
                self.residual,
                self.dual,
                self.dual_value,
                self.tol,
                _array_hash_key(self.B),
                _array_hash_key(self.weights),
                self.omega,
            )
        )

    def _objectives_match_witnesses(self, tol: float) -> bool:
        if not (math.isfinite(self.phi1) and math.isfinite(self.dual_value)):
            return False
        recomputed_phi1 = self.residual.l1_norm(self.weights)
        recomputed_dual = self.dual.pairing(self.residual)
        if abs(self.phi1 - recomputed_phi1) > tol or abs(self.dual_value - recomputed_dual) > tol:
            return False
        if self.omega is not None:
            if self.omega.values.shape != self.residual.values.shape:
                return False
            if abs(self.dual.pairing(self.omega) - self.dual_value) > tol:
                return False
        return True

    def verify(self, tol: float | None = None) -> bool:
        """Verify dual feasibility, recomputed objectives, weak-duality direction, and gap."""
        t = self.tol if tol is None else tol
        if self.B is None or not math.isfinite(t) or t <= 0.0:
            return False
        if not _arrays_equal(self.dual.weights, self.weights):
            return False
        if not self.dual.is_feasible(self.B, tol=max(t, 1e-7)):
            return False
        if not self._objectives_match_witnesses(t):
            return False
        gap = self.phi1 - self.dual_value
        if self.dual_value > self.phi1 + t:
            return False
        return bool(abs(gap) <= t)

    @property
    def certified(self) -> bool:
        return self.verify()

    @property
    def is_certified(self) -> bool:
        return self.verify()

    @property
    def duality_gap(self) -> float:
        return float(self.phi1 - self.dual_value)


def _to_fraction(val: object, label: str) -> Result[Fraction, DomainError]:
    if isinstance(val, bool):
        return Err(DomainError("BOOLEAN_SCALAR", f"{label} contains boolean scalar"), refusal=True)
    if isinstance(val, (int, Fraction)):
        return Ok(Fraction(val))
    return Err(
        DomainError(
            "NON_EXACT_SCALAR",
            f"{label} requires exact int or Fraction, got {type(val).__name__}",
        ),
        refusal=True,
    )


def _parse_dual_vector(y: Sequence[object]) -> Result[list[Fraction], DomainError]:
    y_q: list[Fraction] = []
    for idx, val in enumerate(y):
        conv = _to_fraction(val, f"y[{idx}]")
        if isinstance(conv, Err):
            return conv
        if abs(conv.value) > 1:
            return Err(
                DomainError("DUAL_BOX_VIOLATION", f"|y[{idx}]| = {abs(conv.value)} > 1"),
                refusal=True,
            )
        y_q.append(conv.value)
    return Ok(y_q)


def _parse_fraction_matrix(
    d0: Sequence[Sequence[object]],
) -> Result[list[list[Fraction]], DomainError]:
    if not d0:
        return Ok([])
    n = len(d0[0])
    rows_q: list[list[Fraction]] = []
    for row_idx, row in enumerate(d0):
        if len(row) != n:
            return Err(
                DomainError("RAGGED_MATRIX", f"d0 row {row_idx} has ragged length"),
                refusal=True,
            )
        parsed_row: list[Fraction] = []
        for col_idx, raw in enumerate(row):
            cell = _to_fraction(raw, f"d0[{row_idx}][{col_idx}]")
            if isinstance(cell, Err):
                return cell
            parsed_row.append(cell.value)
        rows_q.append(parsed_row)
    return Ok(rows_q)


def verify_exact_dual_witness(
    d0: Sequence[Sequence[object]],
    y: Sequence[object],
) -> Result[None, DomainError]:
    """Verify exact rational dual feasibility: d0^T y == 0 and |y_i| <= 1."""
    if len(y) != len(d0):
        return Err(
            DomainError("SHAPE_MISMATCH", f"dual witness len {len(y)} != d0 rows {len(d0)}"),
            refusal=True,
        )
    y_res = _parse_dual_vector(y)
    if isinstance(y_res, Err):
        return y_res
    d0_res = _parse_fraction_matrix(d0)
    if isinstance(d0_res, Err):
        return d0_res

    y_q = y_res.value
    d0_q = d0_res.value
    if not d0_q:
        return Ok(None)
    for col in range(len(d0_q[0])):
        div = sum((d0_q[row_idx][col] * y_q[row_idx] for row_idx in range(len(d0_q))), Fraction(0))
        if div != 0:
            return Err(
                DomainError("NON_ZERO_DIVERGENCE", f"(d0^T y)[{col}] = {div} != 0"),
                refusal=True,
            )
    return Ok(None)


__all__ = [
    "DivergenceFreeDual",
    "PhiCertificate",
    "verify_exact_dual_witness",
]
