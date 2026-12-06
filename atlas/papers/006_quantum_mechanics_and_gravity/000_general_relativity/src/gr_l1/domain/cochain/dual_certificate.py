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


def _all_finite(arr: NDArray[np.float64]) -> bool:
    return bool(np.all(np.isfinite(arr)))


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


def _coerce_real_array_result(
    value: object, name: str
) -> Result[NDArray[np.float64], DomainError]:
    if _contains_bool(value):
        return Err(
            DomainError("BOOLEAN_INPUT", f"{name} must not contain boolean values"),
            refusal=True,
        )
    try:
        arr = np.asarray(value, dtype=np.float64)
    except (TypeError, ValueError):
        return Err(
            DomainError("NON_FINITE_INPUT", f"{name} must contain finite real values"),
            refusal=True,
        )
    return Ok(arr)


def _is_valid_tol(tol: object, *, allow_zero: bool) -> bool:
    if isinstance(tol, (bool, np.bool_)) or not isinstance(
        tol, (int, float, np.integer, np.floating, Fraction)
    ):
        return False
    if not math.isfinite(tol):
        return False
    return bool(tol >= 0.0 if allow_zero else tol > 0.0)


def _resolve_weights(
    weights: NDArray[np.float64] | None,
    template: NDArray[np.float64],
) -> Result[NDArray[np.float64], DomainError]:
    if weights is None:
        w = np.ones_like(template)
    else:
        w_res = _coerce_real_array_result(weights, "weights")
        if isinstance(w_res, Err):
            return w_res
        w = w_res.value
    if w.shape != template.shape:
        return Err(
            DomainError(
                "WEIGHTS_SHAPE_MISMATCH",
                f"weights shape {w.shape} does not match dual values shape {template.shape}",
            ),
            refusal=True,
        )
    if not _all_finite(w):
        return Err(
            DomainError("NON_FINITE_INPUT", "weights contain NaN or Inf values"),
            refusal=True,
        )
    if np.any(w <= 0.0):
        return Err(
            DomainError("NON_POSITIVE_WEIGHTS", "weights must be strictly positive"),
            refusal=True,
        )
    return Ok(w)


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
        if not _is_valid_tol(tol, allow_zero=True):
            return Err(
                DomainError("INVALID_TOLERANCE", "tol must be finite and non-negative"),
                refusal=True,
            )
        b_res = _coerce_real_array_result(B, "B")
        if isinstance(b_res, Err):
            return b_res
        v_res = _coerce_real_array_result(values, "values")
        if isinstance(v_res, Err):
            return v_res
        b_arr = b_res.value
        v_arr = v_res.value
        if b_arr.ndim != 2 or v_arr.ndim != 1 or b_arr.shape[0] != v_arr.shape[0]:
            return Err(
                DomainError("SHAPE_MISMATCH", "B rows must match dual vector length"),
                refusal=True,
            )
        if not (_all_finite(b_arr) and _all_finite(v_arr)):
            return Err(
                DomainError("NON_FINITE_INPUT", "B and dual values must be finite"),
                refusal=True,
            )
        w_res = _resolve_weights(weights, v_arr)
        if isinstance(w_res, Err):
            return w_res
        w = w_res.value
        div = b_arr.T @ v_arr
        if not _all_finite(div) or np.any(np.abs(div) > tol):
            max_div = float(np.max(np.abs(div))) if div.size else 0.0
            return Err(
                DomainError(
                    "NON_ZERO_DIVERGENCE",
                    f"dual witness is not divergence-free. Max div: {max_div}",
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
        """Re-check dual feasibility from B (finiteness + divergence-free + per-edge box)."""
        if not _is_valid_tol(tol, allow_zero=True):
            return False
        b_res = _coerce_real_array_result(B, "B")
        if isinstance(b_res, Err):
            return False
        b_arr = b_res.value
        if b_arr.ndim != 2 or self.values.ndim != 1 or b_arr.shape[0] != self.values.shape[0]:
            return False
        if not (_all_finite(b_arr) and _all_finite(self.values)):
            return False
        w = np.ones_like(self.values) if self.weights is None else self.weights
        if w.shape != self.values.shape or not _all_finite(w) or np.any(w <= 0.0):
            return False
        div = b_arr.T @ self.values
        if not _all_finite(div) or np.any(np.abs(div) > tol):
            return False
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
    alpha: NDArray[np.float64] | None = None

    def __post_init__(self) -> None:
        if self.B is not None:
            object.__setattr__(self, "B", _freeze_array(self.B))
        if self.weights is not None:
            object.__setattr__(self, "weights", _freeze_array(self.weights))
        if self.alpha is not None:
            object.__setattr__(self, "alpha", _freeze_array(self.alpha))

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
            and _arrays_equal(self.alpha, other.alpha)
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
                _array_hash_key(self.alpha),
            )
        )

    def _primal_witness_matches(self, tol: float) -> bool:
        if self.B is None or self.omega is None or self.alpha is None:
            return False
        if (
            self.B.ndim != 2
            or self.omega.values.ndim != 1
            or self.residual.values.ndim != 1
            or self.alpha.ndim != 1
        ):
            return False
        if (
            self.B.shape[0] != self.omega.values.shape[0]
            or self.residual.values.shape != self.omega.values.shape
            or self.alpha.shape != (self.B.shape[1],)
        ):
            return False
        if not (
            _all_finite(self.B)
            and _all_finite(self.omega.values)
            and _all_finite(self.residual.values)
            and _all_finite(self.alpha)
            and _all_finite(self.dual.values)
        ):
            return False
        if self.weights is not None and (
            self.weights.shape != self.omega.values.shape
            or not _all_finite(self.weights)
            or bool(np.any(self.weights <= 0.0))
        ):
            return False
        expected_residual = self.omega.values - self.B @ self.alpha
        if not _all_finite(expected_residual):
            return False
        if expected_residual.size == 0:
            return True
        return float(np.max(np.abs(self.residual.values - expected_residual))) <= tol

    def _objectives_match_witnesses(self, tol: float) -> bool:
        if (
            isinstance(self.phi1, (bool, np.bool_))
            or isinstance(self.dual_value, (bool, np.bool_))
            or not (math.isfinite(self.phi1) and math.isfinite(self.dual_value))
            or self.omega is None
        ):
            return False
        recomputed_phi1 = self.residual.l1_norm(self.weights)
        recomputed_dual = self.dual.pairing(self.residual)
        recomputed_omega_dual = self.dual.pairing(self.omega)
        if not (
            math.isfinite(recomputed_phi1)
            and math.isfinite(recomputed_dual)
            and math.isfinite(recomputed_omega_dual)
        ):
            return False
        if abs(self.phi1 - recomputed_phi1) > tol or abs(self.dual_value - recomputed_dual) > tol:
            return False
        return abs(recomputed_omega_dual - self.dual_value) <= tol

    def verify(self, tol: float | None = None) -> bool:
        """Verify primal repair, dual feasibility, recomputed objectives, and zero gap."""
        t = self.tol if tol is None else tol
        if self.B is None or not _is_valid_tol(t, allow_zero=False):
            return False
        if not _arrays_equal(self.dual.weights, self.weights):
            return False
        if not self._primal_witness_matches(t):
            return False
        if not self.dual.is_feasible(self.B, tol=t):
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
    if isinstance(val, (bool, np.bool_)):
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


def _parse_fraction_vector(
    values: Sequence[object], label: str
) -> Result[list[Fraction], DomainError]:
    out: list[Fraction] = []
    for idx, val in enumerate(values):
        conv = _to_fraction(val, f"{label}[{idx}]")
        if isinstance(conv, Err):
            return conv
        out.append(conv.value)
    return Ok(out)


def _parse_exact_weights(
    weights: Sequence[object] | None, m: int
) -> Result[list[Fraction], DomainError]:
    if weights is None:
        return Ok([Fraction(1)] * m)
    if len(weights) != m:
        return Err(
            DomainError("SHAPE_MISMATCH", f"weights len {len(weights)} != d0 rows {m}"),
            refusal=True,
        )
    parsed = _parse_fraction_vector(weights, "weights")
    if isinstance(parsed, Err):
        return parsed
    for idx, val in enumerate(parsed.value):
        if val <= 0:
            return Err(
                DomainError("NON_POSITIVE_WEIGHTS", f"weights[{idx}] must be > 0, got {val}"),
                refusal=True,
            )
    return parsed


def _parse_dual_vector(
    y: Sequence[object], weights_q: list[Fraction]
) -> Result[list[Fraction], DomainError]:
    y_res = _parse_fraction_vector(y, "y")
    if isinstance(y_res, Err):
        return y_res
    for idx, val in enumerate(y_res.value):
        if abs(val) > weights_q[idx]:
            return Err(
                DomainError(
                    "DUAL_BOX_VIOLATION",
                    f"|y[{idx}]| = {abs(val)} > {weights_q[idx]}",
                ),
                refusal=True,
            )
    return y_res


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
        parsed_row = _parse_fraction_vector(row, f"d0[{row_idx}]")
        if isinstance(parsed_row, Err):
            return parsed_row
        rows_q.append(parsed_row.value)
    return Ok(rows_q)


def verify_exact_dual_witness(
    d0: Sequence[Sequence[object]],
    y: Sequence[object],
    weights: Sequence[object] | None = None,
) -> Result[None, DomainError]:
    """Verify exact rational dual feasibility: d0^T y == 0 and |y_i| <= w_i."""
    if len(y) != len(d0):
        return Err(
            DomainError("SHAPE_MISMATCH", f"dual witness len {len(y)} != d0 rows {len(d0)}"),
            refusal=True,
        )
    w_res = _parse_exact_weights(weights, len(d0))
    if isinstance(w_res, Err):
        return w_res
    y_res = _parse_dual_vector(y, w_res.value)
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


def _parse_primal_dual_inputs(
    d0: Sequence[Sequence[object]],
    omega: Sequence[object],
    alpha: Sequence[object],
    witness: Sequence[object],
    weights: Sequence[object] | None,
) -> Result[
    tuple[list[list[Fraction]], list[Fraction], list[Fraction], list[Fraction], list[Fraction]],
    DomainError,
]:
    d0_res = _parse_fraction_matrix(d0)
    if isinstance(d0_res, Err):
        return d0_res
    d0_q = d0_res.value
    m = len(d0_q)
    n = len(d0_q[0]) if m > 0 else 0
    if len(omega) != m:
        return Err(
            DomainError("SHAPE_MISMATCH", f"omega len {len(omega)} != d0 rows {m}"),
            refusal=True,
        )
    if len(alpha) != n:
        return Err(
            DomainError("SHAPE_MISMATCH", f"alpha len {len(alpha)} != d0 cols {n}"),
            refusal=True,
        )
    omega_res = _parse_fraction_vector(omega, "omega")
    if isinstance(omega_res, Err):
        return omega_res
    alpha_res = _parse_fraction_vector(alpha, "alpha")
    if isinstance(alpha_res, Err):
        return alpha_res
    w_res = _parse_exact_weights(weights, m)
    if isinstance(w_res, Err):
        return w_res
    y_res = _parse_fraction_vector(witness, "witness")
    if isinstance(y_res, Err):
        return y_res
    return Ok((d0_q, omega_res.value, alpha_res.value, y_res.value, w_res.value))


def verify_exact_primal_dual_certificate(
    d0: Sequence[Sequence[object]],
    omega: Sequence[object],
    alpha: Sequence[object],
    witness: Sequence[object],
    weights: Sequence[object] | None = None,
) -> Result[Fraction, DomainError]:
    """Verify exact rational primal/dual certificate and return certified objective."""
    dual_res = verify_exact_dual_witness(d0, witness, weights=weights)
    if isinstance(dual_res, Err):
        return dual_res
    parsed = _parse_primal_dual_inputs(d0, omega, alpha, witness, weights)
    if isinstance(parsed, Err):
        return parsed
    d0_q, omega_q, alpha_q, y_q, w_q = parsed.value
    m = len(d0_q)
    n = len(d0_q[0]) if m > 0 else 0
    residual_q = [
        omega_q[i] - sum((d0_q[i][j] * alpha_q[j] for j in range(n)), Fraction(0))
        for i in range(m)
    ]
    primal_obj = sum((w_q[i] * abs(r) for i, r in enumerate(residual_q)), Fraction(0))
    dual_obj = sum((y_q[i] * omega_q[i] for i in range(m)), Fraction(0))
    if primal_obj != dual_obj:
        return Err(
            DomainError(
                "NON_ZERO_DUALITY_GAP",
                f"primal objective {primal_obj} != dual objective {dual_obj}",
            ),
            refusal=True,
        )
    return Ok(primal_obj)


__all__ = [
    "DivergenceFreeDual",
    "PhiCertificate",
    "verify_exact_dual_witness",
    "verify_exact_primal_dual_certificate",
]
