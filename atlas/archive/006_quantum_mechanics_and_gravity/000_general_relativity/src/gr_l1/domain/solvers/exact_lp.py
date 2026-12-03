"""Pure-Python exact rational L1 quotient solver using Fraction simplex.

Zero numpy/scipy dependencies. AuthorityEffect: None.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.result import DomainError, Err, Ok, Result


@dataclass(frozen=True, slots=True)
class ExactL1Result:
    """Immutable exact rational result of L1 quotient minimization."""

    primal_obj: Fraction
    dual_obj: Fraction
    duality_gap: Fraction
    is_closed: bool
    is_certified: bool
    primal_alpha: tuple[Fraction, ...]
    primal_residual: tuple[Fraction, ...]
    dual_witness: tuple[Fraction, ...]
    authority_effect: str = "None"
    weights: tuple[Fraction, ...] | None = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ExactL1Result):
            return False
        return (
            self.primal_obj,
            self.dual_obj,
            self.duality_gap,
            self.is_closed,
            self.is_certified,
            self.primal_alpha,
            self.primal_residual,
            self.dual_witness,
            self.authority_effect,
            self.weights,
        ) == (
            other.primal_obj,
            other.dual_obj,
            other.duality_gap,
            other.is_closed,
            other.is_certified,
            other.primal_alpha,
            other.primal_residual,
            other.dual_witness,
            other.authority_effect,
            other.weights,
        )

    def __hash__(self) -> int:
        return hash(
            (
                self.primal_obj,
                self.dual_obj,
                self.duality_gap,
                self.is_closed,
                self.is_certified,
                self.primal_alpha,
                self.primal_residual,
                self.dual_witness,
                self.authority_effect,
                self.weights,
            )
        )

    def to_dict(self) -> dict[str, object]:
        return {
            "primal_obj": str(self.primal_obj),
            "dual_obj": str(self.dual_obj),
            "duality_gap": str(self.duality_gap),
            "is_closed": self.is_closed,
            "is_certified": self.is_certified,
            "primal_alpha": [str(x) for x in self.primal_alpha],
            "primal_residual": [str(x) for x in self.primal_residual],
            "dual_witness": [str(x) for x in self.dual_witness],
            "authority_effect": self.authority_effect,
            "weights": None if self.weights is None else [str(w) for w in self.weights],
        }


def _to_fraction(value: object, label: str) -> Fraction:
    if isinstance(value, bool):
        raise ValueError(f"{label} contains boolean scalar {value!r}")
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError(f"{label} contains non-finite float {value!r}")
        return Fraction(value)
    if isinstance(value, (int, str, Fraction)):
        return Fraction(value)
    raise ValueError(f"{label} contains unsupported scalar type {type(value).__name__}")


def _validate_weights(
    weights: Sequence[object] | None,
    m: int,
) -> Result[list[Fraction] | None, DomainError]:
    if weights is None:
        return Ok(None)
    if len(weights) != m:
        return Err(
            DomainError("SHAPE_MISMATCH", f"weights len {len(weights)} != d0 rows {m}"),
            refusal=True,
        )
    try:
        weights_q = [_to_fraction(val, f"weights[{i}]") for i, val in enumerate(weights)]
    except (ValueError, ZeroDivisionError, OverflowError) as exc:
        return Err(DomainError("INVALID_SCALAR", str(exc)), refusal=True)
    for i, val in enumerate(weights_q):
        if val <= 0:
            return Err(
                DomainError("NON_POSITIVE_WEIGHTS", f"weights[{i}] must be > 0, got {val}"),
                refusal=True,
            )
    return Ok(weights_q)


def _validate_inputs(
    omega: Sequence[object],
    d0: Sequence[Sequence[object]],
    weights: Sequence[object] | None = None,
) -> Result[tuple[list[Fraction], list[list[Fraction]], list[Fraction] | None], DomainError]:
    m = len(d0)
    if len(omega) != m:
        return Err(
            DomainError("SHAPE_MISMATCH", f"omega len {len(omega)} != d0 rows {m}"),
            refusal=True,
        )
    try:
        omega_q = [_to_fraction(val, f"omega[{i}]") for i, val in enumerate(omega)]
    except (ValueError, ZeroDivisionError, OverflowError) as exc:
        return Err(DomainError("INVALID_SCALAR", str(exc)), refusal=True)

    w_res = _validate_weights(weights, m)
    if isinstance(w_res, Err):
        return w_res
    weights_q = w_res.value

    if m == 0:
        return Ok((omega_q, [], weights_q))

    n = len(d0[0])
    d0_q: list[list[Fraction]] = []
    for i, row in enumerate(d0):
        if len(row) != n:
            return Err(
                DomainError("RAGGED_MATRIX", f"d0 row {i} has len {len(row)} != {n}"),
                refusal=True,
            )
        try:
            d0_q.append([_to_fraction(val, f"d0[{i}][{j}]") for j, val in enumerate(row)])
        except (ValueError, ZeroDivisionError, OverflowError) as exc:
            return Err(DomainError("INVALID_SCALAR", str(exc)), refusal=True)
    return Ok((omega_q, d0_q, weights_q))


def _eliminate_pivot_row(
    matrix: list[list[Fraction]],
    pivot_row: int,
    pivot_col: int,
    ncols_total: int,
) -> None:
    p_val = matrix[pivot_row][pivot_col]
    matrix[pivot_row] = [val / p_val for val in matrix[pivot_row]]
    for i, row in enumerate(matrix):
        if i != pivot_row and row[pivot_col] != 0:
            factor = row[pivot_col]
            matrix[i] = [row[k] - factor * matrix[pivot_row][k] for k in range(ncols_total)]


def _exact_solve_q(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction] | None:
    """Solve A x = b over Fraction using Gauss-Jordan elimination (free vars = 0)."""
    nrows = len(A)
    if nrows == 0:
        return []
    ncols = len(A[0])
    matrix = [[A[i][j] for j in range(ncols)] + [b[i]] for i in range(nrows)]
    pivot_cols: list[tuple[int, int]] = []
    r = 0
    for c in range(ncols):
        pivot_r = next((i for i in range(r, nrows) if matrix[i][c] != 0), None)
        if pivot_r is None:
            continue
        matrix[r], matrix[pivot_r] = matrix[pivot_r], matrix[r]
        _eliminate_pivot_row(matrix, r, c, ncols + 1)
        pivot_cols.append((r, c))
        r += 1
        if r == nrows:
            break
    if any(matrix[i][-1] != 0 for i in range(r, nrows)):
        return None
    sol = [Fraction(0)] * ncols
    for row_idx, col_idx in pivot_cols:
        sol[col_idx] = matrix[row_idx][-1]
    return sol


class _SimplexTableau:
    """Mutable working tableau for Bland simplex iterations."""

    __slots__ = ("basis", "init_basis_cols", "m", "n", "rc", "rhs", "row_signs", "rows")

    def __init__(
        self,
        rows: list[list[Fraction]],
        rhs: list[Fraction],
        rc: list[Fraction],
        basis: list[int],
        row_signs: list[int],
        init_basis_cols: list[int],
        n: int,
        m: int,
    ) -> None:
        self.rows = rows
        self.rhs = rhs
        self.rc = rc
        self.basis = basis
        self.row_signs = row_signs
        self.init_basis_cols = init_basis_cols
        self.n = n
        self.m = m


def _build_initial_tableau(
    d0_q: list[list[Fraction]],
    omega_q: list[Fraction],
    weights_q: list[Fraction],
) -> _SimplexTableau:
    m = len(d0_q)
    n = len(d0_q[0]) if m > 0 else 0
    total_vars = 2 * n + 2 * m
    rows: list[list[Fraction]] = []
    rhs: list[Fraction] = []
    row_signs: list[int] = []
    basis: list[int] = []
    init_basis_cols: list[int] = []

    for i in range(m):
        s_i = 1 if omega_q[i] >= 0 else -1
        row_signs.append(s_i)
        rhs.append(omega_q[i] * s_i)
        r_vec = [Fraction(0)] * total_vars
        for j in range(n):
            val = d0_q[i][j] * s_i
            r_vec[j] = val
            r_vec[n + j] = -val
        r_plus_col = 2 * n + i
        r_minus_col = 2 * n + m + i
        r_vec[r_plus_col] = Fraction(s_i)
        r_vec[r_minus_col] = Fraction(-s_i)
        rows.append(r_vec)
        init_col = r_plus_col if s_i == 1 else r_minus_col
        basis.append(init_col)
        init_basis_cols.append(init_col)

    rc = [Fraction(0)] * (2 * n) + list(weights_q) + list(weights_q)
    for i, r_vec in enumerate(rows):
        w_i = weights_q[i]
        for col in range(total_vars):
            rc[col] -= w_i * r_vec[col]
    return _SimplexTableau(
        rows=rows,
        rhs=rhs,
        rc=rc,
        basis=basis,
        row_signs=row_signs,
        init_basis_cols=init_basis_cols,
        n=n,
        m=m,
    )


def _select_entering_bland(rc: list[Fraction]) -> int | None:
    for col, val in enumerate(rc):
        if val < 0:
            return col
    return None


def _select_leaving_bland(tab: _SimplexTableau, enter_col: int) -> int | None:
    best_row: int | None = None
    best_ratio: Fraction | None = None
    for i, r_vec in enumerate(tab.rows):
        a_ie = r_vec[enter_col]
        if a_ie <= 0:
            continue
        ratio = tab.rhs[i] / a_ie
        if (
            best_ratio is None
            or ratio < best_ratio
            or (ratio == best_ratio and best_row is not None and tab.basis[i] < tab.basis[best_row])
        ):
            best_ratio = ratio
            best_row = i
    return best_row


def _pivot_tableau(tab: _SimplexTableau, leave_row: int, enter_col: int) -> None:
    piv = tab.rows[leave_row][enter_col]
    tab.rows[leave_row] = [val / piv for val in tab.rows[leave_row]]
    tab.rhs[leave_row] /= piv

    p_row = tab.rows[leave_row]
    p_rhs = tab.rhs[leave_row]
    for i, r_vec in enumerate(tab.rows):
        if i != leave_row and r_vec[enter_col] != 0:
            factor = r_vec[enter_col]
            tab.rows[i] = [r_vec[k] - factor * p_row[k] for k in range(len(r_vec))]
            tab.rhs[i] -= factor * p_rhs

    rc_factor = tab.rc[enter_col]
    if rc_factor != 0:
        tab.rc = [tab.rc[k] - rc_factor * p_row[k] for k in range(len(tab.rc))]
    tab.basis[leave_row] = enter_col


def _exact_l1_simplex_q(
    omega_q: list[Fraction],
    d0_q: list[list[Fraction]],
    weights_q: list[Fraction],
    max_iterations: int = 10_000,
) -> Result[tuple[list[Fraction], list[Fraction]], DomainError]:
    """Solve min sum w_i |(omega - d0 alpha)_i| and exact dual witness over Fraction."""
    m = len(d0_q)
    n = len(d0_q[0]) if m > 0 else 0
    if n == 0:
        w_q = [
            weights_q[i] if v > 0 else (-weights_q[i] if v < 0 else Fraction(0))
            for i, v in enumerate(omega_q)
        ]
        return Ok(([], w_q))

    tab = _build_initial_tableau(d0_q, omega_q, weights_q)
    iterations = 0
    while True:
        enter_col = _select_entering_bland(tab.rc)
        if enter_col is None:
            break
        if iterations >= max_iterations:
            return Err(
                DomainError(
                    "MAX_ITERATIONS_EXCEEDED",
                    f"Exact simplex exceeded iteration limit {max_iterations}",
                ),
                refusal=True,
            )
        leave_row = _select_leaving_bland(tab, enter_col)
        if leave_row is None:
            return Err(
                DomainError("UNBOUNDED_TABLEAU", "Unbounded L1 primal simplex tableau"),
                refusal=True,
            )
        _pivot_tableau(tab, leave_row, enter_col)
        iterations += 1

    x_sol = [Fraction(0)] * (2 * n + 2 * m)
    for row_idx, var_idx in enumerate(tab.basis):
        x_sol[var_idx] = tab.rhs[row_idx]
    alpha_q = [x_sol[j] - x_sol[n + j] for j in range(n)]
    dual_q = [
        tab.row_signs[i] * (weights_q[i] - tab.rc[tab.init_basis_cols[i]])
        for i in range(m)
    ]
    return Ok((alpha_q, dual_q))


def _build_certified_result(
    omega_q: list[Fraction],
    d0_q: list[list[Fraction]],
    alpha_q: list[Fraction],
    dual_q: list[Fraction],
    weights_q: list[Fraction],
    result_weights: tuple[Fraction, ...] | None,
) -> ExactL1Result:
    m = len(d0_q)
    n = len(d0_q[0]) if m > 0 else 0
    residual_q = [
        omega_q[i] - sum((d0_q[i][j] * alpha_q[j] for j in range(n)), Fraction(0))
        for i in range(m)
    ]
    exact_primal = sum(
        (weights_q[i] * abs(r) for i, r in enumerate(residual_q)), Fraction(0)
    )
    exact_dual = sum((dual_q[i] * omega_q[i] for i in range(m)), Fraction(0))
    exact_gap = abs(exact_primal - exact_dual)

    dual_div_zero = all(
        sum((d0_q[i][j] * dual_q[i] for i in range(m)), Fraction(0)) == 0
        for j in range(n)
    )
    dual_bounds_ok = all(
        abs(w) <= w_bound for w, w_bound in zip(dual_q, weights_q, strict=True)
    )
    is_certified = bool(dual_div_zero and dual_bounds_ok and exact_gap == 0)
    is_closed = bool(is_certified and exact_primal == 0)
    return ExactL1Result(
        primal_obj=exact_primal,
        dual_obj=exact_dual,
        duality_gap=exact_gap,
        is_closed=is_closed,
        is_certified=is_certified,
        primal_alpha=tuple(alpha_q),
        primal_residual=tuple(residual_q),
        dual_witness=tuple(dual_q),
        weights=result_weights,
    )


def solve_exact_l1_quotient_checked(
    omega: Sequence[object],
    d0: Sequence[Sequence[object]],
    max_iterations: int = 10_000,
    weights: Sequence[object] | None = None,
) -> Result[ExactL1Result, DomainError]:
    """Compute and verify exact rational L1 quotient and dual witness via ROP Result."""
    if (
        isinstance(max_iterations, bool)
        or not isinstance(max_iterations, int)
        or max_iterations < 0
    ):
        return Err(
            DomainError(
                "INVALID_BOUND",
                f"max_iterations must be non-negative int, got {max_iterations!r}",
            ),
            refusal=True,
        )
    validated = _validate_inputs(omega, d0, weights=weights)
    if isinstance(validated, Err):
        return validated
    omega_q, d0_q, raw_weights_q = validated.value
    m = len(d0_q)
    n = len(d0_q[0]) if m > 0 else 0
    result_weights: tuple[Fraction, ...] | None = (
        None if raw_weights_q is None else tuple(raw_weights_q)
    )
    if m == 0:
        return Ok(
            ExactL1Result(
                primal_obj=Fraction(0),
                dual_obj=Fraction(0),
                duality_gap=Fraction(0),
                is_closed=True,
                is_certified=True,
                primal_alpha=tuple([Fraction(0)] * n),
                primal_residual=(),
                dual_witness=(),
                weights=result_weights,
            )
        )

    active_weights_q = [Fraction(1)] * m if raw_weights_q is None else raw_weights_q
    exact_closure_alpha = _exact_solve_q(d0_q, omega_q)
    if exact_closure_alpha is not None:
        return Ok(
            _build_certified_result(
                omega_q=omega_q,
                d0_q=d0_q,
                alpha_q=exact_closure_alpha,
                dual_q=[Fraction(0)] * m,
                weights_q=active_weights_q,
                result_weights=result_weights,
            )
        )

    simplex_res = _exact_l1_simplex_q(
        omega_q,
        d0_q,
        weights_q=active_weights_q,
        max_iterations=max_iterations,
    )
    if isinstance(simplex_res, Err):
        return simplex_res
    alpha_q, dual_q = simplex_res.value
    return Ok(
        _build_certified_result(
            omega_q=omega_q,
            d0_q=d0_q,
            alpha_q=alpha_q,
            dual_q=dual_q,
            weights_q=active_weights_q,
            result_weights=result_weights,
        )
    )


def exact_rational_l1_quotient(
    omega: Sequence[object],
    d0: Sequence[Sequence[object]],
    weights: Sequence[object] | None = None,
) -> ExactL1Result:
    """Compute exact rational L1 quotient and dual witness over Fraction."""
    res = solve_exact_l1_quotient_checked(omega, d0, weights=weights)
    if isinstance(res, Err):
        raise ValueError(res.error.message)
    return res.value


__all__ = [
    "ExactL1Result",
    "exact_rational_l1_quotient",
    "solve_exact_l1_quotient_checked",
]
