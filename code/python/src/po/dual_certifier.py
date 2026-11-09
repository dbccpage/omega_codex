"""Exact rational primal-dual L1 gauge distance solver and dual witness certifier.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

from po.core import (
    Accepted,
    Outcome,
    RationalMatrix,
    RefusalCode,
    Refused,
    require_fraction,
    require_matrix,
    require_vector,
)


class DiagnosticTrichotomy(str, Enum):
    EXACT_CLASS = "EXACT_CLASS"
    CLOSED_RESIDUAL = "CLOSED_RESIDUAL"
    ACTIVE_CLOSURE_FAILURE = "ACTIVE_CLOSURE_FAILURE"


@dataclass(frozen=True)
class DualWitnessCertificate:
    """Exact rational primal-dual certificate verifying Phi_k([H]) and zero duality gap."""

    primal_value: Fraction
    dual_value: Fraction
    duality_gap: Fraction
    is_zero_gap: bool
    optimal_gauge_t: tuple[Fraction, ...]
    optimal_residual_r: tuple[Fraction, ...]
    dual_witness_y: tuple[Fraction, ...]
    weights: tuple[Fraction, ...]
    iterations: int
    is_cocycle_certified: bool
    is_subgradient_certified: bool


def solve_exact_l1_lp(
    m_rows: Sequence[Sequence[object]],
    b_vals: Sequence[object],
    w_vals: Optional[Sequence[object]] = None,
    max_iter: int = 10000,
) -> Tuple[Fraction, Fraction, tuple[Fraction, ...], tuple[Fraction, ...], int]:
    """Solve min_gamma ||b - M gamma||_{1, w} over Q via exact rational simplex LP with Bland's rule.

    Standard form formulation:
        min sum_{i=1}^m w_i (p_i + n_i)
        s.t. M gamma^+ - M gamma^- + p - n = b
             gamma^+, gamma^-, p, n >= 0

    Returns:
        (primal_value, dual_value, optimal_gamma, optimal_y, iterations)
    """
    m_matrix = require_matrix(m_rows)
    b = require_vector(b_vals)
    m = len(b)
    k = len(m_matrix[0]) if m > 0 and len(m_matrix) > 0 else 0

    if w_vals is None:
        w = tuple(Fraction(1) for _ in range(m))
    else:
        w = require_vector(w_vals)
        if len(w) != m:
            raise ValueError(f"Weights length {len(w)} does not match row dimension {m}")
        for wi in w:
            if wi <= 0:
                raise ValueError("All weights must be strictly positive rational numbers")

    if m == 0:
        return Fraction(0), Fraction(0), tuple(Fraction(0) for _ in range(k)), (), 0

    if k == 0:
        primal_val = sum(w[i] * abs(b[i]) for i in range(m))
        y = tuple(w[i] if b[i] > 0 else (-w[i] if b[i] < 0 else Fraction(0)) for i in range(m))
        dual_val = sum(b[i] * y[i] for i in range(m))
        return primal_val, dual_val, (), y, 0

    n_vars = 2 * k + 2 * m
    sigma: List[Fraction] = []
    basis: List[int] = []

    # Tableau shape: (m + 1) rows, (n_vars + 1) cols
    tableau: List[List[Fraction]] = [[Fraction(0) for _ in range(n_vars + 1)] for _ in range(m + 1)]

    for i in range(m):
        if b[i] >= 0:
            sigma.append(Fraction(1))
            basis.append(2 * k + i)  # p_i
            rhs = b[i]
        else:
            sigma.append(Fraction(-1))
            basis.append(2 * k + m + i)  # n_i
            rhs = -b[i]

        row = i + 1
        tableau[row][n_vars] = rhs

        # gamma^+ and gamma^- columns
        for j in range(k):
            val = sigma[i] * m_matrix[i][j]
            tableau[row][j] = val
            tableau[row][k + j] = -val

        # p columns
        for p_idx in range(m):
            tableau[row][2 * k + p_idx] = sigma[i] if p_idx == i else Fraction(0)

        # n columns
        for n_idx in range(m):
            tableau[row][2 * k + m + n_idx] = -sigma[i] if n_idx == i else Fraction(0)

    # Cost vector
    c = [Fraction(0)] * (2 * k) + list(w) + list(w)

    # Initial reduced costs (row 0): r_j = c_j - sum_i c_{B[i]} * A_{norm}[i][j]
    for j in range(n_vars):
        cb_dot_a = sum(w[i] * tableau[i + 1][j] for i in range(m))
        tableau[0][j] = c[j] - cb_dot_a

    # Simplex pivots using Bland's rule (smallest subscript)
    it = 0
    while it < max_iter:
        it += 1

        # 1. Entering variable: smallest index j with reduced cost < 0
        entering = -1
        for j in range(n_vars):
            if tableau[0][j] < 0:
                entering = j
                break

        if entering == -1:
            # Optimal basis reached
            break

        # 2. Leaving variable: min-ratio test with Bland's tie breaking
        best_ratio: Optional[Fraction] = None
        pivot_row = -1
        for i in range(m):
            coeff = tableau[i + 1][entering]
            if coeff > 0:
                ratio = tableau[i + 1][n_vars] / coeff
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    pivot_row = i + 1
                elif ratio == best_ratio:
                    if basis[i] < basis[pivot_row - 1]:
                        pivot_row = i + 1

        if pivot_row == -1:
            raise RuntimeError("Unbounded linear program encountered (incompatible with L1 geometry)")

        # 3. Pivot Gauss-Jordan step
        pivot_val = tableau[pivot_row][entering]
        for col in range(n_vars + 1):
            tableau[pivot_row][col] /= pivot_val

        for r in range(m + 1):
            if r != pivot_row:
                factor = tableau[r][entering]
                if factor != 0:
                    for col in range(n_vars + 1):
                        tableau[r][col] -= factor * tableau[pivot_row][col]

        basis[pivot_row - 1] = entering
    else:
        raise RuntimeError(f"Exact simplex did not converge within {max_iter} iterations")

    # Extract primal solution
    x = [Fraction(0)] * n_vars
    for i in range(m):
        x[basis[i]] = tableau[i + 1][n_vars]

    gamma = tuple(x[j] - x[k + j] for j in range(k))
    p = [x[2 * k + i] for i in range(m)]
    n = [x[2 * k + m + i] for i in range(m)]

    primal_val = sum(w[i] * (p[i] + n[i]) for i in range(m))

    # Dual variables: y_i = w_i - r_{p_i}
    y = tuple(w[i] - tableau[0][2 * k + i] for i in range(m))
    dual_val = sum(b[i] * y[i] for i in range(m))

    return primal_val, dual_val, gamma, y, it


def solve_projection_obstruction(
    d_k: RationalMatrix,
    cochain: Sequence[object],
    weights: Optional[Sequence[object]] = None,
) -> Outcome[DualWitnessCertificate]:
    """Compute exact quotient obstruction distance Phi_k([H]) = min_T ||H - d_k T||_{1, w}."""
    h_vec = require_vector(cochain)
    if d_k.rows != len(h_vec):
        return Refused(
            code=RefusalCode.INVALID_INPUT,
            message=f"Dimension mismatch: d_k has {d_k.rows} rows, cochain has {len(h_vec)} components",
        )
    w_vec = require_vector(weights) if weights is not None else tuple(Fraction(1) for _ in range(d_k.rows))
    try:
        primal, dual, gamma_opt, y_opt, iters = solve_exact_l1_lp(
            d_k.data, h_vec, w_vec
        )
        gap = primal - dual
        # Residual R* = H - d_k T*
        dt = d_k.matvec(gamma_opt) if d_k.cols > 0 else tuple(Fraction(0) for _ in range(d_k.rows))
        residual = tuple(h_vec[i] - dt[i] for i in range(len(h_vec)))

        # Verify dual cocycle condition d_k^* Y* == 0
        d_k_adj = d_k.transpose()
        adj_y = d_k_adj.matvec(y_opt) if d_k.cols > 0 else ()
        is_cocycle = all(v == 0 for v in adj_y)

        # Verify subgradient bound |Y_i| <= w_i
        is_subgradient = all(abs(y_opt[i]) <= w_vec[i] for i in range(len(w_vec)))

        cert = DualWitnessCertificate(
            primal_value=primal,
            dual_value=dual,
            duality_gap=gap,
            is_zero_gap=(gap == 0),
            optimal_gauge_t=gamma_opt,
            optimal_residual_r=residual,
            dual_witness_y=y_opt,
            weights=w_vec,
            iterations=iters,
            is_cocycle_certified=is_cocycle,
            is_subgradient_certified=is_subgradient,
        )
        return Accepted(cert)
    except Exception as exc:
        return Refused(code=RefusalCode.NUMERICAL_REFUSAL, message=str(exc))


def verify_dual_witness_certificate(
    cert: DualWitnessCertificate,
    d_k: RationalMatrix,
    cochain: Sequence[object],
) -> Outcome[bool]:
    """Verify that a DualWitnessCertificate is honest and untampered."""
    h_vec = require_vector(cochain)
    m = len(h_vec)
    if len(cert.weights) != m or len(cert.optimal_residual_r) != m or len(cert.dual_witness_y) != m:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Certificate dimension mismatch with input cochain",
        )
    try:
        # 1. Check residual honesty: R* == H - d_k T*
        dt = d_k.matvec(cert.optimal_gauge_t) if d_k.cols > 0 else tuple(Fraction(0) for _ in range(m))
        expected_r = tuple(h_vec[i] - dt[i] for i in range(m))
        if cert.optimal_residual_r != expected_r:
            return Refused(
                code=RefusalCode.CERTIFICATE_MISMATCH,
                message="Residual vector does not match H - d_k T*",
            )

        # 2. Check primal objective value matches weighted L1 norm of R*
        computed_primal = sum(cert.weights[i] * abs(cert.optimal_residual_r[i]) for i in range(m))
        if cert.primal_value != computed_primal:
            return Refused(
                code=RefusalCode.CERTIFICATE_MISMATCH,
                message=f"Primal value mismatch: certificate has {cert.primal_value}, computed {computed_primal}",
            )

        # 3. Check dual objective value matches <Y*, H>
        computed_dual = sum(cert.dual_witness_y[i] * h_vec[i] for i in range(m))
        if cert.dual_value != computed_dual:
            return Refused(
                code=RefusalCode.CERTIFICATE_MISMATCH,
                message=f"Dual value mismatch: certificate has {cert.dual_value}, computed {computed_dual}",
            )

        # 4. Check duality gap is identically zero
        if cert.duality_gap != 0 or cert.primal_value != cert.dual_value or not cert.is_zero_gap:
            return Refused(
                code=RefusalCode.CERTIFICATE_MISMATCH,
                message=f"Non-zero duality gap: {cert.duality_gap}",
            )

        # 5. Check dual cocycle condition d_k^* Y* == 0
        d_k_adj = d_k.transpose()
        adj_y = d_k_adj.matvec(cert.dual_witness_y) if d_k.cols > 0 else ()
        if any(v != 0 for v in adj_y):
            return Refused(
                code=RefusalCode.CERTIFICATE_MISMATCH,
                message="Dual variable violates cocycle orthogonality condition d_k^* Y* == 0",
            )

        # 6. Check dual subgradient bound |Y_i| <= w_i
        for i in range(m):
            if abs(cert.dual_witness_y[i]) > cert.weights[i]:
                return Refused(
                    code=RefusalCode.CERTIFICATE_MISMATCH,
                    message=f"Dual variable exceeds weight bound at index {i}: |{cert.dual_witness_y[i]}| > {cert.weights[i]}",
                )

        # 7. Check complementary slackness: Y*_i * R*_i == w_i * |R*_i|
        for i in range(m):
            if cert.dual_witness_y[i] * cert.optimal_residual_r[i] != cert.weights[i] * abs(cert.optimal_residual_r[i]):
                return Refused(
                    code=RefusalCode.CERTIFICATE_MISMATCH,
                    message=f"Complementary slackness violated at index {i}",
                )

        return Accepted(True)
    except Exception as exc:
        return Refused(code=RefusalCode.CERTIFICATE_MISMATCH, message=str(exc))


def classify_diagnostic_trichotomy(
    cert: DualWitnessCertificate,
    d_next: Optional[RationalMatrix] = None,
) -> DiagnosticTrichotomy:
    """Classify the obstruction status into the canonical Diagnostic Trichotomy.

    1. EXACT_CLASS: Phi == 0 (cochain is exact coboundary).
    2. CLOSED_RESIDUAL: Phi > 0 and d_{k+1} R* == 0 (non-trivial cohomology cycle).
    3. ACTIVE_CLOSURE_FAILURE: Phi > 0 and d_{k+1} R* != 0 (active non-closed failure).
    """
    if cert.primal_value == 0:
        return DiagnosticTrichotomy.EXACT_CLASS

    if d_next is None or d_next.rows == 0 or d_next.cols == 0:
        return DiagnosticTrichotomy.CLOSED_RESIDUAL

    dr = d_next.matvec(cert.optimal_residual_r)
    if all(v == 0 for v in dr):
        return DiagnosticTrichotomy.CLOSED_RESIDUAL
    return DiagnosticTrichotomy.ACTIVE_CLOSURE_FAILURE
