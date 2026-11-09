"""Exact rational primal-dual simplex solver and dual witness certification.

AuthorityEffect: None; exact constructive linear programming.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from ..core import (
    Accepted,
    Outcome,
    RefusalCode,
    Refused,
    require_fraction,
    require_matrix,
    require_vector,
)


@dataclass(frozen=True)
class DualWitnessCertificate:
    """Exact primal-dual certificate with zero duality gap."""
    primal_x: tuple[Fraction, ...]
    dual_y: tuple[Fraction, ...]
    primal_cost: Fraction
    dual_cost: Fraction
    duality_gap_zero: bool
    complementary_slackness: bool


def solve_exact_primal_dual_lp(
    c: Sequence[object],
    A: Sequence[Sequence[object]],
    b: Sequence[object],
    max_pivots: int = 10_000,
) -> Outcome[DualWitnessCertificate]:
    """Solve LP min c^T x s.t. A x = b, x >= 0 via exact 2-phase simplex with Bland's rule."""
    try:
        c_vec = require_vector(c, "c")
        a_mat = require_matrix(A, "A")
        b_vec = require_vector(b, "b")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    m = len(a_mat)
    if m == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Constraint matrix cannot be empty")
    n = len(c_vec)
    if n == 0:
        return Refused(RefusalCode.INVALID_INPUT, "Cost vector cannot be empty")
    if len(b_vec) != m or len(a_mat[0]) != n:
        return Refused(
            RefusalCode.INVALID_INPUT,
            f"Dimension mismatch: A is {m}x{len(a_mat[0])}, b is {len(b_vec)}, c is {n}",
        )

    c_frac = list(c_vec)
    b_frac = list(b_vec)
    a_frac = [list(row) for row in a_mat]

    # Normalize RHS signs: ensure b_i >= 0, tracking row sign multipliers s_i
    s = [Fraction(1, 1)] * m
    for i in range(m):
        if b_frac[i] < 0:
            b_frac[i] = -b_frac[i]
            s[i] = Fraction(-1, 1)
            for j in range(n):
                a_frac[i][j] = -a_frac[i][j]

    # Maintain m x m row transformation matrix M (initialized to identity)
    M = [[Fraction(1 if i == k else 0, 1) for k in range(m)] for i in range(m)]

    # Phase 1 Tableau:
    # Columns: x_0..x_{n-1}, a_0..a_{m-1}, RHS
    tableau: list[list[Fraction]] = []
    for i in range(m):
        row = list(a_frac[i]) + [Fraction(1 if i == j else 0, 1) for j in range(m)] + [b_frac[i]]
        tableau.append(row)

    # Phase 1 Objective: min sum(a_i) -> w + sum_j (sum_i A_ij) x_j = sum b_i
    phase1_cost = [Fraction(0, 1)] * (n + m + 1)
    for j in range(n):
        phase1_cost[j] = sum(a_frac[i][j] for i in range(m))
    phase1_cost[-1] = sum(b_frac)
    tableau.append(phase1_cost)

    basis = [n + i for i in range(m)]
    pivots = 0

    # Phase 1 Simplex Pivots with Bland's Rule
    while pivots < max_pivots:
        enter = -1
        for j in range(n + m):
            if tableau[m][j] > 0:
                enter = j
                break
        if enter == -1:
            break  # Phase 1 optimal

        leave = -1
        min_ratio = None
        min_var = None
        for i in range(m):
            if tableau[i][enter] > 0:
                ratio = tableau[i][-1] / tableau[i][enter]
                bvar = basis[i]
                if min_ratio is None or ratio < min_ratio or (
                    ratio == min_ratio and (min_var is None or bvar < min_var)
                ):
                    min_ratio = ratio
                    leave = i
                    min_var = bvar

        if leave == -1:
            return Refused(RefusalCode.UNBOUNDED, "Phase 1 LP is unbounded")

        # Pivot at (leave, enter)
        p_val = tableau[leave][enter]
        tableau[leave] = [v / p_val for v in tableau[leave]]
        M[leave] = [v / p_val for v in M[leave]]

        for i in range(m + 1):
            if i != leave and tableau[i][enter] != 0:
                factor = tableau[i][enter]
                tableau[i] = [tableau[i][j] - factor * tableau[leave][j] for j in range(n + m + 1)]
                if i < m:
                    M[i] = [M[i][k] - factor * M[leave][k] for k in range(m)]
        basis[leave] = enter
        pivots += 1

    if pivots >= max_pivots:
        return Refused(RefusalCode.BUDGET_EXHAUSTED, f"Simplex pivot budget exhausted ({max_pivots} pivots)")

    # Infeasibility detection: Phase 1 objective w* > 0
    if tableau[m][-1] > 0:
        return Refused(RefusalCode.SCOPE_VIOLATION, "Primal problem is strictly infeasible")

    # Drive remaining artificial variables out of basis if possible
    for i in range(m):
        if basis[i] >= n:
            for j in range(n):
                if tableau[i][j] != 0:
                    p_val = tableau[i][j]
                    tableau[i] = [v / p_val for v in tableau[i]]
                    M[i] = [v / p_val for v in M[i]]
                    for r in range(m):
                        if r != i and tableau[r][j] != 0:
                            factor = tableau[r][j]
                            tableau[r] = [tableau[r][k] - factor * tableau[i][k] for k in range(n + m + 1)]
                            M[r] = [M[r][k] - factor * M[i][k] for k in range(m)]
                    basis[i] = j
                    break

    # Phase 2: Restore original objective c^T x
    # Canonical form: eliminate basic variables from cost row
    phase2_cost = [-c_frac[j] for j in range(n)] + [Fraction(0, 1)]
    for i in range(m):
        b_var = basis[i]
        if b_var < n:
            factor = phase2_cost[b_var]
            for j in range(n):
                phase2_cost[j] -= factor * tableau[i][j]
            phase2_cost[-1] -= factor * tableau[i][-1]

    phase2_tableau: list[list[Fraction]] = []
    for i in range(m):
        phase2_tableau.append([tableau[i][j] for j in range(n)] + [tableau[i][-1]])
    phase2_tableau.append(phase2_cost)

    # Phase 2 Simplex Pivots with Bland's Rule
    while pivots < max_pivots:
        enter = -1
        for j in range(n):
            if phase2_tableau[m][j] > 0:
                enter = j
                break
        if enter == -1:
            break  # Phase 2 optimal

        leave = -1
        min_ratio = None
        min_var = None
        for i in range(m):
            if phase2_tableau[i][enter] > 0:
                ratio = phase2_tableau[i][-1] / phase2_tableau[i][enter]
                bvar = basis[i]
                if min_ratio is None or ratio < min_ratio or (
                    ratio == min_ratio and (min_var is None or bvar < min_var)
                ):
                    min_ratio = ratio
                    leave = i
                    min_var = bvar

        if leave == -1:
            return Refused(RefusalCode.UNBOUNDED, "Primal LP is unbounded")

        p_val = phase2_tableau[leave][enter]
        phase2_tableau[leave] = [v / p_val for v in phase2_tableau[leave]]
        M[leave] = [v / p_val for v in M[leave]]

        for i in range(m + 1):
            if i != leave and phase2_tableau[i][enter] != 0:
                factor = phase2_tableau[i][enter]
                phase2_tableau[i] = [
                    phase2_tableau[i][j] - factor * phase2_tableau[leave][j]
                    for j in range(n + 1)
                ]
                if i < m:
                    M[i] = [M[i][k] - factor * M[leave][k] for k in range(m)]
        basis[leave] = enter
        pivots += 1

    if pivots >= max_pivots:
        return Refused(RefusalCode.BUDGET_EXHAUSTED, f"Simplex pivot budget exhausted ({max_pivots} pivots)")

    # Extract optimal primal vector x*
    primal = [Fraction(0, 1)] * n
    for i in range(m):
        if basis[i] < n:
            primal[basis[i]] = phase2_tableau[i][-1]

    # Extract certified dual vector y* = s * (c_B^T M)
    dual = [Fraction(0, 1)] * m
    for k in range(m):
        val = sum(c_frac[basis[i]] * M[i][k] for i in range(m) if basis[i] < n)
        dual[k] = s[k] * val

    primal_tuple = tuple(primal)
    dual_tuple = tuple(dual)
    p_cost = sum(c_frac[j] * primal_tuple[j] for j in range(n))
    d_cost = sum(b_vec[i] * dual_tuple[i] for i in range(m))

    gap_zero = (p_cost == d_cost)

    # Check complementary slackness: x_j * (c_j - A_j^T y) == 0
    slackness = True
    for j in range(n):
        a_col_dot_y = sum(a_mat[r][j] * dual_tuple[r] for r in range(m))
        slack = c_vec[j] - a_col_dot_y
        if primal_tuple[j] * slack != 0:
            slackness = False
            break

    return Accepted(DualWitnessCertificate(
        primal_x=primal_tuple,
        dual_y=dual_tuple,
        primal_cost=p_cost,
        dual_cost=d_cost,
        duality_gap_zero=gap_zero,
        complementary_slackness=slackness,
    ))


def verify_dual_witness_certificate(
    cert: DualWitnessCertificate,
    c: Sequence[object],
    A: Sequence[Sequence[object]],
    b: Sequence[object],
) -> Outcome[bool]:
    """Independently verify all primal, dual, gap-zero, and complementary slackness conditions."""
    if not isinstance(cert, DualWitnessCertificate):
        return Refused(RefusalCode.INVALID_INPUT, "Expected DualWitnessCertificate instance")

    try:
        c_vec = require_vector(c, "c")
        a_mat = require_matrix(A, "A")
        b_vec = require_vector(b, "b")
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    m, n = len(a_mat), len(c_vec)
    x = cert.primal_x
    y = cert.dual_y

    # 1. Primal feasibility: x >= 0 and A x = b
    if len(x) != n or any(v < 0 for v in x):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Primal feasibility violated: x < 0 or dim mismatch")

    for i in range(m):
        ax_i = sum(a_mat[i][j] * x[j] for j in range(n))
        if ax_i != b_vec[i]:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Primal constraint violated at row {i}: {ax_i} != {b_vec[i]}")

    # 2. Dual feasibility: A^T y <= c
    if len(y) != m:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Dual dimension mismatch")

    for j in range(n):
        aty_j = sum(a_mat[i][j] * y[i] for i in range(m))
        if aty_j > c_vec[j]:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Dual constraint violated at col {j}: {aty_j} > {c_vec[j]}")

    # 3. Duality gap zero: c^T x == b^T y
    cx = sum(c_vec[j] * x[j] for j in range(n))
    by = sum(b_vec[i] * y[i] for i in range(m))
    if cx != by:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Duality gap is non-zero: c^T x={cx} != b^T y={by}")

    # 4. Complementary slackness: x_j (c_j - A_j^T y) == 0
    for j in range(n):
        aty_j = sum(a_mat[i][j] * y[i] for i in range(m))
        if x[j] * (c_vec[j] - aty_j) != 0:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Complementary slackness failed at index {j}")

    return Accepted(True)
