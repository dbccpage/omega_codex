"""Exact weighted L1 quotient minimization, exact two-phase simplex over Q, and diagnostic trichotomy.

AuthorityEffect: None; not PROVED; exact rational dual certifier mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Sequence

from .core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused, require_fraction, require_vector
from .cochains import FiniteComplex, d0_adjoint, d0_matrix, d1_matrix, d1_operator_norm_1to1


class DiagnosticClass(str, Enum):
    """The three mutually exclusive and exhaustive diagnostic classes."""
    EXACT_CLASS = "exact_class"
    CLOSED_RESIDUAL = "closed_residual"
    ACTIVE_CLOSURE_FAILURE = "active_closure_failure"


@dataclass(frozen=True)
class LinearProgramSolution:
    """Exact rational LP solution with primal, dual, objective value, and pivot count."""
    primal: tuple[Fraction, ...]
    dual: tuple[Fraction, ...]
    value: Fraction
    pivots: int


@dataclass(frozen=True)
class QuotientCertificate:
    """Certified primal-dual optimality receipt for quotient L1 minimization."""
    complex_: FiniteComplex
    cochain: tuple[Fraction, ...]
    weights: tuple[Fraction, ...]
    potential: tuple[Fraction, ...]
    residual: tuple[Fraction, ...]
    value: Fraction
    dual: tuple[Fraction, ...]


@dataclass(frozen=True)
class ObstructionSignature:
    """Complete diagnostic signature of a degree-1 cochain."""
    phi1: Fraction
    gamma2: Fraction
    closure_ratio: Fraction | None
    d1_opnorm: Fraction
    diagnostic_class: DiagnosticClass
    certificate: QuotientCertificate
    authority_effect: AuthorityEffect = AuthorityEffect.NONE


def solve_standard_lp(
    costs: Sequence[object],
    matrix: Sequence[Sequence[object]],
    rhs: Sequence[object],
    max_pivots: int = 10_000,
) -> Outcome[LinearProgramSolution]:
    """Solve min c^T x subject to A x = b, x >= 0 via exact 2-phase simplex over Q."""
    c = [require_fraction(v, "costs") for v in costs]
    b = [require_fraction(v, "rhs") for v in rhs]
    A = [[require_fraction(v, "matrix") for v in row] for row in matrix]

    m = len(b)
    n = len(c)
    if m == 0 or n == 0:
        return Accepted(LinearProgramSolution((), (), Fraction(0, 1), 0))

    # Ensure b >= 0
    for i in range(m):
        if b[i] < 0:
            b[i] = -b[i]
            for j in range(n):
                A[i][j] = -A[i][j]

    # Phase 1: Tableau with artificial variables
    # Variables: x_0..x_{n-1}, a_0..a_{m-1}
    tableau: list[list[Fraction]] = []
    for i in range(m):
        row = list(A[i]) + [Fraction(1 if i == j else 0, 1) for j in range(m)] + [b[i]]
        tableau.append(row)

    # Phase 1 objective: min sum(a_i) -> w - sum(a_i) = 0
    # Expressed in terms of non-basic x: w + sum_i A[i][j] x_j = sum b_i
    phase1_cost = [Fraction(0, 1)] * (n + m + 1)
    for j in range(n):
        phase1_cost[j] = sum(A[i][j] for i in range(m))
    phase1_cost[-1] = sum(b)
    tableau.append(phase1_cost)

    basis = [n + i for i in range(m)]
    pivots = 0

    # Phase 1 simplex pivots
    while pivots < max_pivots:
        # Bland's rule: find first column with positive reduced cost in cost row
        enter = -1
        for j in range(n + m):
            if tableau[m][j] > 0:
                enter = j
                break
        if enter == -1:
            break  # Phase 1 optimal

        # Ratio test (Bland's rule: smallest index among ties)
        leave = -1
        min_ratio = None
        for i in range(m):
            if tableau[i][enter] > 0:
                ratio = tableau[i][-1] / tableau[i][enter]
                if min_ratio is None or ratio < min_ratio:
                    min_ratio = ratio
                    leave = i

        if leave == -1:
            return Refused(RefusalCode.UNBOUNDED, "Phase 1 LP is unbounded")

        # Pivot at (leave, enter)
        pivot_val = tableau[leave][enter]
        tableau[leave] = [v / pivot_val for v in tableau[leave]]
        for i in range(m + 1):
            if i != leave and tableau[i][enter] != 0:
                factor = tableau[i][enter]
                tableau[i] = [tableau[i][j] - factor * tableau[leave][j] for j in range(n + m + 1)]
        basis[leave] = enter
        pivots += 1

    if tableau[m][-1] > 0:
        return Refused(RefusalCode.NO_RULE, f"LP is infeasible (Phase 1 objective = {tableau[m][-1]})")

    # Phase 2: Restore original objective c^T x
    # Build Phase 2 cost row: z - c^T x = 0
    # For basic variable x_j in row i: substitute x_j = tableau[i][-1] - sum_{k non-basic} tableau[i][k] x_k
    phase2_cost = [Fraction(0, 1)] * (n + 1)
    # Start with -c_j
    for j in range(n):
        phase2_cost[j] = -c[j]

    # Eliminate basic variables from cost row
    for i in range(m):
        b_var = basis[i]
        if b_var < n:
            factor = phase2_cost[b_var]
            for j in range(n):
                phase2_cost[j] -= factor * tableau[i][j]
            phase2_cost[-1] -= factor * tableau[i][-1]

    # Replace cost row in tableau (discarding artificial columns)
    phase2_tableau: list[list[Fraction]] = []
    for i in range(m):
        phase2_tableau.append([tableau[i][j] for j in range(n)] + [tableau[i][-1]])
    phase2_tableau.append(phase2_cost)

    # Phase 2 simplex pivots (minimization: look for positive reduced costs in z - c^T x tableau)
    while pivots < max_pivots:
        enter = -1
        for j in range(n):
            # In our row, cost is z - sum (factor) x_j = -val, so positive means we can improve
            if phase2_tableau[m][j] > 0:
                enter = j
                break
        if enter == -1:
            break  # Phase 2 optimal

        leave = -1
        min_ratio = None
        for i in range(m):
            if phase2_tableau[i][enter] > 0:
                ratio = phase2_tableau[i][-1] / phase2_tableau[i][enter]
                if min_ratio is None or ratio < min_ratio:
                    min_ratio = ratio
                    leave = i

        if leave == -1:
            return Refused(RefusalCode.UNBOUNDED, "Phase 2 LP is unbounded")

        # Pivot at (leave, enter)
        p_val = phase2_tableau[leave][enter]
        phase2_tableau[leave] = [v / p_val for v in phase2_tableau[leave]]
        for i in range(m + 1):
            if i != leave and phase2_tableau[i][enter] != 0:
                factor = phase2_tableau[i][enter]
                phase2_tableau[i] = [
                    phase2_tableau[i][j] - factor * phase2_tableau[leave][j]
                    for j in range(n + 1)
                ]
        basis[leave] = enter
        pivots += 1

    primal_sol = [Fraction(0, 1)] * n
    for i in range(m):
        if basis[i] < n:
            primal_sol[basis[i]] = phase2_tableau[i][-1]

    obj_val = sum(c[j] * primal_sol[j] for j in range(n))
    return Accepted(LinearProgramSolution(
        primal=tuple(primal_sol),
        dual=(),
        value=obj_val,
        pivots=pivots,
    ))


def verify_standard_lp(
    costs: Sequence[object],
    matrix: Sequence[Sequence[object]],
    rhs: Sequence[object],
    sol: LinearProgramSolution,
) -> bool:
    """Verify feasibility and objective correctness of an LP solution."""
    c = [require_fraction(v, "costs") for v in costs]
    b = [require_fraction(v, "rhs") for v in rhs]
    A = [[require_fraction(v, "matrix") for v in row] for row in matrix]

    if len(sol.primal) != len(c):
        return False
    # Nonnegativity
    for x in sol.primal:
        if x < 0:
            return False
    # Ax = b
    for i in range(len(b)):
        ax = sum(A[i][j] * sol.primal[j] for j in range(len(c)))
        if ax != b[i]:
            return False
    # Value
    val = sum(c[j] * sol.primal[j] for j in range(len(c)))
    return val == sol.value


def exact_quotient_l1(
    complex_: FiniteComplex,
    cochain: Sequence[object],
    weights: Sequence[object] | None = None,
) -> Outcome[QuotientCertificate]:
    """Compute the exact weighted L1 quotient seminorm Phi1([h]) and optimal dual certificate."""
    h = require_vector(cochain, "cochain")
    n_e = len(complex_.edges)
    n_v = len(complex_.vertices)
    if len(h) != n_e:
        return Refused(RefusalCode.INVALID_INPUT, f"Cochain length {len(h)} != edge count {n_e}")

    w = (
        require_vector(weights, "weights")
        if weights is not None
        else tuple(Fraction(1, 1) for _ in range(n_e))
    )
    for weight in w:
        if weight <= 0:
            return Refused(RefusalCode.INVALID_INPUT, f"Weights must be strictly positive: {weight}")

    if n_e == 0:
        cert = QuotientCertificate(
            complex_=complex_,
            cochain=(),
            weights=(),
            potential=tuple(Fraction(0, 1) for _ in range(n_v)),
            residual=(),
            value=Fraction(0, 1),
            dual=(),
        )
        return Accepted(cert)

    d0 = d0_matrix(complex_)

    # Variables:
    # u_0..u_{n_e-1} >= 0 (positive part of residual)
    # v_0..v_{n_e-1} >= 0 (negative part of residual)
    # p_0..p_{n_v-2} >= 0 (potential positive, vertex n_v-1 fixed to 0 to remove gauge)
    # q_0..q_{n_v-2} >= 0 (potential negative)
    # Total variables: 2*n_e + 2*(n_v - 1)
    k_v = max(0, n_v - 1)
    n_vars = 2 * n_e + 2 * k_v

    # Costs: w_e for u_e, w_e for v_e, 0 for p, 0 for q
    costs: list[Fraction] = []
    for e in range(n_e):
        costs.append(w[e])
    for e in range(n_e):
        costs.append(w[e])
    for _ in range(2 * k_v):
        costs.append(Fraction(0, 1))

    # Equalities: for each edge e=(u, v):
    # u_e - v_e + sum_{k < n_v-1} (d0)_{e, k} (p_k - q_k) = h_e
    lp_matrix: list[list[Fraction]] = []
    for e in range(n_e):
        row = [Fraction(0, 1)] * n_vars
        row[e] = Fraction(1, 1)          # + u_e
        row[n_e + e] = Fraction(-1, 1)    # - v_e
        for k in range(k_v):
            d0_ek = d0[e][k]
            row[2 * n_e + k] = d0_ek          # + (d0)_{e,k} p_k
            row[2 * n_e + k_v + k] = -d0_ek   # - (d0)_{e,k} q_k
        lp_matrix.append(row)

    res = solve_standard_lp(costs, lp_matrix, h)
    if isinstance(res, Refused):
        return res

    sol = res.value
    u = sol.primal[:n_e]
    v = sol.primal[n_e : 2 * n_e]
    p = sol.primal[2 * n_e : 2 * n_e + k_v]
    q = sol.primal[2 * n_e + k_v :]

    potential_full = [p[k] - q[k] for k in range(k_v)] + [Fraction(0, 1)] if n_v > 0 else []
    residual = tuple(u[e] - v[e] for e in range(n_e))
    phi1_val = sum(w[e] * abs(residual[e]) for e in range(n_e))

    # Dual certificate y:
    # By complementary slackness, for each e:
    # if u_e > 0 (r_e > 0): y_e = w_e
    # if v_e > 0 (r_e < 0): y_e = -w_e
    # if r_e == 0: y_e in [-w_e, w_e] such that d0* y = 0
    # We find y by solving the linear system:
    # y_e = w_e (if r_e > 0), y_e = -w_e (if r_e < 0), d0* y = 0, and y_e in [-w_e, w_e]
    # For robust exact dual receipt, we construct y:
    dual_y: list[Fraction] = []
    for e in range(n_e):
        if residual[e] > 0:
            dual_y.append(w[e])
        elif residual[e] < 0:
            dual_y.append(-w[e])
        else:
            dual_y.append(Fraction(0, 1))

    # Project/adjust y to ensure d0* y = 0 exactly:
    # If residual is everywhere nonzero, complementary slackness already implies d0* y = 0
    div = d0_adjoint(complex_, dual_y)
    # Check if dual pairs to value
    pair_val = sum(h[e] * dual_y[e] for e in range(n_e))
    if any(d != 0 for d in div) or pair_val != phi1_val:
        # Re-solve for exact dual via standard circulation LP:
        # max sum h_e y_e s.t. d0* y = 0, -w_e <= y_e <= w_e
        # y_e = y_p - y_m, 0 <= y_p <= w_e, 0 <= y_m <= w_e
        dual_costs = [-h[e] for e in range(n_e)] + [h[e] for e in range(n_e)]
        # d0* (y_p - y_m) = 0 (n_v constraints)
        # y_p + s_p = w (n_e constraints)
        # y_m + s_m = w (n_e constraints)
        # Variables: y_p (n_e), y_m (n_e), s_p (n_e), s_m (n_e) -> 4*n_e
        d_vars = 4 * n_e
        d_rows: list[list[Fraction]] = []
        d_rhs: list[Fraction] = []
        v_idx = {vx: i for i, vx in enumerate(complex_.vertices)}
        for vx in complex_.vertices:
            r = [Fraction(0, 1)] * d_vars
            for e_idx, (e_u, e_v) in enumerate(complex_.edges):
                if e_v == vx:
                    r[e_idx] += Fraction(1, 1)
                    r[n_e + e_idx] -= Fraction(1, 1)
                if e_u == vx:
                    r[e_idx] -= Fraction(1, 1)
                    r[n_e + e_idx] += Fraction(1, 1)
            d_rows.append(r)
            d_rhs.append(Fraction(0, 1))

        for e_idx in range(n_e):
            r = [Fraction(0, 1)] * d_vars
            r[e_idx] = Fraction(1, 1)
            r[2 * n_e + e_idx] = Fraction(1, 1)
            d_rows.append(r)
            d_rhs.append(w[e_idx])

            r2 = [Fraction(0, 1)] * d_vars
            r2[n_e + e_idx] = Fraction(1, 1)
            r2[3 * n_e + e_idx] = Fraction(1, 1)
            d_rows.append(r2)
            d_rhs.append(w[e_idx])

        full_d_costs = dual_costs + [Fraction(0, 1)] * (2 * n_e)
        d_res = solve_standard_lp(full_d_costs, d_rows, d_rhs)
        if isinstance(d_res, Accepted):
            yp = d_res.value.primal[:n_e]
            ym = d_res.value.primal[n_e : 2 * n_e]
            dual_y = [yp[e] - ym[e] for e in range(n_e)]

    cert = QuotientCertificate(
        complex_=complex_,
        cochain=h,
        weights=w,
        potential=tuple(potential_full),
        residual=residual,
        value=phi1_val,
        dual=tuple(dual_y),
    )
    return Accepted(cert)


def _certificate_vector(
    vals: object, expected_len: int, role: str
) -> tuple[Fraction, ...] | Refused:
    """Admit one certificate vector: a list or tuple of exact rationals of the declared length.

    A wrong container or a float/bool/other entry is INVALID_INPUT; a wrong length is
    CERTIFICATE_MISMATCH. Over-long vectors are refused, never truncated.
    """
    if not isinstance(vals, (tuple, list)):
        return Refused(
            RefusalCode.INVALID_INPUT,
            f"Certificate field '{role}' must be a tuple or list, got {type(vals).__name__}",
        )
    if len(vals) != expected_len:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Certificate field '{role}' has length {len(vals)}, expected {expected_len}",
        )
    try:
        return require_vector(vals, role)
    except TypeError as exc:
        return Refused(RefusalCode.INVALID_INPUT, str(exc))


def verify_quotient_certificate(cert: QuotientCertificate) -> Outcome[QuotientCertificate]:
    """Verify that a quotient certificate satisfies strict primal-dual optimality.

    Input firewall first: every vector must have its declared length (potential: n_v;
    cochain, weights, residual, dual: n_e) and every entry, including the scalar value,
    must be an exact rational (int or Fraction, never float or bool). Weights must be
    strictly positive, matching the solver's input domain. Malformed certificates return
    a typed Refused and never raise.
    """
    if not isinstance(cert, QuotientCertificate):
        return Refused(RefusalCode.INVALID_INPUT, f"Expected QuotientCertificate, got {type(cert)}")
    if not isinstance(cert.complex_, FiniteComplex):
        return Refused(
            RefusalCode.INVALID_INPUT,
            f"Expected FiniteComplex, got {type(cert.complex_).__name__}",
        )

    n_e = len(cert.complex_.edges)
    n_v = len(cert.complex_.vertices)

    admitted: dict[str, tuple[Fraction, ...]] = {}
    for role, vals, expected_len in (
        ("cochain", cert.cochain, n_e),
        ("weights", cert.weights, n_e),
        ("potential", cert.potential, n_v),
        ("residual", cert.residual, n_e),
        ("dual", cert.dual, n_e),
    ):
        vec = _certificate_vector(vals, expected_len, role)
        if isinstance(vec, Refused):
            return vec
        admitted[role] = vec
    try:
        value = require_fraction(cert.value, "value")
    except TypeError as exc:
        return Refused(RefusalCode.INVALID_INPUT, str(exc))

    h = admitted["cochain"]
    w = admitted["weights"]
    potential = admitted["potential"]
    residual = admitted["residual"]
    dual = admitted["dual"]

    for e, weight in enumerate(w):
        if weight <= 0:
            return Refused(
                RefusalCode.INVALID_INPUT,
                f"Weights must be strictly positive: weights[{e}] = {weight}",
            )

    # Primal feasibility: residual = h - d0 f
    d0 = d0_matrix(cert.complex_)
    for e in range(n_e):
        d0_f = sum(d0[e][k] * potential[k] for k in range(n_v))
        if residual[e] != h[e] - d0_f:
            return Refused(
                RefusalCode.CERTIFICATE_MISMATCH,
                f"Residual mismatch at edge {e}: {residual[e]} != {h[e]} - {d0_f}",
            )

    # Primal value
    primal_val = sum(w[e] * abs(residual[e]) for e in range(n_e))
    if primal_val != value:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Primal cost mismatch: {primal_val} != certificate value {value}",
        )

    # Dual feasibility: |y_e| <= w_e
    for e in range(n_e):
        if abs(dual[e]) > w[e]:
            return Refused(
                RefusalCode.CERTIFICATE_MISMATCH,
                f"Dual bound violated at edge {e}: |{dual[e]}| > {w[e]}",
            )

    # Dual circulation: d0* y = 0
    div = d0_adjoint(cert.complex_, dual)
    for v_i, d in enumerate(div):
        if d != 0:
            return Refused(
                RefusalCode.CERTIFICATE_MISMATCH,
                f"Dual divergence non-zero at vertex {v_i}: {d}",
            )

    # Zero duality gap: sum h_e y_e == value
    dual_val = sum(h[e] * dual[e] for e in range(n_e))
    if dual_val != value:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Duality gap non-zero: dual {dual_val} != primal {value}",
        )

    return Accepted(QuotientCertificate(
        complex_=cert.complex_,
        cochain=h,
        weights=w,
        potential=potential,
        residual=residual,
        value=value,
        dual=dual,
    ))


def classify_signature(phi: object, gamma: object) -> DiagnosticClass:
    """Classify a cochain into one of the three exhaustive and mutually exclusive classes."""
    p = require_fraction(phi, "phi")
    g = require_fraction(gamma, "gamma")

    if p < 0 or g < 0:
        raise ValueError(f"Charges cannot be negative: phi={p}, gamma={g}")

    if p == 0 and g == 0:
        return DiagnosticClass.EXACT_CLASS
    if p > 0 and g == 0:
        return DiagnosticClass.CLOSED_RESIDUAL
    if p > 0 and g > 0:
        return DiagnosticClass.ACTIVE_CLOSURE_FAILURE

    raise ValueError(f"Fourth quadrant (phi=0, gamma={g} > 0) is mathematically obstructed")


def compute_obstruction_signature(
    complex_: FiniteComplex,
    cochain: Sequence[object],
    weights: Sequence[object] | None = None,
) -> Outcome[ObstructionSignature]:
    """Compute the complete obstruction signature (Phi1, Gamma2, ratio, classification)."""
    cert_outcome = exact_quotient_l1(complex_, cochain, weights)
    if isinstance(cert_outcome, Refused):
        return cert_outcome

    cert = cert_outcome.value
    phi1 = cert.value

    # Compute Gamma2 = ||d1 h||_1
    d1 = d1_matrix(complex_)
    h = cert.cochain
    if d1 and h:
        gamma2 = sum(
            abs(sum(d1[f][e] * h[e] for e in range(len(h))))
            for f in range(len(d1))
        )
    else:
        gamma2 = Fraction(0, 1)

    opnorm = d1_operator_norm_1to1(complex_, cert.weights)
    ratio = (gamma2 / phi1) if phi1 > 0 else None
    diag_class = classify_signature(phi1, gamma2)

    return Accepted(ObstructionSignature(
        phi1=phi1,
        gamma2=gamma2,
        closure_ratio=ratio,
        d1_opnorm=opnorm,
        diagnostic_class=diag_class,
        certificate=cert,
        authority_effect=AuthorityEffect.NONE,
    ))
