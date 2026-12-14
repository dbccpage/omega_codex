#!/usr/bin/env python3
"""LP/Bell controls (piece 7): exact rational LP certificates +
contextuality mismatch fixtures + normalization bridges.

Exact int/Fraction only; no floats (fr() refuses non-exact inputs).
Evidence classes: finite-exhaustive / witness / sanity, counted
separately. Solvers propose, independent checker disposes: every
optimal/infeasible/unbounded claim below is certificate-verified by
a separate code path, and every checker has mutation controls
(perturbed/suboptimal/sign-flipped certificates must be REJECTED).

Normalizations (the piece-7 hazard, kept explicit):
  020 d(e)  = sum_C ||A p - e||_1        (raw L1, UNHALVED)
  proto d   = (1/|C|) sum_C TV           (avg TV; sum_L1 = 2|C| d)
  040 R_pi  = (1/2) sum_C pi_C ||p-l||_1 (halved, pi-weighted;
                                          uniform CHSH R = d(e)/8)
Owned optima (ContextualFractionCertificates / ChshRepairFloor /
CfNegativeMassFixtures / DecoderMinimax) are NOT re-derived as
estate claims here; controls recompute finite instances from the
manuscript definitions and verify the bridges between units.
Analytic residue (strong duality over reals, integral local model,
Tsirelson/POVM, quantum realizability, censuses) stays supplied.
"""
from fractions import Fraction
from itertools import combinations, product
import random

if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

F = Fraction
ZERO = F(0)
ONE = F(1)

counts = {"finite-exhaustive": 0, "witness": 0, "sanity": 0}
def check(cls, cond, label):
    counts[cls] += 1
    assert cond, label

def fr(v):
    """Coerce int/Fraction to Fraction; refuse anything else (incl. float)."""
    if isinstance(v, Fraction):
        return v
    if isinstance(v, int) and not isinstance(v, bool):
        return F(v)
    raise TypeError("non-exact value refused: %r" % (v,))


def vec(v):
    return [fr(t) for t in v]


def mat(rows):
    return [vec(r) for r in rows]


def dot(a, b):
    assert len(a) == len(b)
    s = ZERO
    for x, y in zip(a, b):
        s += x * y
    return s


def fmt(v):
    return str(fr(v))


def fmt_vec(v):
    return "[" + ", ".join(fmt(t) for t in v) + "]"


# ---------------------------------------------------------------------------
# Exact linear algebra
# ---------------------------------------------------------------------------

def solve_square(M, rhs):
    """Solve M x = rhs exactly (Gauss-Jordan). Return None if singular."""
    n = len(M)
    assert all(len(r) == n for r in M) and len(rhs) == n
    aug = [list(M[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [t / pv for t in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [t - factor * s for t, s in zip(aug[r], aug[col])]
    return [aug[i][n] for i in range(n)]


def invert(M):
    """Exact inverse of a square matrix, or None if singular."""
    n = len(M)
    cols = []
    for j in range(n):
        e = [ONE if i == j else ZERO for i in range(n)]
        col = solve_square(M, e)
        if col is None:
            return None
        cols.append(col)
    return [[cols[j][i] for j in range(n)] for i in range(n)]


# ---------------------------------------------------------------------------
# Solver 1: vertex enumeration (">=" rows only, small instances)
# ---------------------------------------------------------------------------

def _enumerate_best(c, A, b):
    """Best feasible vertex of {x>=0, A x >= b}, or None if infeasible.

    The feasible set lies in the nonnegative orthant, hence contains no
    line; if nonempty it has a vertex, and a vertex is cut out by n
    linearly independent active constraints. Enumerate all choices.
    """
    n = len(c)
    cons = [(list(A[i]), b[i]) for i in range(len(A))]
    for j in range(n):
        e = [ONE if k == j else ZERO for k in range(n)]
        cons.append((e, ZERO))
    best = None  # (value, x)
    for active in combinations(range(len(cons)), n):
        M = [cons[i][0] for i in active]
        rhs = [cons[i][1] for i in active]
        x = solve_square(M, rhs)
        if x is None:
            continue
        if any(t < 0 for t in x):
            continue
        if any(dot(A[i], x) < b[i] for i in range(len(A))):
            continue
        val = dot(c, x)
        if best is None or val < best[0]:
            best = (val, x)
    return best


def vertex_solve(c, A, b):
    """min c.x s.t. A x >= b, x >= 0, by vertex enumeration.

    Returns dict with status in {optimal, infeasible, unbounded}.
    Optimal: x, y (dual, itself found by enumerating the dual LP),
    value. Unbounded: feasible x0 and ray d (d>=0, A d>=0, c.d<0),
    found by enumerating the normalised recession cone.
    """
    c, A, b = vec(c), mat(A), vec(b)
    n, m = len(c), len(A)
    best = _enumerate_best(c, A, b)
    if best is None:
        return {"status": "infeasible"}
    value, x = best
    # Unbounded iff exists d>=0, A d>=0, c.d<0; normalise sum d = 1.
    A_aux = [list(r) for r in A] + [[ONE] * n, [F(-1)] * n]
    b_aux = [ZERO] * m + [ONE, F(-1)]
    aux = _enumerate_best(c, A_aux, b_aux)
    if aux is not None and aux[0] < 0:
        return {"status": "unbounded", "x0": x, "ray": aux[1]}
    # Dual: max b.y s.t. A^T y <= c, y>=0  ==  min (-b).y, (-A^T) y >= -c.
    neg_AT = [[-A[i][j] for i in range(m)] for j in range(n)]
    dual_best = _enumerate_best([-t for t in b], neg_AT, [-t for t in c])
    if dual_best is None:
        # Primal feasible + bounded but dual infeasible would refute
        # strong duality; surface it, never paper over it.
        return {"status": "ERROR_dual_infeasible", "x": x, "value": value}
    y = dual_best[1]
    return {"status": "optimal", "x": x, "y": y, "value": value}


# ---------------------------------------------------------------------------
# Solver 2: exact two-phase revised simplex, Bland's rule
# ---------------------------------------------------------------------------

def _revised_simplex(M, rhs, c, basis, max_iter=10000):
    """min c.z s.t. M z = rhs, z >= 0, from a feasible basis.

    Exact Fractions; Bland's rule (smallest-index entering, smallest
    basis-index leaving among ratio ties) prevents cycling.
    Returns (status, basis, z, pi, ray_z) where pi = c_B B^{-1} is the
    equality-form dual vector, and ray_z is set iff unbounded.
    Basis inverse is recomputed from scratch each iteration: O(m^3)
    exact ops per pivot, chosen for auditability over speed.
    """
    m = len(M)
    N = len(c)
    basis = list(basis)
    for _ in range(max_iter):
        B = [[M[i][basis[k]] for k in range(m)] for i in range(m)]
        Binv = invert(B)
        assert Binv is not None, "singular basis"
        xB = [dot(Binv[i], rhs) for i in range(m)]
        assert all(t >= 0 for t in xB), "basis lost primal feasibility"
        cB = [c[basis[k]] for k in range(m)]
        pi = [sum(cB[k] * Binv[k][i] for k in range(m)) for i in range(m)]
        in_basis = set(basis)
        entering = None
        for j in range(N):  # Bland: smallest index with reduced cost < 0
            if j in in_basis:
                continue
            rc = c[j] - sum(pi[i] * M[i][j] for i in range(m))
            if rc < 0:
                entering = j
                break
        z = [ZERO] * N
        for k in range(m):
            z[basis[k]] = xB[k]
        if entering is None:
            return ("optimal", basis, z, pi, None)
        direction = [sum(Binv[i][k] * M[k][entering] for k in range(m))
                     for i in range(m)]
        if all(t <= 0 for t in direction):
            ray = [ZERO] * N
            ray[entering] = ONE
            for k in range(m):
                ray[basis[k]] = -direction[k]
            return ("unbounded", basis, z, pi, ray)
        ratios = [(xB[k] / direction[k], basis[k], k)
                  for k in range(m) if direction[k] > 0]
        min_ratio = min(r[0] for r in ratios)
        leaving_pos = min((r for r in ratios if r[0] == min_ratio),
                          key=lambda r: r[1])[2]  # Bland tie-break
        basis[leaving_pos] = entering
    raise RuntimeError("simplex iteration cap exceeded")


def simplex_solve(c, A, b, senses, budget=10000):
    """min c.x s.t. rows A_i.x sense_i b_i, x >= 0. senses in {">=", "="}.

    Standard form: each row is scaled by sigma_i = sign(b_i) (sigma=+1
    if b_i>=0) so rhs >= 0; ">=" rows get a slack (+1 after flip,
    -1 surplus if unflipped); "=" rows get none. Dual recovery:
    y_i = sigma_i * pi_i, which gives A^T y <= c and b.y = rhs.pi;
    y_i >= 0 on ">=" rows follows from the slack column's dual
    constraint. The independent checker re-verifies all of this.
    """
    c, A, b = vec(c), mat(A), vec(b)
    n, m = len(c), len(A)
    assert len(senses) == m and all(s in (">=", "=") for s in senses)
    sigma = [ONE if b[i] >= 0 else F(-1) for i in range(m)]
    slack_of = {}
    N = n
    for i in range(m):
        if senses[i] == ">=":
            slack_of[i] = N
            N += 1
    M, rhs = [], []
    for i in range(m):
        row = [sigma[i] * t for t in A[i]] + [ZERO] * (N - n)
        if senses[i] == ">=":
            # unflipped: A x - s = b ; flipped: -A x + s = -b
            row[slack_of[i]] = -sigma[i]
        M.append(row)
        rhs.append(sigma[i] * b[i])
    c_std = list(c) + [ZERO] * (N - n)

    # Phase I: artificials, min sum of artificials.
    M1 = [list(M[i]) + [ONE if k == i else ZERO for k in range(m)]
          for i in range(m)]
    c1 = [ZERO] * N + [ONE] * m
    status, basis, z1, pi1, _ = _revised_simplex(
        M1, rhs, c1, [N + i for i in range(m)], max_iter=budget)
    assert status == "optimal"  # phase I is bounded below by 0
    phase1_value = dot(c1, z1)
    if phase1_value > 0:
        # Farkas certificate from phase-I duals (see DESIGN.md).
        y = [sigma[i] * pi1[i] for i in range(m)]
        return {"status": "infeasible", "farkas_y": y,
                "phase1_value": phase1_value}

    # Drive artificials out of the basis; drop genuinely redundant rows.
    keep_rows = list(range(m))
    if any(j >= N for j in basis):
        B = [[M1[i][basis[k]] for k in range(m)] for i in range(m)]
        Binv = invert(B)
        drop = []
        for pos in range(m):
            if basis[pos] < N:
                continue
            # Row pos of B^{-1} M over non-artificial columns.
            row = [sum(Binv[pos][k] * M[k][j] for k in range(m))
                   for j in range(N)]
            cand = [j for j in range(N) if row[j] != 0 and j not in basis]
            if cand:
                basis[pos] = cand[0]
                B = [[M1[i][basis[k]] for k in range(m)] for i in range(m)]
                Binv = invert(B)
            else:
                drop.append(pos)
        if drop:
            keep_rows = [i for i in range(m) if i not in drop]
            basis = [basis[k] for k in range(m) if k not in drop]
            M = [M[i] for i in keep_rows]
            rhs = [rhs[i] for i in keep_rows]

    status, basis, z, pi, ray_z = _revised_simplex(M, rhs, c_std, basis,
                                                   max_iter=budget)
    x = z[:n]
    if status == "unbounded":
        return {"status": "unbounded", "x0": x, "ray": ray_z[:n]}
    y = [ZERO] * m
    for idx, i in enumerate(keep_rows):
        y[i] = sigma[i] * pi[idx]
    return {"status": "optimal", "x": x, "y": y, "value": dot(c, x)}


# ---------------------------------------------------------------------------
# Independent certificate checker (separate code path from both solvers;
# calls neither solver nor the linear-algebra helpers above)
# ---------------------------------------------------------------------------

SUPPORTED_SENSES = (">=", "<=", "=")


def _is_seq(v):
    return isinstance(v, (list, tuple))


def _coerce_vec(v, name):
    """(exact vector, []) or (None, [reason]).  Fail-closed: only
    list/tuple of int (not bool) / Fraction entries is accepted;
    float, bool, str, Decimal, complex, None, generators, ... are
    refused before any evaluation."""
    if not _is_seq(v):
        return None, ["%s is not a list/tuple vector" % name]
    try:
        return vec(v), []
    except TypeError as exc:
        return None, ["%s has a non-exact entry: %s" % (name, exc)]


def _coerce_mat(A):
    """(exact matrix, []) or (None, [reason]); rows must all be
    list/tuple vectors of one common length (checked by caller
    against the problem dimension where one is known)."""
    if not _is_seq(A):
        return None, ["A is not a list/tuple of rows"]
    rows = []
    for i, row in enumerate(A):
        r, reasons = _coerce_vec(row, "A[%d]" % i)
        if reasons:
            return None, reasons
        rows.append(r)
    return rows, []


def _validate_senses(senses, m):
    """[] iff senses is a list/tuple of length m over SUPPORTED_SENSES.
    Anything else (including "<", ">", "==", "", None, a bare string)
    is refused: an unrecognised sense must never be silently ignored
    (fourth review R4-01: senses=["<="] was dropped by check_ray and
    a bounded LP was certified unbounded)."""
    if not _is_seq(senses):
        return ["senses is not a list/tuple"]
    if len(senses) != m:
        return ["dimension mismatch: len(senses)=%d, rows=%d"
                % (len(senses), m)]
    bad = [s for s in senses if s not in SUPPORTED_SENSES]
    if bad:
        return ["unsupported sense(s) %r; supported: %s"
                % (bad, ", ".join(SUPPORTED_SENSES))]
    return []


def _validate_common(A, b, senses, n):
    """Validate (A, b, senses) against column count n (None = infer
    from A's rows, requiring them mutually consistent).  Returns
    (A_exact, b_exact, reasons); evaluation may proceed only when
    reasons is empty.  Dimensions, senses, and exact types are all
    checked here, before any arithmetic on the values."""
    if not _is_seq(A):
        return None, None, ["A is not a list/tuple of rows"]
    if not _is_seq(b):
        return None, None, ["b is not a list/tuple vector"]
    m = len(A)
    if len(b) != m:
        return None, None, ["dimension mismatch: len(b)=%d, rows=%d"
                            % (len(b), m)]
    reasons = _validate_senses(senses, m)
    if reasons:
        return None, None, reasons
    A_exact, reasons = _coerce_mat(A)
    if reasons:
        return None, None, reasons
    widths = {len(row) for row in A_exact}
    if len(widths) > 1:
        return None, None, ["row length mismatch: widths %s"
                            % sorted(widths)]
    if n is not None and widths and widths != {n}:
        return None, None, ["row length mismatch: width %s, n=%d"
                            % (sorted(widths), n)]
    b_exact, reasons = _coerce_vec(b, "b")
    if reasons:
        return None, None, reasons
    return A_exact, b_exact, []


def check_certificate(c, A, b, senses, x, y):
    """Verify (x, y) certifies optimality. Returns (ok, reasons).

    Primal: min c.x s.t. A_i.x sense_i b_i, x >= 0, with senses in
    {">=", "<=", "="} (the solver emits only ">=" / "="; "<=" is
    supported here correctly rather than ignored or refused).
    Checks, all exact and fail-closed (dimensions, supported
    senses, and int/Fraction entry types are validated before any
    evaluation; malformed input is refused, never raised on):
    x >= 0; each primal row sense; dual sign y_i >= 0 on ">=" rows,
    y_i <= 0 on "<=" rows, y_i free on "=" rows; (A^T y)_j <= c_j
    for all j; b.y == c.x.  Weak duality then gives optimality;
    no solver output is trusted.
    """
    for name, v in (("c", c), ("x", x), ("y", y)):
        if not _is_seq(v):
            return (False, ["%s is not a list/tuple vector" % name])
    n = len(c)
    if len(x) != n:
        return (False, ["dimension mismatch: len(x)=%d, len(c)=%d"
                        % (len(x), n)])
    if _is_seq(A) and len(y) != len(A):
        return (False, ["dimension mismatch: len(y)=%d, rows=%d"
                        % (len(y), len(A))])
    A, b, reasons = _validate_common(A, b, senses, n)
    if reasons:
        return (False, reasons)
    m = len(A)
    coerced = {}
    for name, v in (("c", c), ("x", x), ("y", y)):
        coerced[name], reasons = _coerce_vec(v, name)
        if reasons:
            return (False, reasons)
    c, x, y = coerced["c"], coerced["x"], coerced["y"]
    reasons = []
    for j in range(n):
        if x[j] < 0:
            reasons.append("x[%d] < 0" % j)
    for i in range(m):
        lhs = sum(A[i][j] * x[j] for j in range(n))
        if senses[i] == ">=" and lhs < b[i]:
            reasons.append("primal row %d violated: %s < %s"
                           % (i, fmt(lhs), fmt(b[i])))
        if senses[i] == "<=" and lhs > b[i]:
            reasons.append("primal row %d violated: %s > %s"
                           % (i, fmt(lhs), fmt(b[i])))
        if senses[i] == "=" and lhs != b[i]:
            reasons.append("primal equality row %d violated: %s != %s"
                           % (i, fmt(lhs), fmt(b[i])))
        if senses[i] == ">=" and y[i] < 0:
            reasons.append("y[%d] < 0 on a >= row" % i)
        if senses[i] == "<=" and y[i] > 0:
            reasons.append("y[%d] > 0 on a <= row" % i)
    for j in range(n):
        lhs = sum(A[i][j] * y[i] for i in range(m))
        if lhs > c[j]:
            reasons.append("dual constraint %d violated: %s > %s"
                           % (j, fmt(lhs), fmt(c[j])))
    primal_obj = sum(c[j] * x[j] for j in range(n))
    dual_obj = sum(b[i] * y[i] for i in range(m))
    if primal_obj != dual_obj:
        reasons.append("objective gap: c.x=%s b.y=%s"
                       % (fmt(primal_obj), fmt(dual_obj)))
    return (len(reasons) == 0, reasons)


def check_farkas(A, b, senses, y):
    """Verify infeasibility certificate: y_i >= 0 on ">=" rows,
    y_i <= 0 on "<=" rows, y_i free on "=" rows, A^T y <= 0,
    b.y > 0. (Then any primal-feasible x >= 0 would give
    0 >= (A^T y).x = y.(A x) >= y.b > 0, contradiction; the middle
    inequality uses exactly the sign convention above.)
    Fail-closed: dimensions, supported senses, and int/Fraction
    entry types are validated before any evaluation."""
    if not _is_seq(y):
        return (False, ["y is not a list/tuple vector"])
    if _is_seq(A) and len(y) != len(A):
        return (False, ["dimension mismatch: len(y)=%d, rows=%d"
                        % (len(y), len(A))])
    A, b, reasons = _validate_common(A, b, senses, None)
    if reasons:
        return (False, reasons)
    y, reasons = _coerce_vec(y, "y")
    if reasons:
        return (False, reasons)
    m = len(A)
    n = len(A[0]) if m else 0
    reasons = []
    for i in range(m):
        if senses[i] == ">=" and y[i] < 0:
            reasons.append("y[%d] < 0 on a >= row" % i)
        if senses[i] == "<=" and y[i] > 0:
            reasons.append("y[%d] > 0 on a <= row" % i)
    for j in range(n):
        lhs = sum(A[i][j] * y[i] for i in range(m))
        if lhs > 0:
            reasons.append("Farkas dual constraint %d violated: %s > 0"
                           % (j, fmt(lhs)))
    if sum(b[i] * y[i] for i in range(m)) <= 0:
        reasons.append("b.y not > 0")
    return (len(reasons) == 0, reasons)


def check_ray(c, A, b, senses, x0, d):
    """Verify unboundedness certificate: x0 primal feasible
    (x0 >= 0 and each row sense), d >= 0, A_i.d >= 0 on ">=" rows,
    A_i.d <= 0 on "<=" rows, A_i.d = 0 on "=" rows, c.d < 0.
    Fail-closed: dimensions, supported senses, and int/Fraction
    entry types are validated before any evaluation."""
    for name, v in (("c", c), ("x0", x0), ("d", d)):
        if not _is_seq(v):
            return (False, ["%s is not a list/tuple vector" % name])
    n = len(c)
    if len(x0) != n or len(d) != n:
        return (False, ["dimension mismatch: len(c)=%d, len(x0)=%d, "
                        "len(d)=%d" % (n, len(x0), len(d))])
    A, b, reasons = _validate_common(A, b, senses, n)
    if reasons:
        return (False, reasons)
    coerced = {}
    for name, v in (("c", c), ("x0", x0), ("d", d)):
        coerced[name], reasons = _coerce_vec(v, name)
        if reasons:
            return (False, reasons)
    c, x0, d = coerced["c"], coerced["x0"], coerced["d"]
    m = len(A)
    reasons = []
    if any(t < 0 for t in x0):
        reasons.append("x0 has negative entry")
    if any(t < 0 for t in d):
        reasons.append("ray has negative entry")
    for i in range(m):
        lhs0 = sum(A[i][j] * x0[j] for j in range(n))
        lhsd = sum(A[i][j] * d[j] for j in range(n))
        if senses[i] == ">=" and lhs0 < b[i]:
            reasons.append("x0 violates row %d" % i)
        if senses[i] == "<=" and lhs0 > b[i]:
            reasons.append("x0 violates row %d" % i)
        if senses[i] == "=" and lhs0 != b[i]:
            reasons.append("x0 violates equality row %d" % i)
        if senses[i] == ">=" and lhsd < 0:
            reasons.append("ray decreases row %d" % i)
        if senses[i] == "<=" and lhsd > 0:
            reasons.append("ray increases row %d" % i)
        if senses[i] == "=" and lhsd != 0:
            reasons.append("ray moves equality row %d" % i)
    if sum(c[j] * d[j] for j in range(n)) >= 0:
        reasons.append("c.d not < 0")
    return (len(reasons) == 0, reasons)


# ---------------------------------------------------------------------------
# Contextuality mismatch model
#
# Variables V (each binary here), contexts C (tuples of variables),
# empirical table e[C][outcome tuple] >= 0, sum = 1 per context.
# A global joint is q over all assignments g in {0,1}^V, q>=0, sum q=1;
# its context marginals p_C are exactly the local / non-contextual
# tables. Mismatch:
#     d(e) = min_q  (1/|contexts|) * sum_C  TV(e_C, p_C),
#     TV = (1/2) * L1 distance.  So d in [0,1], d=0 iff a global joint
#     reproduces e exactly. Also reported: sum_C ||e_C-p_C||_1 = 2|C| d.
#
# LP: variables (q_g, u_{C,o}); min (1/|C|) sum u  s.t. sum q = 1,
# u_{C,o} >= p_{C,o}(q) - e_{C,o}, q,u >= 0. (The companion constraints
# u >= e-p are redundant: sum_o (p-e)=0 forces sum_o u >= sum_o max(p-e,0)
# = TV at the optimum; see DESIGN.md.)
#
# Dual witness (Bell functional): with w_{C,o} the duals of the u-rows
# and alpha the dual of sum q = 1, W = |C| w, beta = |C| alpha satisfy
# 0<=W<=1, beta <= min_g sum_C W_{C,g|C}, and d = (beta - sum W e)/|C|.
# ---------------------------------------------------------------------------

def validate_empirical(contexts, e):
    """Return list of defects; empty iff e is a bona fide empirical model."""
    defects = []
    for C in contexts:
        table = e[C]
        if set(table.keys()) != set(product([0, 1], repeat=len(C))):
            defects.append("context %s: outcome set wrong" % (C,))
            continue
        if any(fr(v) < 0 for v in table.values()):
            defects.append("context %s: negative probability" % (C,))
        total = sum(fr(v) for v in table.values())
        if total != 1:
            defects.append("context %s: probabilities sum to %s"
                           % (C, fmt(total)))
    return defects


def marginal_consistency(variables, contexts, e):
    """No-signalling / marginal consistency: for each variable, its
    marginal must agree across all contexts containing it.
    Returns (ok, list of (variable, context, P(var=1)))."""
    ok = True
    report = []
    for v in variables:
        seen = None
        for C in contexts:
            if v not in C:
                continue
            pos = C.index(v)
            p1 = sum(fr(prob) for outcome, prob in e[C].items()
                     if outcome[pos] == 1)
            report.append((v, C, p1))
            if seen is None:
                seen = p1
            elif p1 != seen:
                ok = False
    return (ok, report)


def mismatch_lp(variables, contexts, e):
    """Build the mismatch LP. Returns (c, A, b, senses, assignments,
    u_index) where u_index maps (context, outcome) -> variable index."""
    assignments = list(product([0, 1], repeat=len(variables)))
    var_pos = {v: i for i, v in enumerate(variables)}
    outcomes = {C: list(product([0, 1], repeat=len(C))) for C in contexts}
    u_index = {}
    idx = len(assignments)
    for C in contexts:
        for o in outcomes[C]:
            u_index[(C, o)] = idx
            idx += 1
    nvars = idx
    c = [ZERO] * nvars
    for key in u_index:
        c[u_index[key]] = F(1, len(contexts))
    A, b, senses = [], [], []
    row = [ZERO] * nvars
    for gi in range(len(assignments)):
        row[gi] = ONE
    A.append(row)
    b.append(ONE)
    senses.append("=")
    for C in contexts:
        positions = [var_pos[v] for v in C]
        for o in outcomes[C]:
            row = [ZERO] * nvars
            row[u_index[(C, o)]] = ONE
            for gi, g in enumerate(assignments):
                if tuple(g[p] for p in positions) == o:
                    row[gi] = F(-1)
            A.append(row)
            b.append(-fr(e[C][o]))
            senses.append(">=")
    return c, A, b, senses, assignments, u_index


def solve_mismatch(name, variables, contexts, e):
    """Solve + independently certify the mismatch LP; extract witness."""
    defects = validate_empirical(contexts, e)
    assert not defects, (name, defects)
    c, A, b, senses, assignments, u_index = mismatch_lp(
        variables, contexts, e)
    res = simplex_solve(c, A, b, senses)
    assert res["status"] == "optimal", (name, res["status"])
    ok, reasons = check_certificate(c, A, b, senses, res["x"], res["y"])
    assert ok, (name, reasons)
    d = res["value"]
    k = len(contexts)
    alpha = res["y"][0]
    W = {}
    for (C, o), ui in u_index.items():
        # u-rows follow the equality row, in u_index insertion order
        row_i = 1 + list(u_index.keys()).index((C, o))
        W[(C, o)] = k * res["y"][row_i]
    beta = k * alpha
    # Independent witness verification (not via LP machinery):
    var_pos = {v: i for i, v in enumerate(variables)}
    min_g = None
    for g in assignments:
        s = ZERO
        for C in contexts:
            o = tuple(g[var_pos[v]] for v in C)
            s += W[(C, o)]
        if min_g is None or s < min_g:
            min_g = s
    sum_We = sum(W[(C, o)] * fr(e[C][o]) for (C, o) in W)
    assert all(ZERO <= W[key] <= ONE for key in W), name
    assert beta <= min_g, (name, fmt(beta), fmt(min_g))
    assert (beta - sum_We) / k == d, (name, "witness does not attain d")
    q = res["x"][:len(assignments)]
    return {
        "name": name, "d": d, "sum_L1": 2 * k * d, "q": q,
        "assignments": assignments, "W": W, "beta": beta,
        "min_g_W": min_g, "sum_We": sum_We,
        "lp": (c, A, b, senses), "x": res["x"], "y": res["y"],
        "u_index": u_index,
    }


def chsh_table(prob_fn):
    """CHSH empirical model: variables a0,a1,b0,b1; contexts (a_x,b_y).
    prob_fn(x, y, a, b) -> Fraction."""
    variables = ["a0", "a1", "b0", "b1"]
    contexts = [("a0", "b0"), ("a0", "b1"), ("a1", "b0"), ("a1", "b1")]
    e = {}
    for xi, x in enumerate([0, 1]):
        for yi, y in enumerate([0, 1]):
            C = contexts[2 * xi + yi]
            e[C] = {(a, bb): fr(prob_fn(x, y, a, bb))
                    for a in (0, 1) for bb in (0, 1)}
    return variables, contexts, e


def chsh_S(contexts, e):
    """CHSH value S = E00+E01+E10-E11, E_xy = sum (-1)^(a+b) e_xy(a,b)."""
    E = []
    for C in contexts:
        total = ZERO
        for (a, bb), prob in e[C].items():
            sign = ONE if (a + bb) % 2 == 0 else F(-1)
            total += sign * fr(prob)
        E.append(total)
    return E, E[0] + E[1] + E[2] - E[3]


# ---------------------------------------------------------------------------
# Controls / main

# ---------------------------------------------------------------------------
# 1. Solver + checker: hand instances, mutations, budget refusal
# ---------------------------------------------------------------------------

def budgeted(c, A, b, senses, budget):
    """Budget exhaustion = refusal, never a verdict (020 Thm 1b form)."""
    try:
        return simplex_solve(c, A, b, senses, budget=budget)
    except RuntimeError:
        return {"status": "refusal"}

# hand LP: min x1+x2 s.t. 2x1+x2>=4, x1+2x2>=4  -> 8/3 at (4/3,4/3)
c, A, b, senses = [1, 1], [[2, 1], [1, 2]], [4, 4], [">=", ">="]
rv = vertex_solve(c, A, b)
rs = simplex_solve(c, A, b, senses)
check("witness", rv["status"] == rs["status"] == "optimal", "hand LP optimal")
check("witness", rv["value"] == rs["value"] == F(8, 3), "hand LP value 8/3")
for r in (rv, rs):
    ok, why = check_certificate(c, A, b, senses, r["x"], r["y"])
    check("witness", ok, f"hand LP certificate accepted {why}")
x, y = rs["x"], rs["y"]
# mutations: every perturbed certificate must be rejected
muts = [
    ("perturbed dual", x, [y[0] + F(1, 1000), y[1]]),
    ("perturbed primal", [x[0] - F(1, 1000), x[1]], y),
    ("suboptimal primal", [F(2), F(2)], y),
    ("zero dual", x, [ZERO, ZERO]),
    ("negative dual", x, [F(-1, 3), y[1]]),
    ("scaled dual", x, [2 * y[0], 2 * y[1]]),
]
for label, mx, my in muts:
    ok, _ = check_certificate(c, A, b, senses, mx, my)
    check("witness", not ok, f"mutation rejected: {label}")
# weak duality on a feasible grid: y.b <= c.x for all feasible pairs
for x1 in range(5):
    for x2 in range(5):
        if 2 * x1 + x2 >= 4 and x1 + 2 * x2 >= 4:
            for y1 in [F(k, 4) for k in range(3)]:
                for y2 in [F(k, 4) for k in range(3)]:
                    if 2 * y1 + y2 <= 1 and y1 + 2 * y2 <= 1:
                        check("finite-exhaustive",
                              4 * y1 + 4 * y2 <= x1 + x2,
                              "weak duality grid")
# budget: 0 pivots -> refusal (not a verdict); ample budget -> optimal
check("witness", budgeted(c, A, b, senses, 0)["status"] == "refusal",
      "budget exhaustion is refusal")
check("witness", budgeted(c, A, b, senses, 100)["status"] == "optimal",
      "ample budget solves")

# infeasible: x>=1, -x>=-0 i.e. x<=0 via row -x>=0... use x>=2, -x>=-1
c2, A2, b2, s2 = [1], [[1], [-1]], [2, -1], [">=", ">="]
r2 = simplex_solve(c2, A2, b2, s2)
check("witness", r2["status"] == "infeasible", "infeasible detected")
ok, why = check_farkas(A2, b2, s2, r2["farkas_y"])
check("witness", ok, f"Farkas certificate accepted {why}")
ok, _ = check_farkas(A2, b2, s2, [ZERO, ZERO])
check("witness", not ok, "bogus Farkas (zero) rejected")
ok, _ = check_farkas(A2, b2, s2, [-t for t in r2["farkas_y"]])
check("witness", not ok, "sign-flipped Farkas rejected")

# unbounded: min -x s.t. x>=1
c3, A3, b3, s3 = [-1], [[1]], [1], [">="]
r3 = simplex_solve(c3, A3, b3, s3)
check("witness", r3["status"] == "unbounded", "unbounded detected")
ok, why = check_ray(c3, A3, b3, s3, r3["x0"], r3["ray"])
check("witness", ok, f"ray certificate accepted {why}")
ok, _ = check_ray(c3, A3, b3, s3, r3["x0"], [ZERO])
check("witness", not ok, "zero ray rejected")
# ray without base point certifies nothing (020 Thm 1d fence, Lean
# ray_without_base): A=0,b=1,c=-1,d=1 has d>=0,Ad=0,c.d<0 yet no
# feasible point exists; Farkas y=-1 (equality form) excludes it.
check("witness", F(-1) * 1 < 0 and 0 * F(-1) >= 0,
      "equality Farkas witness signs")
for gx in [F(k, 4) for k in range(9)]:
    check("finite-exhaustive", 0 * gx != 1,
          "no feasible point despite descent direction")
ok, _ = check_ray([-1], [[0]], [1], ["="], [ZERO], [ONE])
check("witness", not ok, "ray checker refuses infeasible base point")

# redundant equality rows / degenerate duplicate rows
r4 = simplex_solve([0, 1], [[1, 1], [2, 2]], [1, 2], ["=", "="])
check("witness", r4["status"] == "optimal" and r4["value"] == 0,
      "redundant-row LP optimal")
ok, why = check_certificate([0, 1], [[1, 1], [2, 2]], [1, 2],
                            ["=", "="], r4["x"], r4["y"])
check("witness", ok, f"redundant-row certificate {why}")
r5 = simplex_solve([1, 1], [[1, 1], [1, 1]], [1, 1], [">=", ">="])
ok, why = check_certificate([1, 1], [[1, 1], [1, 1]], [1, 1],
                            [">=", ">="], r5["x"], r5["y"])
check("witness", r5["value"] == 1 and ok, f"duplicate-row LP {why}")

# fail-closed checker controls (fourth review R4-01): an unrecognised
# sense must never be silently ignored, "<=" is handled correctly
# (dual sign y<=0, ray A.d<=0), and dimensions / exact entry types
# are validated before evaluation in ALL THREE checkers.  The solver
# emits only ">=" / "=" (assert in simplex_solve); "<=" acceptance
# below is checker-side correctness, not a solver claim.
# Exact review example: bounded min -x s.t. x>=0, x<=0 was certified
# unbounded by check_ray([-1], [[1]], [0], ["<="], [0], [1]).
ok, why = check_ray([-1], [[1]], [0], ["<="], [0], [1])
check("witness", not ok, f"R4-01 review example rejected {why}")
ok, why = check_ray([-1], [[1], [1]], [0, 0], [">=", "<="], [0], [1])
check("witness", not ok, f"R4-01 review example, x>=0 explicit {why}")
# "<=" handled correctly, positive detection both ways:
# min -x s.t. x<=1, x>=0: optimum x=1, dual y=-1 (sign y<=0).
ok, why = check_certificate([-1], [[1]], [1], ["<="], [1], [-1])
check("witness", ok, f"<= certificate accepted {why}")
ok, _ = check_certificate([-1], [[1]], [1], ["<="], [1], [1])
check("witness", not ok, "<= certificate, wrong dual sign rejected")
ok, _ = check_certificate([0], [[1]], [0], ["<="], [5], [0])
check("witness", not ok, "<= primal violation rejected (was ignored)")
# Farkas: x<=0 and x>=1 infeasible, y=(-1, 1); sign-flip rejected.
ok, why = check_farkas([[1], [1]], [0, 1], ["<=", ">="], [-1, 1])
check("witness", ok, f"<= Farkas accepted {why}")
ok, _ = check_farkas([[1], [1]], [0, 1], ["<=", ">="], [1, -1])
check("witness", not ok, "<= Farkas, wrong signs rejected")
# Ray: min -x s.t. -x<=0 is genuinely unbounded, d=1, A.d=-1<=0.
ok, why = check_ray([-1], [[-1]], [0], ["<="], [0], [1])
check("witness", ok, f"<= ray accepted {why}")
ok, _ = check_ray([-1], [[-1]], [0], ["<="], [-1], [1])
check("witness", not ok, "<= ray, infeasible base rejected")
# Unsupported senses refused by every checker, on otherwise-valid
# certificates (ignoring the sense would have accepted each one).
for bad_sense in ["<", ">", "==", "", None, 1]:
    ok, _ = check_certificate([1], [[1]], [1], [bad_sense], [1], [1])
    check("finite-exhaustive", not ok,
          f"certificate refuses sense {bad_sense!r}")
    ok, _ = check_farkas([[1], [-1]], [2, -1], [bad_sense, ">="], [1, 1])
    check("finite-exhaustive", not ok,
          f"Farkas refuses sense {bad_sense!r}")
    ok, _ = check_ray([-1], [[1]], [1], [bad_sense], [1], [1])
    check("finite-exhaustive", not ok,
          f"ray refuses sense {bad_sense!r}")
# Dimension mismatches refused by every checker (no exception).
dim_cases = [
    ("cert x short", lambda: check_certificate(
        [1, 1], [[1, 1]], [1], [">="], [1], [1])),
    ("cert y short", lambda: check_certificate(
        [1], [[1], [1]], [1, 1], [">=", ">="], [1], [1])),
    ("cert b short", lambda: check_certificate(
        [1], [[1], [1]], [1], [">=", ">="], [1], [1, 0])),
    ("cert senses short", lambda: check_certificate(
        [1], [[1], [1]], [1, 1], [">="], [1], [1, 0])),
    ("cert row narrow", lambda: check_certificate(
        [1, 1], [[1]], [1], [">="], [1, 0], [1])),
    ("cert row wide", lambda: check_certificate(
        [1], [[1, 1]], [1], [">="], [1], [1])),
    ("farkas b short", lambda: check_farkas(
        [[1], [-1]], [2], [">=", ">="], [1, 1])),
    ("farkas senses short", lambda: check_farkas(
        [[1], [-1]], [2, -1], [">="], [1, 1])),
    ("farkas y short", lambda: check_farkas(
        [[1], [-1]], [2, -1], [">=", ">="], [1])),
    ("farkas ragged rows", lambda: check_farkas(
        [[1], [-1, 0]], [2, -1], [">=", ">="], [1, 1])),
    ("ray x0 short", lambda: check_ray(
        [-1, 0], [[1, 0]], [1], [">="], [1], [1, 0])),
    ("ray d short", lambda: check_ray(
        [-1, 0], [[1, 0]], [1], [">="], [1, 0], [1])),
    ("ray row narrow", lambda: check_ray(
        [-1, 0], [[1]], [1], [">="], [1, 0], [1, 0])),
    ("ray senses long", lambda: check_ray(
        [-1], [[1]], [1], [">=", ">="], [1], [1])),
    ("ray b long", lambda: check_ray(
        [-1], [[1]], [1, 1], [">="], [1], [1])),
]
for label, thunk in dim_cases:
    ok, _ = thunk()
    check("finite-exhaustive", not ok, f"dimension refusal: {label}")
# Non-exact entry types refused by every checker, on otherwise-valid
# certificates (float even when integral, bool, str, None, complex),
# and non-sequence containers refused rather than raised on.
type_cases = [
    ("cert c float", lambda: check_certificate(
        [1.0], [[1]], [1], [">="], [1], [1])),
    ("cert A bool", lambda: check_certificate(
        [1], [[True]], [1], [">="], [1], [1])),
    ("cert x float", lambda: check_certificate(
        [1], [[1]], [1], [">="], [1.0], [1])),
    ("cert y str", lambda: check_certificate(
        [1], [[1]], [1], [">="], [1], ["1"])),
    ("cert c not a vector", lambda: check_certificate(
        1, [[1]], [1], [">="], [1], [1])),
    ("cert senses bare string", lambda: check_certificate(
        [1], [[1]], [1], ">=", [1], [1])),
    ("farkas A float", lambda: check_farkas(
        [[1.0], [-1]], [2, -1], [">=", ">="], [1, 1])),
    ("farkas y bool", lambda: check_farkas(
        [[1], [-1]], [2, -1], [">=", ">="], [True, 1])),
    ("farkas b None", lambda: check_farkas(
        [[1], [-1]], [2, None], [">=", ">="], [1, 1])),
    ("farkas A not rows", lambda: check_farkas(
        1, [2], [">="], [1])),
    ("ray d float", lambda: check_ray(
        [-1], [[1]], [1], [">="], [1], [1.0])),
    ("ray c complex", lambda: check_ray(
        [complex(-1, 0)], [[1]], [1], [">="], [1], [1])),
    ("ray x0 None entry", lambda: check_ray(
        [-1], [[1]], [1], [">="], [None], [1])),
    ("ray d not a vector", lambda: check_ray(
        [-1], [[1]], [1], [">="], [1], 1)),
]
for label, thunk in type_cases:
    ok, _ = thunk()
    check("finite-exhaustive", not ok, f"non-exact refusal: {label}")

# random cross-check: vertex enumeration vs simplex, all certified
rng = random.Random(20261213)
statuses = {}
for trial in range(100):
    n = rng.randint(1, 3)
    m = rng.randint(1, 4)
    rc = [rng.randint(-3, 3) for _ in range(n)]
    rA = [[rng.randint(-2, 3) for _ in range(n)] for _ in range(m)]
    rb = [rng.randint(-2, 4) for _ in range(m)]
    rsenses = [">="] * m
    sv = vertex_solve(rc, rA, rb)
    ss = simplex_solve(rc, rA, rb, rsenses)
    check("finite-exhaustive", sv["status"] == ss["status"],
          f"random LP {trial} status agreement")
    statuses[ss["status"]] = statuses.get(ss["status"], 0) + 1
    if ss["status"] == "optimal":
        check("finite-exhaustive", sv["value"] == ss["value"],
              f"random LP {trial} value agreement")
        ok, why = check_certificate(rc, rA, rb, rsenses, ss["x"], ss["y"])
        check("finite-exhaustive", ok, f"random LP {trial} cert {why}")
    elif ss["status"] == "infeasible":
        ok, why = check_farkas(rA, rb, rsenses, ss["farkas_y"])
        check("finite-exhaustive", ok, f"random LP {trial} farkas {why}")
    else:
        ok, why = check_ray(rc, rA, rb, rsenses, ss["x0"], ss["ray"])
        check("finite-exhaustive", ok, f"random LP {trial} ray {why}")
check("witness", len(statuses) == 3,
      f"all three statuses exercised {statuses}")

# ---------------------------------------------------------------------------
# 2. CHSH fixtures from manuscript definitions (020 five certificates)
# ---------------------------------------------------------------------------

def iso_table(v):
    return chsh_table(lambda x, y, a, bb:
                      F(1, 4) * (1 + v * (1 if a == bb else -1)
                                 * (1 if x * y == 0 else -1)))

def defect(name, variables, contexts, e):
    """Return (d_manuscript=sum L1, R_uniform, S or None)."""
    res = solve_mismatch(name, variables, contexts, e)
    k = len(contexts)
    d_ms = res["sum_L1"]            # 020 unhalved
    r_unif = d_ms / 8 if k == 4 else None  # uniform CHSH R = d/8
    return res, d_ms, r_unif

# classical mixture: a=b=0 / a=b=1 equally, every context -> d=0
vars_, ctxs, e_cl = chsh_table(
    lambda x, y, a, bb: F(1, 2) if a == bb else ZERO)
res, d_ms, r_unif = defect("classical", vars_, ctxs, e_cl)
_, S = chsh_S(ctxs, e_cl)
check("witness", d_ms == 0 and r_unif == 0, "classical mixture d=0 R=0")
check("witness", S == 2, "classical mixture S=2 (bound saturating)")

# PR box v=1 -> d=2, R=1/4, S=4
vars_, ctxs, e_pr = iso_table(ONE)
res, d_ms, r_unif = defect("PR", vars_, ctxs, e_pr)
_, S = chsh_S(ctxs, e_pr)
check("witness", d_ms == 2 and r_unif == F(1, 4) and S == 4,
      "PR d=2 R=1/4 S=4")
check("witness", res["d"] == F(1, 4), "PR avg-TV d=1/4 (proto units)")
# dual witness: forbidden-outcome indicator attains beta-sumWe = 2
check("witness", res["beta"] - res["sum_We"] == 1,
      "PR witness value beta-sumWe = k*d = 1")
# mutation: perturb one PR cell by 1/1000 (renormalize partner cell),
# defect must move off 2
e_mut = {C: dict(t) for C, t in e_pr.items()}
C0 = ctxs[0]
e_mut[C0][(0, 0)] -= F(1, 1000)
e_mut[C0][(0, 1)] += F(1, 1000)
res_m, d_mut, _ = defect("PR-mutated", vars_, ctxs, e_mut)
check("witness", d_mut != 2, "perturbed PR cell moves defect")

# near-Tsirelson full-support 17/40 vs 3/40 -> d=4/5, R=1/10, S=14/5
vars_, ctxs, e_fs = chsh_table(
    lambda x, y, a, bb: F(17, 40) if (a ^ bb) == (x & y) else F(3, 40))
check("finite-exhaustive",
      all(p > 0 for t in e_fs.values() for p in t.values()),
      "full-support table: every cell > 0")
res, d_ms, r_unif = defect("full-support", vars_, ctxs, e_fs)
_, S = chsh_S(ctxs, e_fs)
check("witness", d_ms == F(4, 5) and r_unif == F(1, 10) and S == F(14, 5),
      "full-support d=4/5 R=1/10 S=14/5")
check("sanity", F(14, 5) > 2, "full support yet S>2")

# boundary: isotropic v = 1/2 + 1/100000000 -> d=1/25000000
v_b = F(1, 2) + F(1, 100000000)
vars_, ctxs, e_b = iso_table(v_b)
res, d_ms, r_unif = defect("boundary", vars_, ctxs, e_b)
_, S = chsh_S(ctxs, e_b)
check("witness", d_ms == F(1, 25000000), "boundary d=1/25000000")
check("witness", r_unif == F(1, 200000000) and S == 2 + F(1, 25000000),
      "boundary R=d/8, S-2=d on isotropic line")

# triangle: 3 vars, pairwise contexts, unequal outcomes 1/2 each -> d=2
tri_vars = ["a", "b", "c"]
tri_ctxs = [("a", "b"), ("b", "c"), ("a", "c")]
e_tri = {C: {(0, 0): ZERO, (0, 1): F(1, 2), (1, 0): F(1, 2),
             (1, 1): ZERO} for C in tri_ctxs}
res, d_ms, _ = defect("triangle", tri_vars, tri_ctxs, e_tri)
check("witness", d_ms == 2, "triangle d=2 (sum L1 over 3 contexts)")
check("witness", res["d"] == F(1, 3), "triangle avg-TV 1/3")

# isotropic grid: S=4v, d=max(0,4v-2), R=[2v-1]+/4, N=[2v-1]+/2=2R,
# CF=[2v-1]+ (040 Thm 11 arithmetic), boundary v=1/2 clean
for v in [ZERO, F(1, 4), F(1, 2), F(7, 10), F(3, 4), ONE]:
    vars_, ctxs, e_v = iso_table(v)
    res, d_ms, r_unif = defect(f"iso-{v}", vars_, ctxs, e_v)
    _, S = chsh_S(ctxs, e_v)
    t = max(ZERO, 2 * v - 1)
    check("finite-exhaustive", S == 4 * v, f"iso v={v} S=4v")
    check("finite-exhaustive", d_ms == 2 * t, f"iso v={v} d=2[2v-1]+")
    check("finite-exhaustive", r_unif == t / 4, f"iso v={v} R=[2v-1]+/4")
    check("finite-exhaustive", t / 2 == 2 * (t / 4),
          f"iso v={v} N=2R arithmetic")
    ok, _ = marginal_consistency(vars_, ctxs, e_v)
    check("finite-exhaustive", ok, f"iso v={v} no-signalling")

# deterministic assignments: S in {+2,-2}, win count 1 or 3 (not
# always 3: a=(0,0),b=(1,0) wins once -- Lean pr_win_count_odd)
win_counts = {}
for a0, a1, b0, b1 in product([0, 1], repeat=4):
    wins = ((a0 ^ b0) == 0) + ((a0 ^ b1) == 0) + ((a1 ^ b0) == 0) \
        + ((a1 ^ b1) == 1)
    check("finite-exhaustive", wins in (1, 3),
          "deterministic win count odd")
    win_counts[wins] = win_counts.get(wins, 0) + 1
    K = (1 if a0 == b0 else -1) + (1 if a0 == b1 else -1) \
        + (1 if a1 == b0 else -1) - (1 if a1 == b1 else -1)
    check("finite-exhaustive", K in (2, -2), "deterministic K=+-2")
check("witness", win_counts == {1: 8, 3: 8},
      f"win-count distribution {win_counts}")

# signalling table: marginal inconsistency detected; defect positive
vars_, ctxs, e_sig = chsh_table(
    lambda x, y, a, bb: F(1, 2) if a == y else ZERO)
ok, _ = marginal_consistency(vars_, ctxs, e_sig)
check("witness", not ok, "signalling table flagged inconsistent")

# degenerate: single context always has a joint (d=0); empty family
res, d_ms, _ = defect("single", ["a", "b"], [("a", "b")],
                      {("a", "b"): {(0, 0): F(1, 3), (0, 1): F(1, 6),
                                    (1, 0): F(1, 6), (1, 1): F(1, 3)}})
check("witness", d_ms == 0, "single context d=0")
check("sanity", sum([]) == 0, "empty context family: empty sum 0")

# ---------------------------------------------------------------------------
# 3. CF / N_min arithmetic (optima owned; arithmetic + bridges only)
# ---------------------------------------------------------------------------

# p* (040 Thm 12): mixture weights, packing 540/768, CF=19/64,
# N=75/768=25/256, CF-2N=13/128; Q_{5/8}: CF=1/4, N=1/8; reversal.
check("sanity", F(1, 6) + F(1, 3) + F(5, 12) + F(1, 12) == 1,
      "p* mixture weights sum to 1")
check("witness", F(540, 768) == F(45, 64) and 1 - F(45, 64) == F(19, 64),
      "p* packing 540/768 -> CF=19/64")
check("witness", F(75, 768) == F(25, 256), "p* N=75/768=25/256")
check("witness", F(19, 64) - 2 * F(25, 256) == F(13, 128),
      "p* CF-2N=13/128 > 0")
check("witness", F(19, 64) > F(1, 4) and F(25, 256) < F(1, 8),
      "ranking reversal vs Q_{5/8} (CF up, N down)")
check("witness", F(19, 64) <= 7 * F(25, 256),
      "p* CF <= (m-1)N at m=8 contexts (Thm 13 instance)")
# 5x5 (Thm 19): CF=698/925, N=167/925, CF-4N=6/185, ratio>4.
# Direction vectors / Born table not in inventory: arithmetic only,
# quantum realizability supplied (owner file does not show it).
check("witness", F(698, 925) - 4 * F(167, 925) == F(6, 185),
      "5x5 CF-4N=6/185")
check("witness", F(698, 167) > 4, "5x5 CF/N = 698/167 > 4")
check("sanity", F(227, 925) + F(698, 925) == 1,
      "5x5 packing objective 227/925 complements CF")
# 3x3 chained line (Thm 17/18) rational grid: CF=3v-2=4N, v in [2/3,1]
for k in range(9):
    v = F(2, 3) + F(k, 24)
    cf, nmin = 3 * v - 2, (3 * v - 2) / 4
    check("finite-exhaustive", cf == 4 * nmin and cf >= 0,
          f"3x3 v={v} CF=4N")
check("witness", 3 * F(2, 3) - 2 == 0, "3x3 onset v=2/3 CF=0")
# cycle ratio arithmetic (Thm 20): CF=nv-n+1, N=(nv-n+1)/(2n-2)
for n in range(2, 7):
    for v in [F(3, 4), F(7, 8), ONE]:
        cf = n * v - n + 1
        if cf > 0:
            check("finite-exhaustive", cf / (cf / (2 * n - 2)) == 2 * n - 2,
                  f"cycle n={n} ratio 2n-2 arithmetic")
    # parity shadow: #unequal edges around a cycle is even
    for bits in product([0, 1], repeat=n):
        unequal = sum(bits[i] != bits[(i + 1) % n] for i in range(n))
        check("finite-exhaustive", unequal % 2 == 0,
              f"cycle n={n} unequal-edge parity even")
# complete-scenario envelopes (Thm 22) alpha_k/beta_k vs manuscript
# table; quantum realization + unboundedness quantifier supplied.
table = {2: (F(3, 7), F(1, 7), F(3)), 3: (F(46, 73), F(8, 73), F(23, 4)),
         4: (F(43, 59), F(5, 59), F(43, 5)),
         5: (F(92, 117), F(8, 117), F(23, 2)),
         8: (F(427, 491), F(21, 491), F(61, 3)),
         12: (F(4609, 5041), F(143, 5041), F(419, 13))}
for k in range(2, 13):
    s_k = 1 - F(k * k - 1, 3 * k ** 3)
    beta = (1 - s_k) / s_k
    alpha = 1 - 1 / (k * s_k)
    check("finite-exhaustive",
          alpha / beta >= 3 * k - 4 + F(3, k + 1),
          f"envelope k={k} ratio >= 3k-4+3/(k+1)")
    if k in table:
        a0, b0, r0 = table[k]
        check("finite-exhaustive", alpha == a0 and beta == b0
              and alpha / beta == r0, f"envelope k={k} manuscript table")
# signed negative-mass identity: sum|q| = 1 + 2 sum[-q]+, sum q = 1
for q in [(F(3, 2), F(-1, 2)), (F(5, 4), F(1, 4), F(-1, 2)),
          (ONE, ZERO, ZERO), (F(2), F(-1), F(-1), ONE)]:
    check("finite-exhaustive", sum(q) == 1, "signed weights sum 1")
    lhs = sum(abs(t) for t in q)
    rhs = 1 + 2 * sum(max(ZERO, -t) for t in q)
    check("finite-exhaustive", lhs == rhs, "negMass identity instance")
# two disjoint PR scenarios: L1 defects add (2+2=4); CF=1 claim is
# owned/supplied, NOT identified with (1/2)L1 (010 fence).
check("sanity", 2 + 2 == 4 and F(4, 2) != 1,
      "concatenated L1=4, no CF=(1/2)L1 identification")

# ---------------------------------------------------------------------------
# 4. Minimax fixture, TV transfer, tangent-ray shadow
# ---------------------------------------------------------------------------

# 112/143 (010/020 Thm 4; owned DecoderMinimax.legacy_same_fixture)
lo, hi = F(112), F(143)
mid, radius = (lo + hi) / 2, (hi - lo) / 2
check("witness", mid == F(255, 2) and radius == F(31, 2),
      "112/143 midpoint 255/2 radius 31/2")
for k in range(-8, 9):
    g = mid + F(k, 2)
    worst = max(abs(lo - g), abs(hi - g))
    check("finite-exhaustive", worst >= radius,
          "off-midpoint decoder no better")
    check("finite-exhaustive", (worst == radius) == (k == 0),
          "midpoint unique minimizer on grid")
check("witness", max(abs(F(112) - 112), abs(F(112) - 112)) == 0,
      "separating record radius 0")

# TV transfer (020 Thm 6 finite shadow; Lean tv_transfer):
# |sum (p-q)L| <= (1/2) sum|p-q| for 0<=L<=1, distributions p,q.
def compositions(total, parts):
    if parts == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, parts - 1):
                yield (first,) + rest

dists = [[F(t, 4) for t in comp] for comp in compositions(4, 4)]
for p in dists:
    for q in dists:
        tv = sum(abs(p[i] - q[i]) for i in range(4)) / 2
        for L in product([ZERO, F(1, 2), ONE], repeat=4):
            lhs = abs(sum((p[i] - q[i]) * L[i] for i in range(4)))
            check("finite-exhaustive", lhs <= tv, "TV transfer grid")
# mutation: L=2 breaks the bound (unit-interval premise load-bearing)
p, q = [ONE, ZERO], [ZERO, ONE]
check("witness",
      abs((p[0] - q[0]) * 2 + (p[1] - q[1]) * 0)
      > sum(abs(p[i] - q[i]) for i in range(2)) / 2,
      "L=2 violates TV transfer (positive detection)")

# tangent-ray shadow (040 Prop 4 illustration, NOT cone identity):
# p0 = iso v=1/2 in L, direction to PR: R(p0 + t*(pPR-p0)) = t/2
# for t in [0,1] rational grid (v = 1/2 + t/2, R=[2v-1]+/4 = t/4...
# check exact: R = (2(1/2+t/2)-1)/4 = t/4; d = 2t... verify by LP)
for t in [ZERO, F(1, 4), F(1, 2), F(3, 4), ONE]:
    v = F(1, 2) + t / 2
    vars_, ctxs, e_v = iso_table(v)
    res, d_ms, r_unif = defect(f"ray-{t}", vars_, ctxs, e_v)
    check("finite-exhaustive", r_unif == t / 4 and d_ms == 2 * t,
          f"short-ray t={t}: R=t/4, d=2t exact on grid")

total = sum(counts.values())
print(f"controls_lp_bell: {total} checks "
      f"(finite-exhaustive {counts['finite-exhaustive']}, "
      f"witness {counts['witness']}, sanity {counts['sanity']}) PASS")
print(f"random LP statuses: {statuses}")
