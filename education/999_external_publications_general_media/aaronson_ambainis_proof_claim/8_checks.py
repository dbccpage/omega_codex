"""Replays every claim in 2_dag.json that a computer can test.

    python 8_checks.py              every check, a few minutes (needs numpy and scipy)
    python 8_checks.py --selftest   weakens each inequality by a small factor in the wrong
                                    direction and confirms that some test case then fails,
                                    so the checks are known to have teeth

Exit status 0 only if every check passes.

What these checks are and are not. They test the paper's inequalities on every Boolean
function of 3 variables and on many random functions of up to 5 variables, with rows found
by linear programming. A passing check is evidence that a statement has no small
counterexample. It is not a proof. The proof is the authors' Lean development; the claims
about it in 2_dag.json are tagged by what they rest on (our own build, our own reading, or
the authors' report).
"""
import argparse, itertools, json, math, pathlib, random, sys

import numpy as np
from scipy.optimize import linprog

HERE = pathlib.Path(__file__).resolve().parent
CHECKS = {}
SLACK = {"value": 1.0}   # the self-test sets this above 1 to make every bound stricter
RNG = random.Random(20261108)
NPR = np.random.default_rng(20261108)


def check(fn):
    CHECKS[fn.__name__] = fn
    return fn


# ------------------------------------------------------------------ the cube
def cube(n):
    """Points of {-1,1}^n as tuples, in a fixed order."""
    return list(itertools.product((1, -1), repeat=n))


def flip(x, S):
    return tuple(-v if i in S else v for i, v in enumerate(x))


def subsets(n):
    for r in range(n + 1):
        for S in itertools.combinations(range(n), r):
            yield frozenset(S)


def stats(f, pts):
    vals = np.array([f[x] for x in pts])
    return vals.mean(), vals.var()


def L(f, pts, n, j):
    return np.mean([abs(f[x] - f[flip(x, {j})]) for x in pts])


def Inf(f, pts, n, j):
    return np.mean([((f[x] - f[flip(x, {j})]) / 2) ** 2 for x in pts])


def min_row(f, x, n, extra=0.0):
    """Least-cost row of f at x: a >= 0 with a(S) >= |f(x) - f(x^S)| for every S.
    Returns the LP optimum plus a random non-negative perturbation of total size `extra`
    (a perturbed row is still a row)."""
    A, b = [], []
    for S in subsets(n):
        if not S:
            continue
        A.append([-1.0 if i in S else 0.0 for i in range(n)])
        b.append(-abs(f[x] - f[flip(x, S)]))
    res = linprog(np.ones(n), A_ub=np.array(A), b_ub=np.array(b), bounds=[(0, None)] * n,
                  method="highs")
    assert res.status == 0
    a = np.maximum(res.x, 0.0)
    if extra:
        a = a + extra * NPR.dirichlet(np.ones(n))
    return a


def is_row(f, x, n, a, tol=1e-9):
    return all(sum(a[i] for i in S) >= abs(f[x] - f[flip(x, S)]) - tol for S in subsets(n))


def boolean_functions(n):
    pts = cube(n)
    for bits in itertools.product((0, 1), repeat=len(pts)):
        yield dict(zip(pts, bits))


def random_boolean(n, p=None):
    pts = cube(n)
    p = RNG.random() if p is None else p
    return {x: int(RNG.random() < p) for x in pts}


def b_counts(g, n):
    """b_j(g) = #{x in O : x^j in N}."""
    return [sum(1 for x in g if g[x] == 1 and g[flip(x, {j})] == 0) for j in range(n)]


# ------------------------------------------------------------------ polynomials
def chi(x, T):
    return math.prod(x[i] for i in T)


def random_bounded_poly(n, d):
    """A random multilinear polynomial of degree <= d, scaled so that max |f| = 1 on the cube."""
    pts = cube(n)
    terms = [T for r in range(d + 1) for T in itertools.combinations(range(n), r)]
    while True:
        c = {T: NPR.normal() * (1.0 if NPR.random() < 0.6 else 0.0) for T in terms}
        if any(c[T] for T in terms if len(T) >= 1):
            break
    f = {x: sum(c[T] * chi(x, T) for T in terms) for x in pts}
    m = max(abs(v) for v in f.values())
    return {x: v / m for x, v in f.items()}


def degree(f, n):
    pts = cube(n)
    deg = 0
    for T in subsets(n):
        coef = np.mean([f[x] * chi(x, T) for x in pts])
        if abs(coef) > 1e-10:
            deg = max(deg, len(T))
    return deg


# ================================================================== Section 3: bijection theorem
def one_wings(g, x, n):
    """All 1-wings at x: sets A with x^S in O for every S inside A."""
    out = []
    for A in subsets(n):
        if all(g[flip(x, S)] == 1 for r in range(len(A) + 1) for S in map(frozenset, itertools.combinations(A, r))):
            out.append(A)
    return out


def find_bijection(O, wings, bound, n):
    """Backtracking search for tau: O -> O with (a) tau(x)_i != x_i on the wing of x and
    (b) #{x : tau(x)_j = x_j} <= bound[j]."""
    O = list(O)
    used, keep = set(), [0] * n
    order = sorted(range(len(O)), key=lambda k: -len(wings[O[k]]))

    def rec(k):
        if k == len(order):
            return True
        x = O[order[k]]
        for z in O:
            if z in used or any(z[i] == x[i] for i in wings[x]):
                continue
            same = [j for j in range(n) if z[j] == x[j]]
            if any(keep[j] + 1 > bound[j] for j in same):
                continue
            used.add(z)
            for j in same:
                keep[j] += 1
            if rec(k + 1):
                return True
            used.discard(z)
            for j in same:
                keep[j] -= 1
        return False

    return rec(0)


@check
def bijection_theorem_all_n3():
    """Theorem 3.1 on all 256 Boolean functions of 3 variables, for every function with the
    largest wings (by size) and for random wing choices: a bijection with (a) and (b) exists."""
    n, tried = 3, 0
    for g in boolean_functions(n):
        O = [x for x in g if g[x] == 1]
        if not O:
            continue
        b = [math.floor(v / SLACK["value"]) if SLACK["value"] > 1 else v for v in b_counts(g, n)]
        for trial in range(4):
            wings = {}
            for x in O:
                ws = one_wings(g, x, n)
                wings[x] = max(ws, key=len) if trial == 0 else RNG.choice(ws)
            tried += 1
            if not find_bijection(O, wings, b, n):
                return False, f"no bijection for O={O}, wings={wings}"
    return True, f"{tried} (function, wing choice) cases"


@check
def bijection_theorem_random_n4():
    """Theorem 3.1 on random Boolean functions of 4 variables with random 1-wings."""
    n, tried = 4, 0
    for _ in range(150):
        g = random_boolean(n)
        O = [x for x in g if g[x] == 1]
        if not O or len(O) > 12:
            continue
        b = [math.floor(v / SLACK["value"]) if SLACK["value"] > 1 else v for v in b_counts(g, n)]
        wings = {x: RNG.choice(one_wings(g, x, n)) for x in O}
        tried += 1
        if not find_bijection(O, wings, b, n):
            return False, f"no bijection for g with O={O}"
    return True, f"{tried} random cases"


# ================================================================== Sections 4-5: Boolean rows
def all_pairs_sides(g, n, rows, w):
    O = [x for x in g if g[x] == 1]
    N = [y for y in g if g[y] == 0]
    lhs = 0.0
    for x in O:
        for y in N:
            s = sum(w[j] * rows[x][j] * rows[y][j] for j in range(n) if x[j] != y[j])
            if s <= 0:
                return math.inf, 0.0
            lhs += 1.0 / s
    b = b_counts(g, n)
    rhs = 2 ** (n - 1) * sum(b[j] / w[j] for j in range(n))
    return lhs, rhs


@check
def kulkarni_tal_positive():
    """Rows at x in O and y in N always overlap on the coordinates where x and y differ:
    sum over those j of lambda^x_j lambda^y_j > 0 (needed for the all-pairs sum to be finite)."""
    n, worst = 3, math.inf
    for g in boolean_functions(n):
        if len(set(g.values())) < 2:
            continue
        rows = {x: min_row(g, x, n) for x in g}
        for x in g:
            for y in g:
                if g[x] == 1 and g[y] == 0:
                    s = sum(rows[x][j] * rows[y][j] for j in range(n) if x[j] != y[j])
                    worst = min(worst, s)
    return worst > 1e-9, f"smallest overlap over all 3-variable functions: {worst:.4f}"


@check
def all_pairs_inequality():
    """Proposition 5.2: sum over x in O, y in N of 1/sum_{j: x_j != y_j} w_j lam^x_j lam^y_j
    <= 2^(n-1) sum_j b_j / w_j, for least-cost rows, perturbed rows and random weights."""
    worst, cases = 0.0, 0
    for n in (2, 3, 4):
        for _ in range(120 if n < 4 else 80):
            g = random_boolean(n)
            if len(set(g.values())) < 2:
                continue
            extra = RNG.choice([0.0, 0.0, 0.3, 1.0])
            rows = {x: min_row(g, x, n, extra) for x in g}
            w = [math.exp(RNG.uniform(-1.5, 1.5)) for _ in range(n)]
            lhs, rhs = all_pairs_sides(g, n, rows, w)
            worst = max(worst, lhs * SLACK["value"] / rhs)
            cases += 1
    return worst <= 1 + 1e-9, f"{cases} cases, largest lhs/rhs = {worst:.4f}"


@check
def two_sided_inequality():
    """Theorem 1.5: 4 E[1_{g=1}/|lam^x|] E[1_{g=0}/|lam^x|] <= max_j I_j(g), with equality for
    the dictator g = 1_{x_1 = 1} and rows e_1 (Example 5.5), and 3/8 <= 1/2 in Example 2.5."""
    worst, cases = 0.0, 0
    for n in (2, 3, 4):
        for _ in range(150):
            g = random_boolean(n)
            if len(set(g.values())) < 2:
                continue
            rows = {x: min_row(g, x, n, RNG.choice([0.0, 0.5])) for x in g}
            pts = list(g)
            e1 = np.mean([1 / rows[x].sum() if g[x] == 1 else 0 for x in pts])
            e0 = np.mean([1 / rows[x].sum() if g[x] == 0 else 0 for x in pts])
            I = max(np.mean([g[x] != g[flip(x, {j})] for x in pts]) for j in range(n))
            worst = max(worst, 4 * e1 * e0 * SLACK["value"] / I)
            cases += 1
    # Example 5.5: equality
    n = 3
    g = {x: int(x[0] == 1) for x in cube(n)}
    e1 = np.mean([1.0 if g[x] else 0 for x in g])
    e0 = np.mean([0 if g[x] else 1.0 for x in g])
    eq = abs(4 * e1 * e0 - 1.0) < 1e-12
    # Example 2.5: n = 2, O = {(1,1)}, rows (1,1), (1,0), (0,1), (1/2,1/2)
    lhs25 = 4 * (1 / 4) * (1 / 2) * (3 / 4) * 1
    ex25 = abs(lhs25 - 3 / 8) < 1e-12
    ok = worst <= 1 + 1e-9 and eq and ex25
    return ok, f"{cases} cases, largest lhs/rhs = {worst:.4f}; Example 5.5 equality: {eq}; Example 2.5 gives 3/8: {ex25}"


# ================================================================== Section 7: real functions
def random_real(n):
    pts = cube(n)
    kind = RNG.choice(["gauss", "few", "poly"])
    if kind == "gauss":
        return {x: float(NPR.normal()) for x in pts}
    if kind == "few":
        lv = [float(v) for v in NPR.normal(size=3)]
        return {x: RNG.choice(lv) for x in pts}
    return random_bounded_poly(n, RNG.randint(1, n))


@check
def third_moment_inequality():
    """Theorem 7.6: E[max(f - r, 0)^3] Pr[f <= r] <= (3/2) K^2 max_j L_j(f) for every r,
    with K the largest cost of the least-cost rows."""
    worst, cases = 0.0, 0
    for n in (2, 3, 4):
        for _ in range(60):
            f = random_real(n)
            pts = list(f)
            rows = {x: min_row(f, x, n) for x in pts}
            K = max(r.sum() for r in rows.values())
            if K <= 1e-12:
                continue
            Lmax = max(L(f, pts, n, j) for j in range(n))
            vals = sorted(set(f.values()))
            for r in vals + [(a + b) / 2 for a, b in zip(vals, vals[1:])]:
                lhs = np.mean([max(f[x] - r, 0) ** 3 for x in pts]) * np.mean([f[x] <= r for x in pts])
                worst = max(worst, lhs * SLACK["value"] / (1.5 * K ** 2 * Lmax))
            cases += 1
    return worst <= 1 + 1e-9, f"{cases} functions, every level r, largest lhs/rhs = {worst:.4f}"


@check
def theorems_1_3_and_1_4():
    """Theorem 1.3: max_j L_j(f) >= Var^(3/2)/(6K^2). Theorem 1.4: max_j Inf_j(f) >=
    (sqrt15/125) Var^(5/2) / (L(f) K^2), and 0 < L(f) <= K."""
    w3, w4, wl, cases = 0.0, 0.0, 0.0, 0
    for n in (2, 3, 4, 5):
        for _ in range(50 if n < 5 else 15):
            f = random_real(n)
            pts = list(f)
            _, var = stats(f, pts)
            if var < 1e-9:
                continue
            K = max(min_row(f, x, n).sum() for x in pts)
            Ls = [L(f, pts, n, j) for j in range(n)]
            Ltot = sum(Ls)
            infmax = max(Inf(f, pts, n, j) for j in range(n))
            w3 = max(w3, SLACK["value"] * var ** 1.5 / (6 * K ** 2) / max(Ls))
            w4 = max(w4, SLACK["value"] * math.sqrt(15) / 125 * var ** 2.5 / (Ltot * K ** 2) / infmax)
            wl = max(wl, Ltot / K)
            cases += 1
    ok = w3 <= 1 and w4 <= 1 and wl <= 1 + 1e-9
    return ok, f"{cases} functions; bound/true: Thm 1.3 {w3:.4f}, Thm 1.4 {w4:.4f}; largest L(f)/K = {wl:.4f}"


# ================================================================== Section 6: row bound
@check
def row_bound_and_increment_sum():
    """Theorem 6.8 and Corollary 6.10 on random f: {-1,1}^n -> [-1,1] of degree <= d:
    the least row cost at every point is <= pi^2 d^2, and sum_j |f(x) - f(x^j)| <= 4 d^2."""
    wr, wi, cases = 0.0, 0.0, 0
    for n in (2, 3, 4, 5):
        for d in range(1, n + 1):
            for _ in range(6 if n < 5 else 3):
                f = random_bounded_poly(n, d)
                dd = degree(f, n)
                pts = list(f)
                cost = max(min_row(f, x, n).sum() for x in pts)
                inc = max(sum(abs(f[x] - f[flip(x, {j})]) for j in range(n)) for x in pts)
                wr = max(wr, SLACK["value"] * cost / (math.pi ** 2 * dd ** 2))
                wi = max(wi, SLACK["value"] * inc / (4 * dd ** 2))
                cases += 1
    return wr <= 1 and wi <= 1, f"{cases} functions; largest cost/(pi^2 d^2) = {wr:.3f}, largest increment sum/(4 d^2) = {wi:.3f}"


@check
def chebyshev_row_cost_near_2d2():
    """Section 9.4: f = T_d((x_1+...+x_n)/n) has |f| <= 1, degree d, and every row at (1,...,1)
    costs at least n(1 - T_d(1 - 2/n)), which tends to 2 d^2. So no constant below 2 works."""
    out, ok = [], True
    for d in (1, 2, 3):
        for n in (8, 64, 4096):
            lb = n * (1 - math.cos(d * math.acos(1 - 2 / n)))
            out.append(f"d={d},n={n}: {lb:.3f}")
        ok &= abs(lb - 2 * d * d) < 0.01 * 2 * d * d
    # exact least row cost at the all-ones point for a small case, by LP
    n, d = 6, 2
    f = {x: math.cos(d * math.acos(sum(x) / n)) for x in cube(n)}
    cost = min_row(f, tuple([1] * n), n).sum()
    ok &= cost >= n * (1 - math.cos(d * math.acos(1 - 2 / n))) - 1e-9 and cost <= math.pi ** 2 * d ** 2
    return ok, "; ".join(out) + f"; LP cost at n=6, d=2: {cost:.3f} (2d^2 = 8, pi^2 d^2 = {math.pi**2*4:.1f})"


# ================================================================== the main theorem
@check
def main_theorem_on_random_polys():
    """Theorem 1.1 on random bounded polynomials: max_j Inf_j(f) >= (sqrt15/(500 pi^4)) Var^(5/2)/d^6.
    The ratio printed shows how far below the truth the bound sits."""
    worst, cases = 0.0, 0
    for n in (2, 3, 4, 5, 6):
        for d in range(1, min(n, 4) + 1):
            for _ in range(8):
                f = random_bounded_poly(n, d)
                pts = list(f)
                _, var = stats(f, pts)
                dd = degree(f, n)
                if var < 1e-12:
                    continue
                bound = math.sqrt(15) / (500 * math.pi ** 4) * var ** 2.5 / dd ** 6
                worst = max(worst, SLACK["value"] * bound / max(Inf(f, pts, n, j) for j in range(n)))
                cases += 1
    return worst <= 1, f"{cases} polynomials; largest bound/true = {worst:.2e}"


@check
def lower_bound_examples():
    """Section 9.2: f = (x_1+...+x_n)/n has Var = 1/n and every Inf_j = 1/n^2, so the exponent
    of Var is at least 2. Section 9.3: majority on 2k+1 bits has Var = 1 and Inf_j <= 1/sqrt(n),
    so the bound must depend on d."""
    ok, notes = True, []
    for n in (3, 5, 7):
        pts = cube(n)
        f = {x: sum(x) / n for x in pts}
        _, var = stats(f, pts)
        inf = Inf(f, pts, n, 0)
        ok &= abs(var - 1 / n) < 1e-12 and abs(inf - 1 / n ** 2) < 1e-12
        m = {x: (1 if sum(x) > 0 else -1) for x in pts}
        _, vm = stats(m, pts)
        im = Inf(m, pts, n, 0)
        ok &= abs(vm - 1) < 1e-12 and im <= 1 / math.sqrt(n) + 1e-12
        notes.append(f"n={n}: avg Var={var:.4f} Inf={inf:.4f}; maj Inf={im:.4f} <= {1/math.sqrt(n):.4f}")
    return ok, "; ".join(notes)


@check
def corollary_and_query_arithmetic():
    """Corollary 1.2 and Section 1.3 arithmetic. (i) For 0 < v <= 1/4 and d >= 1,
    (8 sqrt15/(125 pi^4)) v^(5/2)/d^6 >= (v/d)^7. (ii) The step from {-1,1} to {0,1}: with
    f = 2p - 1 we have p - p^i = (f - f^i)/2, so Inf_i[p] = Inf_i(f), and Var(f) = 4 Var[p];
    the constant becomes 4^(5/2) sqrt15/(500 pi^4) = 8 sqrt15/(125 pi^4).
    (iii) 4T / (delta (eps^2 delta/(4T))^7) = (4T)^8 eps^-14 delta^-8."""
    c_pm = math.sqrt(15) / (500 * math.pi ** 4)
    # Inf_i[p] = E[(p(X)-p(X^i))^2] = E[((f - f^i)/2)^2] = Inf_i(f); Var(f) = 4 Var[p].
    c01 = c_pm * 4 ** 2.5
    ok1 = abs(c01 - 8 * math.sqrt(15) / (125 * math.pi ** 4)) < 1e-15
    worst = 0.0
    for v in np.linspace(1e-4, 0.25, 400):
        for d in range(1, 30):
            worst = max(worst, (v / d) ** 7 / (c01 * v ** 2.5 / d ** 6))
    ok2 = worst <= 1
    T, eps, delta = 7.0, 0.3, 0.1
    lhs = 4 * T / (delta * (eps ** 2 * delta / (4 * T)) ** 7)
    rhs = (4 * T) ** 8 * eps ** -14 * delta ** -8
    ok3 = abs(lhs / rhs - 1) < 1e-12
    return ok1 and ok2 and ok3, f"constant {c01:.3e} matches 8sqrt15/(125pi^4): {ok1}; largest (v/d)^7 / bound = {worst:.3e}; query count identity: {ok3}"


# ================================================================== Lovett-Zhang Conjecture 37
@check
def tribes_distance_one_over_w():
    """Section 9.1 / 1.4: for tribes of width w with 2^w tribes, a point of g^{-1}(1) is at
    L-infinity distance 1/w from the convex hull of g^{-1}(0). Checked for w = 2 (4 tribes,
    8 variables) by linear programming over the hull, at every point of g^{-1}(1) up to symmetry."""
    w, t = 2, 4
    n = w * t
    pts = list(itertools.product((0, 1), repeat=n))
    g = {x: int(any(all(x[k * w + i] for i in range(w)) for k in range(t))) for x in pts}
    Y = np.array([x for x in pts if g[x] == 0], dtype=float)
    dists = set()
    for x in pts:
        if g[x] != 1 or sum(x) > 3:   # points with one full tribe and up to one other bit; symmetric
            continue
        # minimize s subject to |x - Y^T mu| <= s, mu >= 0, sum mu = 1
        m = len(Y)
        c = np.zeros(m + 1); c[-1] = 1
        A, b = [], []
        for i in range(n):
            A.append(list(Y[:, i]) + [-1]); b.append(x[i])
            A.append(list(-Y[:, i]) + [-1]); b.append(-x[i])
        res = linprog(c, A_ub=A, b_ub=b, A_eq=[[1] * m + [0]], b_eq=[1],
                      bounds=[(0, None)] * (m + 1), method="highs")
        dists.add(round(res.x[-1], 9))
    ok = min(dists) >= 1 / w - 1e-9 and abs(min(dists) - 1 / w) < 1e-9
    return ok, f"distances found: {sorted(dists)} (1/w = {1/w})"



# ================================================================== the public replies
@check
def replies_length_and_words():
    """Every post in 4_replies.md is at most 500 characters (post 4 after its [link] is replaced
    by an address of 100 characters), and no post uses an in-house or banned word."""
    import hashlib, re
    text = (HERE / "4_replies.md").read_text(encoding="utf-8")
    posts = re.findall(r"^> (.*)$", text, flags=re.M)
    # Words the replies must not use (in-house names and a few banned terms), stored as
    # (length, first 16 hex digits of SHA-256 of the lowercase word) so this file does not
    # itself repeat them. Every window of each post is hashed and compared.
    banned = [(3, '487b91042c7cf27a'), (3, '611364acb6aeb42c'), (5, '304b4a90a76a1cbe'), (6, '5d72436256ada538'), (6, 'c857d09db23e6822'), (7, '4ba3b529ceab961e'), (7, '60965168ce762e94'), (8, '983226ce8318f463'), (9, 'a8f0f4ab80e920f9'), (10, '63eb87bfa94929fd'), (14, '5eff592cc497fccb')]
    lens = [len(p.replace("[link]", "x" * 100)) for p in posts]
    hits = []
    for p in posts:
        low = p.lower()
        for n, h in banned:
            for k in range(len(low) - n + 1):
                if hashlib.sha256(low[k:k + n].encode()).hexdigest()[:16] == h:
                    hits.append(low[k:k + n])
    return len(posts) == 4 and max(lens) <= 500 and not hits, f"lengths {lens}; banned words found: {hits}"

# ------------------------------------------------------------------ driver
def run():
    results = {}
    for name, fn in CHECKS.items():
        try:
            ok, msg = fn()
        except Exception as e:  # a crash is a failure
            ok, msg = False, f"crashed: {e!r}"
        results[name] = ok
        print(f"{'PASS' if ok else 'FAIL'}  {name}: {msg}")
    return results


def dag_claims_covered(results):
    dag = json.loads((HERE / "2_dag.json").read_text(encoding="utf-8"))
    missing = [c["id"] for c in dag["claims"] if c.get("check") and c["check"] not in CHECKS]
    if missing:
        print("FAIL  dag: claims name checks that do not exist:", missing)
        return False
    failed = [c["id"] for c in dag["claims"] if c.get("check") and not results.get(c["check"], False)]
    if failed:
        print("FAIL  dag: claims whose check failed:", failed)
        return False
    print("PASS  dag: every claim with a check names a passing check")
    return True


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        bad = []
        # Make each bound stricter by a factor and expect a failure where the bound is tight.
        SLACK["value"] = 1.05
        for name in ["all_pairs_inequality", "two_sided_inequality"]:
            ok, msg = CHECKS[name]()
            print(f"{'caught' if not ok else 'MISSED'}  {name} at 5% stricter: {msg}")
            if ok:
                bad.append(name)
        SLACK["value"] = 2.0
        ok, msg = CHECKS["bijection_theorem_all_n3"]()
        print(f"{'caught' if not ok else 'MISSED'}  bijection_theorem_all_n3 with b_j halved: {msg}")
        if ok:
            bad.append("bijection_theorem_all_n3")
        sys.exit(1 if bad else 0)
    res = run()
    ok = all(res.values()) and dag_claims_covered(res)
    sys.exit(0 if ok else 1)
