"""Exact finite mechanisms for GR 090 integration (PO-035 fences applied).

Scope: finite, exact-rational (`Fraction`) checks only.  This module does
NOT derive general relativity, Lorentz invariance, or a continuum limit.
It separates three things the 090 claim ledger (R03) flags as conflated:

  1. additive cochain curvature  d1(delta)  on a finite oriented complex,
  2. witness holonomy around a cycle (abelian sum / nonabelian product),
     and its gauge behaviour,
  3. metric Regge deficit  2*pi - sum(theta)  (here: exact coefficient
     of pi), which needs declared angles and is NOT identical to (1).

Plus: exact L1-repair dual witnesses (R04, replacing float LP certificates
with checkable rational certificates), L1 causal-lattice counting/scaling
(scaling_limits_on_l1_causal_lattice retained finite results), finite
constraint-algebra closure (constraint-closure salvage, Class A only), and
the graded-vs-unsigned tensor differential sign check.

AuthorityEffect: None.  No floats anywhere in checks.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product

F = Fraction


# ---------------------------------------------------------------- cochains
# Oriented graph: edges are (tail, head).  A 0-cochain alpha assigns a
# Fraction to each vertex; a 1-cochain delta assigns one to each edge.
# d0(alpha)[tail->head] = alpha[head] - alpha[tail].

def d0(edges, alpha):
    return tuple(alpha[h] - alpha[t] for (t, h) in edges)


def d1_triangle(edges, delta, tri):
    """Curvature on oriented triangle (a,b,c): sum over boundary cycle.

    Requires edges (a,b), (b,c), (c,a) present in that orientation.
    """
    a, b, c = tri
    idx = {e: i for i, e in enumerate(edges)}
    return delta[idx[(a, b)]] + delta[idx[(b, c)]] + delta[idx[(c, a)]]


def cycle_holonomy(edges, delta, cycle):
    """Abelian (additive) holonomy: signed sum of delta around a vertex cycle."""
    idx = {e: i for i, e in enumerate(edges)}
    total = F(0)
    n = len(cycle)
    for i in range(n):
        u, v = cycle[i], cycle[(i + 1) % n]
        if (u, v) in idx:
            total += delta[idx[(u, v)]]
        elif (v, u) in idx:
            total -= delta[idx[(v, u)]]
        else:
            raise KeyError(f"no edge {u}-{v}")
    return total


def gauge_transform(edges, delta, alpha):
    """delta -> delta + d0(alpha).  Cycle holonomy must be unchanged."""
    g = d0(edges, alpha)
    return tuple(d + x for d, x in zip(delta, g))


def spanning_tree_potentials(vertices, edges, delta, root):
    """Potentials alpha with alpha[root]=0 matching delta on a spanning tree.

    Returns (alpha, residuals) where residuals[e] = delta[e] - d0(alpha)[e];
    residuals vanish on tree edges and are exactly the cycle obstructions
    on the remaining edges.  delta is exact (a coboundary) iff all zero.
    """
    adj = {v: [] for v in vertices}
    for i, (t, h) in enumerate(edges):
        adj[t].append((h, i, +1))
        adj[h].append((t, i, -1))
    alpha = {root: F(0)}
    stack = [root]
    while stack:
        u = stack.pop()
        for (v, i, s) in adj[u]:
            if v not in alpha:
                # delta[tail->head] should equal alpha[head]-alpha[tail]
                alpha[v] = alpha[u] + s * delta[i]
                stack.append(v)
    if len(alpha) != len(vertices):
        raise ValueError("graph not connected")
    g = d0(edges, alpha)
    residuals = tuple(d - x for d, x in zip(delta, g))
    return alpha, residuals


# ------------------------------------------------------- L1 dual witness
def check_dual_witness(edges, delta, y):
    """Exact R04 certificate check.

    If y is in ker((d0)^T) (i.e. for every vertex, signed sum of y over
    incident edges is 0) and ||y||_inf <= 1, then for every alpha,
        y . delta = y . (delta - d0 alpha) <= ||delta - d0 alpha||_1,
    so y.delta is a certified lower bound on the L1 repair cost.
    Returns the certified bound (Fraction).  Raises ValueError if the
    certificate is invalid.  This checks a certificate; it does not
    solve an LP and does not claim the bound is attained.
    """
    if len(y) != len(edges):
        raise ValueError("dimension mismatch")
    balance = {}
    for (t, h), yi in zip(edges, y):
        if abs(yi) > 1:
            raise ValueError("||y||_inf > 1")
        balance[h] = balance.get(h, F(0)) + yi
        balance[t] = balance.get(t, F(0)) - yi
    if any(v != 0 for v in balance.values()):
        raise ValueError("y not in ker((d0)^T)")
    return sum((yi * di for yi, di in zip(y, delta)), F(0))


def l1_repair_cost_bruteforce(edges, vertices, delta, bound):
    """Min ||delta - d0 alpha||_1 over integer alpha in [-bound, bound]^V.

    Finite sanity oracle for small examples only.
    """
    best = None
    for vals in product(range(-bound, bound + 1), repeat=len(vertices)):
        alpha = dict(zip(vertices, (F(v) for v in vals)))
        g = d0(edges, alpha)
        cost = sum((abs(d - x) for d, x in zip(delta, g)), F(0))
        if best is None or cost < best:
            best = cost
    return best


# --------------------------------------------------- nonabelian holonomy
# Transports are permutations of range(n), stored as tuples p with p[i]
# the image of i.  Composition: apply first, then second.

def perm_compose(second, first):
    return tuple(second[first[i]] for i in range(len(first)))


def perm_inverse(p):
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def perm_identity(n):
    return tuple(range(n))


def loop_holonomy(transports):
    """Ordered product around a loop based at the start vertex."""
    n = len(transports[0])
    acc = perm_identity(n)
    for t in transports:
        acc = perm_compose(t, acc)
    return acc


def gauge_transform_loop(transports, gauges):
    """Gauge at vertices v0..vk=v0: edge i (v_i -> v_{i+1}) becomes
    g_{i+1} . t_i . g_i^{-1}.  Loop holonomy conjugates by g_0."""
    out = []
    k = len(transports)
    for i in range(k):
        out.append(perm_compose(gauges[i + 1],
                                perm_compose(transports[i],
                                             perm_inverse(gauges[i]))))
    return out


# ------------------------------------------------------------------ Regge
# Deficits are exact coefficients of pi: deficit_coeff = 2 - sum(theta/pi).
# Declared angles only; no geometric realizability is asserted.

def deficit_coeff(angle_coeffs):
    return F(2) - sum(angle_coeffs, F(0))


def regular_triangulation_deficit_total(n_vertices, triangles_per_vertex):
    """Equilateral surface triangulation: each face angle is pi/3."""
    per_vertex = deficit_coeff([F(1, 3)] * triangles_per_vertex)
    return n_vertices * per_vertex


def gauss_bonnet_coeff(v, e, f):
    """2*chi in pi-coefficient units, chi = V - E + F."""
    return 2 * (v - e + f)


# --------------------------------------------------------- L1 causal lattice
# Points (t, x) in Z^2; p <= q iff |x_q - x_p| <= t_q - t_p (future cone).

def causal_leq(p, q):
    return abs(q[1] - p[1]) <= q[0] - p[0]


def dilate(p, k):
    return (k * p[0], k * p[1])


def diamond_count_bruteforce(n):
    """#{(t,x): |t| + |x| <= n} by enumeration."""
    return sum(1 for t in range(-n, n + 1) for x in range(-n, n + 1)
               if abs(t) + abs(x) <= n)


def diamond_count_formula(n):
    return 2 * n * n + 2 * n + 1


def diamond_ratio_bounds(n):
    """Exact bounds: 2 < count/n^2 <= 2 + 3/n for n >= 1 (scaling fence:
    a counting ratio, not a continuum-limit or Lorentz claim)."""
    ratio = F(diamond_count_formula(n), n * n)
    return ratio, (F(2) < ratio <= 2 + F(3, n))


def propagate_support(support, steps):
    """Local update on Z: support expands by at most 1 per step.
    Returns the exact reachable set after `steps` steps (graph distance)."""
    cur = set(support)
    for _ in range(steps):
        cur = cur | {x - 1 for x in cur} | {x + 1 for x in cur}
    return cur


# -------------------------------------------------------- constraint closure
# Finite constraint algebra: bracket [e_i, e_j] = sum_k f[i][j][k] e_k,
# f a Fraction tensor.  First-class closure = brackets stay in the span
# (automatic from the tensor form); the content is antisymmetry + Jacobi.
# A Dirac matrix D_ij = {C_i, C_j} antisymmetric of odd size is singular;
# even-size second-class pairs can be invertible.  Exact determinant.

def bracket(f, x, y):
    n = len(x)
    return tuple(sum((f[i][j][k] * x[i] * y[j]
                      for i in range(n) for j in range(n)), F(0))
                 for k in range(n))


def is_antisymmetric(f):
    n = len(f)
    return all(f[i][j][k] == -f[j][i][k]
               for i in range(n) for j in range(n) for k in range(n))


def jacobi_defects(f):
    """All Jacobi defect vectors [[e_i,e_j],e_k] + cyclic, as a list."""
    n = len(f)
    e = [tuple(F(1) if a == i else F(0) for a in range(n)) for i in range(n)]
    defects = []
    for i, j, k in product(range(n), repeat=3):
        terms = [bracket(f, bracket(f, e[i], e[j]), e[k]),
                 bracket(f, bracket(f, e[j], e[k]), e[i]),
                 bracket(f, bracket(f, e[k], e[i]), e[j])]
        defects.append(tuple(sum(t[a] for t in terms) for a in range(n)))
    return defects


def satisfies_jacobi(f):
    return all(all(v == 0 for v in d) for d in jacobi_defects(f))


def su2_structure():
    """f[i][j][k] = epsilon_ijk (Levi-Civita), exact."""
    eps = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1,
           (0, 2, 1): -1, (2, 1, 0): -1, (1, 0, 2): -1}
    return [[[F(eps.get((i, j, k), 0)) for k in range(3)]
             for j in range(3)] for i in range(3)]


def heisenberg_structure():
    """[e0, e1] = e2, centre e2."""
    f = [[[F(0)] * 3 for _ in range(3)] for _ in range(3)]
    f[0][1][2] = F(1)
    f[1][0][2] = F(-1)
    return f


def exact_det(matrix):
    """Fraction Gaussian elimination determinant."""
    n = len(matrix)
    a = [list(row) for row in matrix]
    det = F(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if a[r][col] != 0), None)
        if piv is None:
            return F(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = -det
        det *= a[col][col]
        inv = F(1) / a[col][col]
        for r in range(col + 1, n):
            factor = a[r][col] * inv
            for c in range(col, n):
                a[r][c] -= factor * a[col][c]
    return det


def dirac_matrix(bracket_values):
    """D_ij = {C_i, C_j} from a callable; caller checks antisymmetry."""
    n = len(bracket_values)
    return [[bracket_values[i][j] for j in range(n)] for i in range(n)]


# ------------------------------------------------- tensor differential sign
def tensor_d_squared_entry(graded):
    """Two-step complex Z --1--> Z tensored with itself.

    D = d (x) I + s I (x) d with s = -1 graded, s = +1 unsigned.
    (D^2)(e0 (x) e0) coefficient of e1 (x) e1 is 1 + s: 0 graded, 2 unsigned.
    F2-only tests conceal this; characteristic zero does not.
    """
    s = F(-1) if graded else F(1)
    return F(1) + s
