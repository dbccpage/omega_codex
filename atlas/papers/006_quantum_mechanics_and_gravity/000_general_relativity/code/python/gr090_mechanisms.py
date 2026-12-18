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

Validation discipline (certificate soundness): every public checker
validates dimensions *before* combining sequences, so no ``zip`` can
silently truncate a mismatched edge/cochain/certificate input (all
remaining ``zip`` calls use ``strict=True`` as a second line of defence).
Duplicate oriented edges and duplicate vertices are rejected rather than
collapsed by a dict; vertex references must resolve (and bool/float/
complex/``Decimal`` labels, which alias int vertices, are refused);
a spanning-tree root must reach every vertex; permutation transports
must be genuine permutations of one common nonempty ``range(n)`` and a
loop gauge must close (``gauges[-1] == gauges[0]``); lattice radii, step
counts and other counts must be nonnegative ints (dilation/ratio
strictly positive); determinant/Dirac inputs must be square; and exact
numeric inputs must be ``int`` or ``Fraction`` -- ``float`` and ``bool``
are rejected, never coerced.  Violations raise ``InvalidExactInput``
(both a ``ValueError`` and a ``TypeError``).
"""
from __future__ import annotations

from collections.abc import Mapping
from decimal import Decimal
from fractions import Fraction
from itertools import product

F = Fraction


class InvalidExactInput(ValueError, TypeError):
    """Malformed exact input: wrong dimension/type/reference/permutation."""


# ------------------------------------------------------------- validation
def _materialize(value, name):
    """List(value), rejecting strings/mappings/scalars as sequences."""
    if isinstance(value, (str, bytes, Mapping)):
        raise InvalidExactInput(f"{name} must be a sequence, not {type(value).__name__}")
    try:
        return list(value)
    except TypeError:
        raise InvalidExactInput(f"{name} must be a sequence") from None


def _exact(value, name):
    """Fraction(value) for int/Fraction only; float/bool/other rejected."""
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise InvalidExactInput(
            f"{name} must be int or Fraction, got {type(value).__name__}: {value!r}")
    return F(value)


def _exact_seq(value, name, expected_len=None):
    items = _materialize(value, name)
    if expected_len is not None and len(items) != expected_len:
        raise InvalidExactInput(
            f"{name} dimension mismatch: got {len(items)}, expected {expected_len}")
    return tuple(_exact(v, f"{name}[{i}]") for i, v in enumerate(items))


def _int(value, name, minimum=None):
    if isinstance(value, bool) or not isinstance(value, int):
        raise InvalidExactInput(
            f"{name} must be int, got {type(value).__name__}: {value!r}")
    if minimum is not None and value < minimum:
        raise InvalidExactInput(f"{name} must be >= {minimum}, got {value}")
    return value


def _vertex(value, name):
    # bool/float/complex/Decimal labels alias int vertices (True == 1,
    # 1.0 == 1, 1+0j == 1, Decimal(1) == 1) and would silently collapse
    # into them in dicts/sets; exact labels are int/Fraction or any other
    # hashable non-numeric label (str, tuple, ...).
    if isinstance(value, (bool, float, complex, Decimal)):
        raise InvalidExactInput(f"{name} is not a valid vertex reference: {value!r}")
    try:
        hash(value)
    except TypeError:
        raise InvalidExactInput(f"{name} is not a hashable vertex: {value!r}") from None
    return value


def _vertices(vertices, name="vertices", nonempty=False):
    verts = [_vertex(v, f"{name}[{i}]")
             for i, v in enumerate(_materialize(vertices, name))]
    if nonempty and not verts:
        raise InvalidExactInput(f"{name} must be nonempty")
    if len(set(verts)) != len(verts):
        raise InvalidExactInput(f"{name} contains duplicate vertices")
    return tuple(verts)


def _edges(edges, vertices=None):
    """Validated oriented edges: each a (tail, head) pair, no duplicates.

    Duplicate oriented edges are rejected outright: an index dict built
    from them would silently collapse two cochain entries into one.
    The reverse edge (head, tail) is a distinct oriented edge.
    If ``vertices`` is given, every endpoint must reference it.
    """
    allowed = None if vertices is None else set(vertices)
    out = []
    seen = set()
    for i, edge in enumerate(_materialize(edges, "edges")):
        pair = _materialize(edge, f"edges[{i}]")
        if len(pair) != 2:
            raise InvalidExactInput(
                f"edges[{i}] must be a (tail, head) pair, got length {len(pair)}")
        tail = _vertex(pair[0], f"edges[{i}][0]")
        head = _vertex(pair[1], f"edges[{i}][1]")
        if allowed is not None and (tail not in allowed or head not in allowed):
            raise InvalidExactInput(
                f"edges[{i}]={pair!r} references a vertex outside vertices")
        if (tail, head) in seen:
            raise InvalidExactInput(f"duplicate oriented edge {(tail, head)!r}")
        seen.add((tail, head))
        out.append((tail, head))
    return tuple(out)


def _alpha(alpha, required=(), exact_keys=None):
    """Validated 0-cochain mapping vertex -> Fraction.

    ``required`` vertices must be present; if ``exact_keys`` is given the
    key set must equal it exactly (no missing, no stray references).
    """
    if not isinstance(alpha, Mapping):
        raise InvalidExactInput("alpha must be a mapping vertex -> exact value")
    out = {}
    for k, v in alpha.items():
        out[_vertex(k, "alpha key")] = _exact(v, f"alpha[{k!r}]")
    for v in required:
        if v not in out:
            raise InvalidExactInput(f"alpha has no value for vertex {v!r}")
    if exact_keys is not None and set(out) != set(exact_keys):
        raise InvalidExactInput(
            f"alpha keys {sorted(map(repr, out))} != expected "
            f"{sorted(map(repr, exact_keys))}")
    return out


def _edge_index(edges):
    # Safe only because _edges has already rejected duplicate edges.
    return {e: i for i, e in enumerate(edges)}


# ---------------------------------------------------------------- cochains
# Oriented graph: edges are (tail, head).  A 0-cochain alpha assigns a
# Fraction to each vertex; a 1-cochain delta assigns one to each edge.
# d0(alpha)[tail->head] = alpha[head] - alpha[tail].

def d0(edges, alpha):
    edges = _edges(edges)
    alpha = _alpha(alpha, required={v for e in edges for v in e})
    return tuple(alpha[h] - alpha[t] for (t, h) in edges)


def d1_triangle(edges, delta, tri):
    """Curvature on oriented triangle (a,b,c): sum over boundary cycle.

    Requires edges (a,b), (b,c), (c,a) present in that orientation, three
    distinct triangle vertices, and len(delta) == len(edges).
    """
    edges = _edges(edges)
    delta = _exact_seq(delta, "delta", len(edges))
    tri = _vertices(tri, "tri")
    if len(tri) != 3:
        raise InvalidExactInput(f"tri must have 3 distinct vertices, got {tri!r}")
    a, b, c = tri
    idx = _edge_index(edges)
    total = F(0)
    for e in ((a, b), (b, c), (c, a)):
        if e not in idx:
            raise InvalidExactInput(f"triangle boundary edge {e!r} not in edges")
        total += delta[idx[e]]
    return total


def cycle_holonomy(edges, delta, cycle):
    """Abelian (additive) holonomy: signed sum of delta around a vertex cycle."""
    edges = _edges(edges)
    delta = _exact_seq(delta, "delta", len(edges))
    cycle = tuple(_vertex(v, f"cycle[{i}]")
                  for i, v in enumerate(_materialize(cycle, "cycle")))
    if len(cycle) < 2:
        raise InvalidExactInput("cycle must contain at least 2 vertices")
    idx = _edge_index(edges)
    total = F(0)
    n = len(cycle)
    for i in range(n):
        u, v = cycle[i], cycle[(i + 1) % n]
        if (u, v) in idx:
            total += delta[idx[(u, v)]]
        elif (v, u) in idx:
            total -= delta[idx[(v, u)]]
        else:
            raise InvalidExactInput(f"cycle references missing edge {u!r}-{v!r}")
    return total


def gauge_transform(edges, delta, alpha):
    """delta -> delta + d0(alpha).  Cycle holonomy must be unchanged."""
    edges = _edges(edges)
    delta = _exact_seq(delta, "delta", len(edges))
    g = d0(edges, alpha)
    return tuple(d + x for d, x in zip(delta, g, strict=True))


def spanning_tree_potentials(vertices, edges, delta, root):
    """Potentials alpha with alpha[root]=0 matching delta on a spanning tree.

    Returns (alpha, residuals) where residuals[e] = delta[e] - d0(alpha)[e];
    residuals vanish on tree edges and are exactly the cycle obstructions
    on the remaining edges.  delta is exact (a coboundary) iff all zero.
    """
    vertices = _vertices(vertices, nonempty=True)
    edges = _edges(edges, vertices=vertices)
    delta = _exact_seq(delta, "delta", len(edges))
    root = _vertex(root, "root")
    if root not in set(vertices):
        raise InvalidExactInput(f"root {root!r} is not in vertices")
    # Safe: duplicate vertices were rejected, so no dict collapse.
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
        unreachable = [v for v in vertices if v not in alpha]
        raise InvalidExactInput(
            f"graph not connected: vertices unreachable from root "
            f"{root!r}: {unreachable!r}")
    g = d0(edges, alpha)
    residuals = tuple(d - x for d, x in zip(delta, g, strict=True))
    return alpha, residuals


# ------------------------------------------------------- L1 dual witness
def check_dual_witness(edges, delta, y):
    """Exact R04 certificate check.

    If y is in ker((d0)^T) (i.e. for every vertex, signed sum of y over
    incident edges is 0) and ||y||_inf <= 1, then for every alpha,
        y . delta = y . (delta - d0 alpha) <= ||delta - d0 alpha||_1,
    so y.delta is a certified lower bound on the L1 repair cost.
    Returns the certified bound (Fraction).  Raises InvalidExactInput if
    the certificate is invalid, dimension-mismatched, or non-exact
    (float/bool entries in delta or y are rejected, not coerced).
    This checks a certificate; it does not solve an LP and does not
    claim the bound is attained.
    """
    edges = _edges(edges)
    delta = _exact_seq(delta, "delta", len(edges))
    y = _exact_seq(y, "y", len(edges))
    balance = {}
    for (t, h), yi in zip(edges, y, strict=True):
        if abs(yi) > 1:
            raise InvalidExactInput("||y||_inf > 1")
        balance[h] = balance.get(h, F(0)) + yi
        balance[t] = balance.get(t, F(0)) - yi
    if any(v != 0 for v in balance.values()):
        raise InvalidExactInput("y not in ker((d0)^T)")
    return sum((yi * di for yi, di in zip(y, delta, strict=True)), F(0))


def check_l1_certificate(edges, delta, alpha, y):
    """Primal/dual optimality certificate for min_alpha ||delta-d0 alpha||_1.

    Validates the dual witness y (see check_dual_witness) and the primal
    potential alpha, computes the primal cost exactly, and requires
    primal cost == dual bound.  Equality certifies alpha optimal and the
    common value the exact minimum.  Returns (primal_cost, dual_bound).
    """
    edges = _edges(edges)
    delta = _exact_seq(delta, "delta", len(edges))
    bound = check_dual_witness(edges, delta, y)
    g = d0(edges, alpha)
    cost = sum((abs(d - x) for d, x in zip(delta, g, strict=True)), F(0))
    if cost != bound:
        raise InvalidExactInput(
            f"primal cost {cost} != dual bound {bound}: not an optimality certificate")
    return cost, bound


def l1_repair_cost_bruteforce(edges, vertices, delta, bound):
    """Min ||delta - d0 alpha||_1 over integer alpha in [-bound, bound]^V.

    Finite sanity oracle for small examples only.
    """
    vertices = _vertices(vertices)
    edges = _edges(edges, vertices=vertices)
    delta = _exact_seq(delta, "delta", len(edges))
    bound = _int(bound, "bound", minimum=0)
    best = None
    for vals in product(range(-bound, bound + 1), repeat=len(vertices)):
        # Safe: duplicate vertices rejected and strict zip cannot truncate.
        alpha = dict(zip(vertices, (F(v) for v in vals), strict=True))
        g = d0(edges, alpha)
        cost = sum((abs(d - x) for d, x in zip(delta, g, strict=True)), F(0))
        if best is None or cost < best:
            best = cost
    return best


# ------------------------------------------------- triangle L1 exact form
TRIANGLE_EDGES = ((0, 1), (1, 2), (2, 0))


def triangle_l1_min_cost(delta):
    """Exact min_alpha ||delta - d0 alpha||_1 on the oriented triangle.

    Equals |delta0 + delta1 + delta2|: the residuals r = delta - d0 alpha
    always sum to S = sum(delta), so ||r||_1 >= |S|; and the bound is
    attained (see triangle_l1_certificate), so it is the minimum, not
    merely a lower bound.
    """
    delta = _exact_seq(delta, "delta", 3)
    return abs(sum(delta, F(0)))


def triangle_l1_certificate(delta):
    """Constructive primal/dual certificate attaining |sum(delta)|.

    Returns (alpha, y, cost): alpha a {0,1,2} -> Fraction potential whose
    residuals are (S, 0, 0) with S = sum(delta), y = (s, s, s) with
    s = sign(S) (s = +1 if S >= 0), which lies in ker((d0)^T) with
    ||y||_inf = 1, and cost = |S|.  Primal cost equals dual bound, so
    check_triangle_l1_certificate accepts the pair.
    """
    delta = _exact_seq(delta, "delta", 3)
    s_total = sum(delta, F(0))
    alpha = {0: F(0), 1: delta[0] - s_total, 2: -delta[2]}
    sign = F(1) if s_total >= 0 else F(-1)
    y = (sign, sign, sign)
    return alpha, y, abs(s_total)


def check_triangle_l1_certificate(delta, alpha, y):
    """Check a claimed optimal primal/dual pair on the oriented triangle.

    ``alpha`` is a mapping with keys exactly {0, 1, 2} or a length-3
    sequence (alpha[i] the potential at vertex i); ``y`` a length-3 dual
    witness.  Requires primal cost == dual bound == |sum(delta)| and
    returns (primal_cost, dual_bound).  E.g. delta=(1,1,1), alpha=0,
    y=(1,1,1) certifies cost 3.
    """
    delta = _exact_seq(delta, "delta", 3)
    if isinstance(alpha, Mapping):
        alpha = _alpha(alpha, exact_keys=(0, 1, 2))
    else:
        vals = _exact_seq(alpha, "alpha", 3)
        alpha = dict(zip((0, 1, 2), vals, strict=True))
    cost, bound = check_l1_certificate(TRIANGLE_EDGES, delta, alpha, y)
    expected = abs(sum(delta, F(0)))
    if cost != expected:
        raise InvalidExactInput(
            f"triangle cost {cost} != |sum(delta)| = {expected}")
    return cost, bound


# --------------------------------------------------- nonabelian holonomy
# Transports are permutations of range(n), stored as tuples p with p[i]
# the image of i.  Composition: apply first, then second.

def _perm(p, name="permutation", expected_n=None):
    items = _materialize(p, name)
    if expected_n is not None and len(items) != expected_n:
        raise InvalidExactInput(
            f"{name} dimension mismatch: got {len(items)}, expected {expected_n}")
    if not items:
        raise InvalidExactInput(f"{name} must be a permutation of a nonempty range(n)")
    vals = tuple(_int(v, f"{name}[{i}]") for i, v in enumerate(items))
    if sorted(vals) != list(range(len(vals))):
        raise InvalidExactInput(
            f"{name} is not a permutation of range({len(vals)}): {vals!r}")
    return vals


def perm_compose(second, first):
    first = _perm(first, "first")
    second = _perm(second, "second", expected_n=len(first))
    return tuple(second[first[i]] for i in range(len(first)))


def perm_inverse(p):
    p = _perm(p)
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def perm_identity(n):
    # Same nonempty range(n) domain _perm enforces: identity(0) would
    # produce () which perm_inverse/perm_compose/loop_holonomy reject.
    n = _int(n, "n", minimum=1)
    return tuple(range(n))


def loop_holonomy(transports):
    """Ordered product around a loop based at the start vertex."""
    transports = _materialize(transports, "transports")
    if not transports:
        raise InvalidExactInput("transports must be nonempty")
    first = _perm(transports[0], "transports[0]")
    transports = [first] + [
        _perm(t, f"transports[{i}]", expected_n=len(first))
        for i, t in enumerate(transports[1:], start=1)]
    acc = perm_identity(len(first))
    for t in transports:
        acc = perm_compose(t, acc)
    return acc


def gauge_transform_loop(transports, gauges):
    """Gauge at vertices v0..vk=v0: edge i (v_i -> v_{i+1}) becomes
    g_{i+1} . t_i . g_i^{-1}.  Loop holonomy conjugates by g_0.

    Requires len(gauges) == len(transports) + 1, every transport/gauge a
    permutation of the same range(n), and the closed-loop condition
    gauges[-1] == gauges[0].
    """
    transports = _materialize(transports, "transports")
    if not transports:
        raise InvalidExactInput("transports must be nonempty")
    gauges = _materialize(gauges, "gauges")
    if len(gauges) != len(transports) + 1:
        raise InvalidExactInput(
            f"gauges dimension mismatch: got {len(gauges)}, "
            f"expected {len(transports) + 1}")
    first = _perm(transports[0], "transports[0]")
    n = len(first)
    transports = [first] + [
        _perm(t, f"transports[{i}]", expected_n=n)
        for i, t in enumerate(transports[1:], start=1)]
    gauges = [_perm(g, f"gauges[{i}]", expected_n=n)
              for i, g in enumerate(gauges)]
    if gauges[-1] != gauges[0]:
        raise InvalidExactInput("closed loop requires gauges[-1] == gauges[0]")
    out = []
    for i in range(len(transports)):
        out.append(perm_compose(gauges[i + 1],
                                perm_compose(transports[i],
                                             perm_inverse(gauges[i]))))
    return out


# ------------------------------------------------------------------ Regge
# Deficits are exact coefficients of pi: deficit_coeff = 2 - sum(theta/pi).
# Declared angles only; no geometric realizability is asserted.

def deficit_coeff(angle_coeffs):
    return F(2) - sum(_exact_seq(angle_coeffs, "angle_coeffs"), F(0))


def regular_triangulation_deficit_total(n_vertices, triangles_per_vertex):
    """Equilateral surface triangulation: each face angle is pi/3."""
    n_vertices = _int(n_vertices, "n_vertices", minimum=0)
    triangles_per_vertex = _int(
        triangles_per_vertex, "triangles_per_vertex", minimum=0)
    per_vertex = deficit_coeff([F(1, 3)] * triangles_per_vertex)
    return n_vertices * per_vertex


def gauss_bonnet_coeff(v, e, f):
    """2*chi in pi-coefficient units, chi = V - E + F."""
    v = _int(v, "v", minimum=0)
    e = _int(e, "e", minimum=0)
    f = _int(f, "f", minimum=0)
    return 2 * (v - e + f)


# --------------------------------------------------------- L1 causal lattice
# Points (t, x) in Z^2; p <= q iff |x_q - x_p| <= t_q - t_p (future cone).

def _point(p, name):
    items = _materialize(p, name)
    if len(items) != 2:
        raise InvalidExactInput(f"{name} must be a (t, x) pair, got length {len(items)}")
    return (_int(items[0], f"{name}[0]"), _int(items[1], f"{name}[1]"))


def causal_leq(p, q):
    p = _point(p, "p")
    q = _point(q, "q")
    return abs(q[1] - p[1]) <= q[0] - p[0]


def dilate(p, k):
    p = _point(p, "p")
    k = _int(k, "k", minimum=1)
    return (k * p[0], k * p[1])


def diamond_count_bruteforce(n):
    """#{(t,x): |t| + |x| <= n} by enumeration."""
    n = _int(n, "n", minimum=0)
    return sum(1 for t in range(-n, n + 1) for x in range(-n, n + 1)
               if abs(t) + abs(x) <= n)


def diamond_count_formula(n):
    n = _int(n, "n", minimum=0)
    return 2 * n * n + 2 * n + 1


def diamond_ratio_bounds(n):
    """Exact bounds: 2 < count/n^2 <= 2 + 3/n for n >= 1 (scaling fence:
    a counting ratio, not a continuum-limit or Lorentz claim)."""
    n = _int(n, "n", minimum=1)
    ratio = F(diamond_count_formula(n), n * n)
    return ratio, (F(2) < ratio <= 2 + F(3, n))


def propagate_support(support, steps):
    """Local update on Z: support expands by at most 1 per step.
    Returns the exact reachable set after `steps` steps (graph distance)."""
    cur = {_int(x, f"support[{i}]")
           for i, x in enumerate(_materialize(support, "support"))}
    steps = _int(steps, "steps", minimum=0)
    for _ in range(steps):
        cur = cur | {x - 1 for x in cur} | {x + 1 for x in cur}
    return cur


# -------------------------------------------------------- constraint closure
# Finite constraint algebra: bracket [e_i, e_j] = sum_k f[i][j][k] e_k,
# f a Fraction tensor.  First-class closure = brackets stay in the span
# (automatic from the tensor form); the content is antisymmetry + Jacobi.
# A Dirac matrix D_ij = {C_i, C_j} antisymmetric of odd size is singular;
# even-size second-class pairs can be invertible.  Exact determinant.

def _structure_tensor(f, expected_n=None):
    rows = _materialize(f, "f")
    n = len(rows)
    if n == 0:
        raise InvalidExactInput("f must be a nonempty n x n x n tensor")
    if expected_n is not None and n != expected_n:
        raise InvalidExactInput(
            f"f dimension mismatch: got {n}, expected {expected_n}")
    out = []
    for i, row in enumerate(rows):
        row = _materialize(row, f"f[{i}]")
        if len(row) != n:
            raise InvalidExactInput(
                f"f[{i}] dimension mismatch: got {len(row)}, expected {n}")
        out.append([list(_exact_seq(cell, f"f[{i}][{j}]", n))
                    for j, cell in enumerate(row)])
    return out


def bracket(f, x, y):
    x = _exact_seq(x, "x")
    y = _exact_seq(y, "y", len(x))
    if not x:
        raise InvalidExactInput("x and y must be nonempty")
    f = _structure_tensor(f, expected_n=len(x))
    n = len(x)
    return tuple(sum((f[i][j][k] * x[i] * y[j]
                      for i in range(n) for j in range(n)), F(0))
                 for k in range(n))


def is_antisymmetric(f):
    f = _structure_tensor(f)
    n = len(f)
    return all(f[i][j][k] == -f[j][i][k]
               for i in range(n) for j in range(n) for k in range(n))


def jacobi_defects(f):
    """All Jacobi defect vectors [[e_i,e_j],e_k] + cyclic, as a list."""
    f = _structure_tensor(f)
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


def _square_matrix(matrix, name):
    rows = _materialize(matrix, name)
    n = len(rows)
    return [list(_exact_seq(row, f"{name}[{i}]", n))
            for i, row in enumerate(rows)]


def exact_det(matrix):
    """Fraction Gaussian elimination determinant (square exact matrix)."""
    a = _square_matrix(matrix, "matrix")
    n = len(a)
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
    """D_ij = {C_i, C_j} from a square exact matrix of bracket values.

    Dimension/exactness are validated here; antisymmetry remains the
    caller's check, as before.
    """
    return _square_matrix(bracket_values, "bracket_values")


# ------------------------------------------------- tensor differential sign
def tensor_d_squared_entry(graded):
    """Two-step complex Z --1--> Z tensored with itself.

    D = d (x) I + s I (x) d with s = -1 graded, s = +1 unsigned.
    (D^2)(e0 (x) e0) coefficient of e1 (x) e1 is 1 + s: 0 graded, 2 unsigned.
    F2-only tests conceal this; characteristic zero does not.
    """
    if not isinstance(graded, bool):
        raise InvalidExactInput(
            f"graded must be bool, got {type(graded).__name__}: {graded!r}")
    s = F(-1) if graded else F(1)
    return F(1) + s
