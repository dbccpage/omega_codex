#!/usr/bin/env python3
"""Exact finite checks for the fermion-sign presentation question.

All arithmetic is int / Fraction / Gaussian-rational pairs.  No floats.
AuthorityEffect: None.  These are finite witnesses, not general proofs;
the general signed-graph statement is proved in lean4/SignedGraphGauge.lean
(complete-graph form) and in prose for sparse graphs.
"""
from fractions import Fraction
from itertools import combinations, permutations, product

F = Fraction
CHECKS = []

def check(name, cond):
    CHECKS.append((name, bool(cond)))
    assert cond, name

# ---------- exact matrices over Fraction ----------
def mat(n, entries=None):
    M = [[F(0)] * n for _ in range(n)]
    if entries:
        for (i, j), v in entries.items():
            M[i][j] = F(v)
    return M

def mmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]

def madd(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]

def mscale(c, A):
    return [[c * x for x in row] for row in A]

def ident(n):
    return mat(n, {(i, i): 1 for i in range(n)})

def transpose(A):
    return [list(r) for r in zip(*A)]

def trace(A):
    return sum(A[i][i] for i in range(len(A)))

def anticomm(A, B):
    return madd(mmul(A, B), mmul(B, A))

def comm(A, B):
    return madd(mmul(A, B), mmul(B, A), -1)

# ---------- Fock / exterior algebra, ordered modes ----------
def subsets(n):
    return [s for r in range(n + 1) for s in combinations(range(n), r)]

def creation(n, j, order=None):
    """c^dagger_j in the occupation basis induced by `order` (tuple of modes).
    Basis vector for subset S is wedge of c^dagger in `order` sequence.
    Sign = (-1)^{# occupied modes before j in order}."""
    order = order or tuple(range(n))
    pos = {m: i for i, m in enumerate(order)}
    basis = subsets(n)
    idx = {s: i for i, s in enumerate(basis)}
    M = mat(len(basis))
    for s in basis:
        if j in s:
            continue
        before = sum(1 for m in s if pos[m] < pos[j])
        t = tuple(sorted(s + (j,)))
        M[idx[t]][idx[s]] = F((-1) ** before)
    return M

def annihilation(n, j, order=None):
    return transpose(creation(n, j, order))

for n in (2, 3, 4):
    cd = [creation(n, j) for j in range(n)]
    c = [annihilation(n, j) for j in range(n)]
    d = 2 ** n
    for i in range(n):
        for j in range(n):
            check(f"CAR n={n} i={i} j={j}",
                  anticomm(c[i], cd[j]) == (ident(d) if i == j else mat(d)))
            check(f"CAR cc n={n} i={i} j={j}", anticomm(c[i], c[j]) == mat(d))
    # parity P = (-1)^N, P c_j P = -c_j, P^2 = 1
    basis = subsets(n)
    P = mat(d, {(i, i): (-1) ** len(s) for i, s in enumerate(basis)})
    check(f"P^2=1 n={n}", mmul(P, P) == ident(d))
    for j in range(n):
        check(f"P c P=-c n={n} j={j}", mmul(mmul(P, c[j]), P) == mscale(F(-1), c[j]))
        check(f"{{P,c}}=0 n={n} j={j}", anticomm(P, c[j]) == mat(d))
    # odd operator has zero trace; even (number) operator need not
    check(f"tr c=0 n={n}", trace(c[0]) == 0)
    check(f"tr N0 n={n}", trace(mmul(cd[0], c[0])) == d // 2)

# graded tensor sign: (A x B)(C x D) = (-1)^{|B||C|} AC x BD, checked on
# Majorana-like odd factors for two modes split as 1+1.
def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]

X = [[F(0), F(1)], [F(1), F(0)]]
Z = [[F(1), F(0)], [F(0), F(-1)]]
I2 = ident(2)
# gamma0 = X (x) I (odd), gamma1 = Z (x) X (odd): anticommute, square to 1.
g0, g1 = kron(X, I2), kron(Z, X)
check("graded tensor Majoranas anticommute", anticomm(g0, g1) == mat(4))
check("gamma0^2=1", mmul(g0, g0) == ident(4))
check("gamma1^2=1", mmul(g1, g1) == ident(4))
# ungraded tensor X(x)I, I(x)X would commute: the Z string is the grading price.
check("ungraded factors commute (contrast)",
      comm(kron(X, I2), kron(I2, X)) == mat(4))

# ---------- ordering change: signed permutation similarity, hop signs move ----------
n = 3
basis = subsets(n)
idx = {s: i for i, s in enumerate(basis)}
def hopping(n, order, edges):
    H = mat(2 ** n)
    cd = [creation(n, j, order) for j in range(n)]
    c = [annihilation(n, j, order) for j in range(n)]
    for (i, j) in edges:
        H = madd(H, madd(mmul(cd[i], c[j]), mmul(cd[j], c[i])))
    # diagonal interaction, ordering-independent
    for s in basis:
        H[idx[s]][idx[s]] += F(len(s) * (len(s) - 1), 2)
    return H

ring = [(0, 1), (1, 2), (2, 0)]
H_a = hopping(n, (0, 1, 2), ring)
H_b = hopping(n, (2, 0, 1), ring)
# signed permutation U: basis vector in order a = sign * basis vector in order b,
# sign = parity of permutation sorting the wedge factors.
def order_sign(s, order):
    seq = [m for m in order if m in s]
    inv = sum(1 for i in range(len(seq)) for j in range(i + 1, len(seq)) if seq[i] > seq[j])
    return (-1) ** inv

U = mat(8, {(idx[s], idx[s]): order_sign(s, (2, 0, 1)) * order_sign(s, (0, 1, 2))
            for s in basis})
check("ordering change is diagonal sign gauge on configs (fixed subset labels)",
      mmul(mmul(U, H_a), U) == H_b)
diffs = [(basis[i], basis[j], H_a[i][j], H_b[i][j])
         for i in range(8) for j in range(8) if H_a[i][j] != H_b[i][j]]
check("some hop matrix elements flip sign under reordering", len(diffs) > 0)
print("ordering sign flips (from,to,old,new):", diffs[:4], "total", len(diffs))
# cycle holonomy of config graph is invariant: product of signs around any
# closed config walk is the same in both orderings (checked on all 3-cycles
# of configurations joined by nonzero hops).
def cycle_products(H):
    out = {}
    for a, b, cc in permutations(range(8), 3):
        if H[a][b] and H[b][cc] and H[cc][a] and a < b and a < cc:
            s = 1
            for x, y in ((a, b), (b, cc), (cc, a)):
                s *= 1 if H[x][y] > 0 else -1
            out[(a, b, cc)] = s
    return out
check("config cycle holonomies invariant under reordering",
      cycle_products(H_a) == cycle_products(H_b))

# permutation of mode labels (not just ordering): conjugation by the
# permutation operator preserves CAR and spectrum-bearing products.
# Exchange sign itself is intrinsic: c0^dag c1^dag |0> = - c1^dag c0^dag |0>.
cd = [creation(2, j) for j in range(2)]
vac = [F(1), F(0), F(0), F(0)]
def apply(M, v):
    return [sum(M[i][k] * v[k] for k in range(len(v))) for i in range(len(v))]
v01 = apply(mmul(cd[0], cd[1]), vac)
v10 = apply(mmul(cd[1], cd[0]), vac)
check("exchange antisymmetry is not a basis-sign convention",
      v01 == [-x for x in v10] and any(v01))

# ---------- Jordan-Wigner ----------
def jw_annihilation(n, j):
    # a_j = (prod_{k<j} Z_k) sigma^-_j on qubits, qubit 0 = leftmost factor
    ops = []
    for k in range(n):
        if k < j:
            ops.append(Z)
        elif k == j:
            ops.append([[F(0), F(1)], [F(0), F(0)]])  # sigma^-
        else:
            ops.append(I2)
    M = ops[0]
    for o in ops[1:]:
        M = kron(M, o)
    return M

for n in (3, 4):
    a = [jw_annihilation(n, j) for j in range(n)]
    ad = [transpose(x) for x in a]
    d = 2 ** n
    for i in range(n):
        for j in range(n):
            check(f"JW CAR n={n} {i} {j}",
                  anticomm(a[i], ad[j]) == (ident(d) if i == j else mat(d)))
# hop sign = (-1)^{occupied strictly between}: n=4, hop 0->3 with mode 1 filled
n = 4
a = [jw_annihilation(n, j) for j in range(n)]
ad = [transpose(x) for x in a]
hop = mmul(ad[3], a[0])
# config bits (q0 q1 q2 q3) as index; start 1100 (modes 0,1 filled) -> 0111? no:
# a0 empties mode0, ad3 fills mode3: 1100 -> 0101 in bit order (q0..q3)=1100->0101
src = 0b1100
dst = 0b0101
check("JW hop sign with one occupied between = -1", hop[dst][src] == -1)
src2, dst2 = 0b1000, 0b0001
check("JW hop sign with none occupied between = +1", hop[dst2][src2] == 1)

# ---------- signed graphs: gauge removability iff cycle holonomy +1 ----------
def simple_cycles(nv, edges):
    adj = {i: set() for i in range(nv)}
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    cycles = set()
    def dfs(start, cur, path, seen):
        for w in adj[cur]:
            if w == start and len(path) >= 3:
                cyc = tuple(path)
                rots = [tuple(cyc[i:] + cyc[:i]) for i in range(len(cyc))]
                rev = tuple(reversed(cyc))
                rots += [tuple(rev[i:] + rev[:i]) for i in range(len(rev))]
                cycles.add(min(rots))
            elif w not in seen and w > start:
                dfs(start, w, path + [w], seen | {w})
    for s in range(nv):
        dfs(s, s, [s], {s})
    return sorted(cycles)

def gaugeable(nv, edges, signs, target=1):
    """exists g in {+-1}^nv with g_u g_v s_uv = target on every edge."""
    for g in product([1, -1], repeat=nv):
        if all(g[u] * g[v] * s == target for (u, v), s in zip(edges, signs)):
            return True
    return False

def cycle_ok(edges, signs, cycles, target=1):
    sgn = {tuple(sorted(e)): s for e, s in zip(edges, signs)}
    for cyc in cycles:
        prod = 1
        L = len(cyc)
        for i in range(L):
            prod *= sgn[tuple(sorted((cyc[i], cyc[(i + 1) % L])))]
        if prod != target ** L:
            return False
    return True

graphs = {
    "path4": (4, [(0, 1), (1, 2), (2, 3)]),
    "triangle": (3, [(0, 1), (1, 2), (2, 0)]),
    "square": (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
    "square+diag": (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]),
    "K4": (4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
    "star+leaf-edge": (5, [(0, 1), (0, 2), (0, 3), (3, 4), (4, 1)]),
    "two-triangles-share-vertex": (5, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]),
    "disconnected": (5, [(0, 1), (1, 2), (2, 0), (3, 4)]),
}
for name, (nv, edges) in graphs.items():
    cycles = simple_cycles(nv, edges)
    for signs in product([1, -1], repeat=len(edges)):
        for target in (1, -1):
            check(f"gauge iff cycles {name} target={target} signs={signs}",
                  gaugeable(nv, edges, signs, target) ==
                  cycle_ok(edges, signs, cycles, target))
    print(f"{name}: {len(edges)} edges, {len(cycles)} simple cycles, "
          f"all {2**len(edges)} signings x 2 targets verified")

# the two targets differ exactly by bipartiteness obstruction:
tri = graphs["triangle"][1]
check("triangle all + : not stoquastic-gaugeable, all-+ gaugeable",
      not gaugeable(3, tri, [1, 1, 1], -1) and gaugeable(3, tri, [1, 1, 1], 1))
check("triangle ++- : stoquastic-gaugeable, not all-+ gaugeable",
      gaugeable(3, tri, [1, 1, -1], -1) and not gaugeable(3, tri, [1, 1, -1], 1))
sq = graphs["square"][1]
check("square all + : both targets gaugeable (bipartite)",
      gaugeable(4, sq, [1] * 4, -1) and gaugeable(4, sq, [1] * 4, 1))
# self-loop / diagonal sign is gauge-invariant
check("diagonal sign invariant under diagonal gauge",
      all(g * g * s == s for g in (1, -1) for s in (1, -1)))

# ---------- complex phase holonomy (Gaussian rationals) ----------
def gmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def gconj(x):
    return (x[0], -x[1])
ONE = (F(1), F(0)); I_ = (F(0), F(1))
# triangle phases (i, i, i): cycle product -i != 1, not removable by U(1) gauge
ph = [I_, I_, I_]
prod = ONE
for x in ph:
    prod = gmul(prod, x)
check("phase triangle holonomy i^3=-i != 1", prod == (F(0), F(-1)))
# removable: phases from vertex phases phi=(1,i,-1): theta_uv = phi_v/phi_u
phi = [ONE, I_, (F(-1), F(0))]
theta = [gmul(phi[1], gconj(phi[0])), gmul(phi[2], gconj(phi[1])),
         gmul(phi[0], gconj(phi[2]))]
prod2 = ONE
for x in theta:
    prod2 = gmul(prod2, x)
check("coboundary phase triangle holonomy = 1", prod2 == ONE)
# amplitude cancellation with rational moduli (3-4-5): w + conj(w) real,
# |w| = 1 exactly for w=(3+4i)/5
w = (F(3, 5), F(4, 5))
check("|w|^2=1 exact", w[0] ** 2 + w[1] ** 2 == 1)
s = (w[0] + gconj(w)[0], w[1] + gconj(w)[1])
check("w+conj(w)=6/5, Z_abs=2, |Z|/Z_abs=3/5", s == (F(6, 5), F(0)))

# ---------- average sign, variance, degradation (exact) ----------
def avg_sign(weights):
    Z = sum(weights)
    Za = sum(abs(x) for x in weights)
    return Z, Za, (Z / Za if Za else None)

Z, Za, av = avg_sign([F(2), F(-1), F(-1)])
check("[2,-1,-1] Z=0 Z_abs=4 avg=0 (cancellation, no cycle needed)",
      (Z, Za, av) == (0, 4, 0))
Z, Za, av = avg_sign([F(3), F(-1), F(2), F(-2)])
check("avg sign 1/4", av == F(1, 4))
# |avg| <= 1, equality iff all nonzero weights share a sign: exhaustive small
for ws in product([F(-2), F(-1), F(0), F(1), F(2)], repeat=4):
    if all(x == 0 for x in ws):
        continue
    _, _, av = avg_sign(list(ws))
    check("avg sign bound", -1 <= av <= 1)
    same = all(x >= 0 for x in ws) or all(x <= 0 for x in ws)
    check("avg sign equality case", (abs(av) == 1) == same)
# variance of sign mean under |w| sampling: (1-av^2)/M ; M for rel err eps
av = F(1, 4); eps = F(1, 10)
M_needed = (1 - av * av) / (eps * eps * av * av)
check("variance sample bound exact M>=1500", M_needed == 1500)
# degradation under k independent copies: av^k, M bound grows like av^{-2k}
for k in range(1, 7):
    avk = av ** k
    Mk = (1 - avk * avk) / (eps * eps * avk * avk)
    print(f"copies k={k}: avg sign {avk}, M>={Mk}")
check("degradation ratio exact", ((1 - av**4) / av**4) / ((1 - av**2) / av**2) > 16)
# Z_abs/Z = exp(beta * dF) as exact ratio; no log taken
Z, Za, av = avg_sign([F(5), F(-3), F(1)])
check("Z_abs/Z exact = 3", Za / Z == 3 and av == F(1, 3))

# ---------- coarse-graining / projection loss ----------
# fiber pushforward preserves Z exactly, can only decrease Z_abs
weights = {(0, 0): F(3), (0, 1): F(-2), (1, 0): F(1), (1, 1): F(-1)}
def pushforward(weights, key):
    out = {}
    for cfg, w in weights.items():
        out[key(cfg)] = out.get(key(cfg), F(0)) + w
    return out
coarse = pushforward(weights, lambda c: c[0])     # forget mode 1 (parity-blind)
Z, Za, _ = avg_sign(list(weights.values()))
Zc, Zac, _ = avg_sign(list(coarse.values()))
check("pushforward preserves Z", Zc == Z == 1)
check("pushforward strictly drops Z_abs here", Zac == 1 and Za == 7)
# reconstruction impossible: same pushforward, different Z_abs and observable
weights2 = {(0, 0): F(1), (0, 1): F(0), (1, 0): F(0), (1, 1): F(0)}
check("same coarse data, different fine Z_abs",
      pushforward(weights2, lambda c: c[0]) == coarse and
      avg_sign(list(weights2.values()))[1] != Za)
# parity projection is not a pushforward: it deletes a sector, Z changes
even = {c: w for c, w in weights.items() if sum(c) % 2 == 0}
check("parity-sector projection changes Z", sum(even.values()) == 2 != Z)
# observable numerator need not cancel when Z does (pairing fence)
check("observable doublet", (F(1) + F(-1) == 0) and (F(1) * 1 + F(-1) * (-1) == 2))

# ---------- fixed gauge class vs arbitrary basis ----------
# Triangle H, all off-diagonal +1: diagonal-gauge stoquastic-obstructed,
# but T = I - beta H has positive eigenvalues 1-2b, 1+b, 1+b; in the
# eigenbasis the same trace is a sum of positive terms.
beta = F(1, 4)
H = [[F(0) if i == j else F(1) for j in range(3)] for i in range(3)]
T = madd(ident(3), mscale(-beta, H))
T3 = mmul(mmul(T, T), T)
Zocc = trace(T3)
Tabs = [[abs(x) for x in row] for row in T]
Zaocc = trace(mmul(mmul(Tabs, Tabs), Tabs))
Zeig = (1 - 2 * beta) ** 3 + 2 * (1 + beta) ** 3
check("trace basis-independent", Zocc == Zeig)
print(f"triangle transfer: Z={Zocc} Z_abs(occ)={Zaocc} avg={Zocc/Zaocc} "
      f"Z_abs(eigen)={Zeig}")
check("occupation avg sign < 1", Zocc / Zaocc < 1)
check("eigenbasis avg sign = 1 (all terms positive)", Zeig == Zocc and Zeig > 0)
# yet no diagonal sign gauge makes H stoquastic (cycle obstruction above)
check("diagonal gauge cannot do what eigenbasis does",
      not gaugeable(3, tri, [1, 1, 1], -1))
# small beta: obstruction present but avg sign near 1 (MC difficulty != cycle)
beta2 = F(1, 16)
T = madd(ident(3), mscale(-beta2, H))
Tabs = [[abs(x) for x in row] for row in T]
r = trace(mmul(mmul(T, T), T)) / trace(mmul(mmul(Tabs, Tabs), Tabs))
print(f"beta=1/16 avg sign {r}")
check("obstructed but avg sign > 9/10 at small beta", r > F(9, 10))

# ---------- bosonic contrast: truncated CCR fails only at boundary ----------
def bosonic_ladder(N):
    # a|m> = sqrt(m)|m-1> has irrational entries; use number-operator form:
    # check [a,a^dag]=1 via a^dag a = N, a a^dag = N+1 on truncated space
    # with exact integer matrices for N_op and shift S (S|m>=|m+1>).
    S = mat(N + 1, {(m + 1, m): 1 for m in range(N)})
    Nop = mat(N + 1, {(m, m): m for m in range(N + 1)})
    return S, Nop
S, Nop = bosonic_ladder(3)
# S^T S = I - |N><N| (boundary defect), S S^T = I - |0><0|
check("truncated shift defect at top level",
      mmul(transpose(S), S) == mat(4, {(i, i): 1 for i in range(3)}))
# fermionic occupation is already finite: c c^dag + c^dag c = 1 exactly, no defect
check("fermion single mode exact, no truncation defect",
      anticomm(annihilation(1, 0), creation(1, 0)) == ident(2))

print(f"\n{len(CHECKS)} exact checks passed")
