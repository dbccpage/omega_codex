"""Exact checks: does the energy density answer itself the way general relativity needs?
1. Closure: H = (A pi_ij pi_ij + B pi^2)/sqrt g + C sqrt g R (+ cosmological term).
   At a flat metric with arbitrary pi, {H(N),H(M)} minus a pure momentum constraint must vanish.
2. Quantum: for such an energy density the bracket has NO lambda correction; the lambda term
   appears only when the answer, metric o momentum, is reordered.  Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import factorial, comb
import random, sys
random.seed(3); res = []
def check(n, ok): res.append(bool(ok)); print(('PASS ' if ok else 'FAIL ')+n, flush=True)
# polynomials: dict exponent tuple -> Fraction
def add(*ts):
    d = {}
    for c, p in ts:
        for k, v in p.items():
            w = d.get(k, 0)+c*v
            if w: d[k] = w
            else: d.pop(k, None)
    return d
def mul(a, b):
    d = {}
    for k, v in a.items():
        for l, w in b.items():
            m = tuple(x+y for x, y in zip(k, l)); d[m] = d.get(m, 0)+v*w
    return {k: v for k, v in d.items() if v}
def D(p, i, n=1):
    for _ in range(n):
        p = {k[:i]+(k[i]-1,)+k[i+1:]: v*k[i] for k, v in p.items() if k[i]}
    return p
def rnd(d, deg=2, terms=4):
    return add(*[(F(random.choice([-3, -2, -1, 1, 2, 3])), {tuple(random.randint(0, deg) for _ in range(d)): F(1)}) for _ in range(terms)])
def box(p, d):                       # integral over the torus is replaced by a cut-off bump
    return sum(v*__import__('math').prod(F(2, e+1) if e % 2 == 0 else 0 for e in k) for k, v in p.items())
def closure(d, A, B, C, N, M, pi):
    """{H(N),H(M)} at g=flat: dV(N)/dg_ij = C(d_i d_j N - delta_ij lap N), dK(M)/dpi = M(2A pi_ij+2B delta_ij pi)
    (terms without derivatives of N, M cancel by antisymmetry)."""
    tr = add(*[(1, pi[i][i]) for i in range(d)]); out = {}
    for s, n, m in ((1, N, M), (-1, M, N)):
        lap = add(*[(1, D(n, i, 2)) for i in range(d)])
        for i in range(d):
            for j in range(d):
                dv = D(D(n, i), j)
                dk = add((2*A, pi[i][j]))
                if i == j: dv = add((1, dv), (-1, lap)); dk = add((1, dk), (2*B, tr))
                out = add((1, out), (s*C, mul(mul(dv, dk), m)))
    mom = {}                         # -2 d_i pi_ij contracted with (M d_j N - N d_j M)
    for i in range(d):
        for j in range(d):
            mom = add((1, mom), (-2*A*C, mul(D(pi[i][j], i), add((1, mul(M, D(N, j))), (-1, mul(N, D(M, j)))))))
    return box(add((1, out), (-1, mom)), d)
for d in (2, 3, 4):
    bump = {(0,)*d: F(1)}
    for i in range(d):
        u = tuple(2 if j == i else 0 for j in range(d)); q = {(0,)*d: F(1), u: F(-1)}
        for _ in range(3): bump = mul(bump, q)
    N, M = mul(bump, rnd(d, 1, 3)), rnd(d, 1, 3)
    pi = [[None]*d for _ in range(d)]
    for i in range(d):
        for j in range(i, d): pi[i][j] = pi[j][i] = rnd(d, 1, 2)
    A, C = F(3), F(-5, 2)
    r = lambda B: closure(d, A, B, C, N, M, pi)
    r0, r1 = r(F(0)), r(F(1)); root = -r0/(r1-r0)          # linear in B
    check(f'{d} space dimensions: closure forces B = -A/(d-1)', root == -A/(d-1) and r(root) == 0 and r1 != r0)
# Moyal brackets on 3 sites: variables g0,g1,g2,p0,p1,p2 ; results graded by powers of lambda
n = 3
def bi(f, g, order):                 # P^order(f,g)/order!
    out = {}
    def rec(f, g, left, start, c):
        nonlocal out
        if not f or not g: return
        if left == 0: out = add((1, out), (c, mul(f, g))); return
        for s in range(start, 2*n):
            a = s % n; x, y, sg = (a, n+a, 1) if s < n else (n+a, a, -1)
            ff, gg = f, g
            for t in range(1, left+1):
                ff, gg = D(ff, x), D(gg, y)
                if t == left or s < 2*n-1: rec(ff, gg, left-t, s+1, c*F(sg**t, factorial(t)))
    rec(f, g, order, 0, F(1)); return out
def bracket(f, g): return [bi(f, g, 1), {k: -v for k, v in bi(f, g, 3).items()}, bi(f, g, 5)]
def compare(f, g): return [bi(f, g, 0), {k: -v for k, v in bi(f, g, 2).items()}, bi(f, g, 4)]
v = lambda i: {tuple(int(j == i) for j in range(2*n)): F(1)}
g_, p_ = [v(i) for i in range(n)], [v(n+i) for i in range(n)]
def pw(x, e):
    r = {(0,)*(2*n): F(1)}
    for _ in range(e): r = mul(r, x)
    return r
def H(N, kin):
    out = {}
    for a in range(n):
        b = (a+1) % n
        K = mul(add((2, pw(g_[a], 3)), (1, g_[a]), (5, pw(g_[a], 0))), pw(p_[a], kin))
        V = mul(pw(g_[a], 2), pw(add((1, g_[b]), (-1, g_[a])), 4))
        out = add((1, out), (N[a], K), (N[a], V))
    return out
N, M = [F(2), F(-1), F(3)], [F(1), F(4), F(-2)]
b = bracket(H(N, 2), H(M, 2))
check('energy quadratic in momentum: bracket is nonzero with no lambda correction', b[0] and not b[1] and not b[2])
b3 = bracket(H(N, 4), H(M, 4))
check('control, energy quartic in momentum: lambda correction appears', bool(b3[1]))
q, mom, y = pw(g_[0], 2), mul(g_[0], p_[0]), p_[0]
loop = add((1, compare(q, compare(mom, y)[0])[1]), (1, compare(q, compare(mom, y)[1])[0]),
           (-1, compare(mom, compare(q, y)[0])[1]), (-1, compare(mom, compare(q, y)[1])[0]))
want = add((-1, bi(bi(q, mom, 1), y, 1)))
check('comparing a metric function with a momentum constraint depends on order, at first power of lambda', loop == want and loop)
print(f'{sum(res)}/{len(res)}'); sys.exit(not all(res))
