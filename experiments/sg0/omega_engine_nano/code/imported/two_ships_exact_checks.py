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

"""Exact checks for 'mixed compatibility' (round V). Python standard library only.
Two modes. Each mode's operators are polynomials in (a*, a) plus finite matrices in the
number basis, over the Gaussian rationals. a*|n>=|n+1>, a|n>=n|n-1>, so nothing is rounded.
x o y = (xy+yx)/2 and {x,y} = (xy-yx)/(i h), hence lambda = h^2/4."""
from fractions import Fraction as F
from math import comb, factorial, pi, sqrt
import random, sys
random.seed(5)
H = F(3, 2); LAM = H*H/4; MU = F(2, 7)
class Z:                                   # Gaussian rational
    __slots__ = ('r', 'i')
    def __init__(s, r, i=0): s.r, s.i = F(r), F(i)
    def __add__(s, o): return Z(s.r+o.r, s.i+o.i)
    def __mul__(s, o): return Z(s.r*o.r-s.i*o.i, s.r*o.i+s.i*o.r)
    def __bool__(s): return bool(s.r or s.i)
def one_mode(x, y):                        # basis products
    if x[0] == 'P' and y[0] == 'P':        # a*^i a^j a*^k a^l
        _, i, j = x; _, k, l = y
        return {('P', i+k-t, j+l-t): factorial(t)*comb(j, t)*comb(k, t) for t in range(min(j, k)+1)}
    if x[0] == 'S' and y[0] == 'S': return {('S', x[1], y[2]): 1} if x[2] == y[1] else {}
    if x[0] == 'P':                        # acts on the ket |m>
        _, i, j = x; _, m, n = y
        return {} if m < j else {('S', m-j+i, n): factorial(m)//factorial(m-j)}
    _, m, n = x; _, i, j = y               # <n| a*^i a^j
    if n < i: return {}
    r = n-i+j
    return {('S', m, r): factorial(r)//factorial(n-i)}
def lin(*ts):
    d = {}
    for c, x in ts:
        c = c if isinstance(c, Z) else Z(c)
        for k, v in x.items():
            w = d.get(k, Z(0))+c*v
            if w: d[k] = w
            else: d.pop(k, None)
    return d
def mul(x, y):
    d = {}
    for (a, b), v in x.items():
        for (c, e), w in y.items():
            for k1, n1 in one_mode(a, c).items():
                for k2, n2 in one_mode(b, e).items():
                    d[k1, k2] = d.get((k1, k2), Z(0))+v*w*Z(n1*n2)
    return {k: v for k, v in d.items() if v}
I = ('P', 0, 0); ONE = {(I, I): Z(1)}
def tau(x):                                # trace of the part that is finite in BOTH modes
    t = Z(0)
    for (a, b), v in x.items():
        if a[0] == b[0] == 'S' and a[1] == a[2] and b[1] == b[2]: t = t+v
    return t
mu = Z(0)
def cmp_(x, y):
    return lin((F(1, 2), mul(x, y)), (F(1, 2), mul(y, x)), (mu*tau(x)*tau(y), ONE))
def rsp(x, y):
    c = Z(0, -1/H); return lin((c, mul(x, y)), (c*Z(-1), mul(y, x)))
def defect(l, x, d, y):
    return lin((1, cmp_(x, cmp_(d, y))), (-1, cmp_(d, cmp_(x, y))), (l, rsp(rsp(x, d), y)))
def mode(w, t): return {((k, I) if w == 0 else (I, k)): v for k, v in t.items()}
# q=(a+a*)/1, p = i h (a*-a)/2 : {q,p}=1
def pair(w): return (mode(w, {('P', 0, 1): Z(1), ('P', 1, 0): Z(1)}),
                     mode(w, {('P', 1, 0): Z(0, H/2), ('P', 0, 1): Z(0, -H/2)}))
q, p = pair(0); Q, S = pair(1)
def rnd_local(w):
    t = {}
    for _ in range(2): t['P', random.randint(0, 2), random.randint(0, 1)] = Z(random.randint(-3, 3) or 1, random.randint(-2, 2))
    for _ in range(2): t['S', random.randint(0, 2), random.randint(0, 2)] = Z(random.randint(-3, 3) or 1, random.randint(-2, 2))
    t['S', 1, 1] = Z(2)
    return mode(w, t)
def rnd(): return lin((1, mul(rnd_local(0), rnd_local(1))), (1, rnd_local(0)), (1, rnd_local(1)))
res = []
def check(name, ok): res.append(ok); print(('PASS ' if ok else 'FAIL ')+name, flush=True)
z = lambda d: not d
def same(x, y): return z(lin((1, x), (-1, y)))
s1, t1 = mode(0, {('S', 0, 0): Z(1)}), mode(1, {('S', 0, 0): Z(1)}); s = mul(s1, t1)
for m, nm in ((Z(0), 'ordinary two-mode algebra'), (Z(MU), 'tilted algebra (adds mu*tr*tr)')):
    mu = m; x, y, w = rnd(), rnd(), rnd()
    check(nm+': unit, {q,p}={Q,S}=1', same(cmp_(ONE, x), x) and same(rsp(q, p), ONE) and same(rsp(Q, S), ONE))
    check(nm+': Leibniz on random observables', same(rsp(x, cmp_(y, w)), lin((1, cmp_(rsp(x, y), w)), (1, cmp_(y, rsp(x, w))))))
    check(nm+': Jacobi on random observables', z(lin((1, rsp(rsp(x, y), w)), (1, rsp(rsp(y, w), x)), (1, rsp(rsp(w, x), y)))))
    check(nm+': each system obeys lambda internally', all(z(defect(LAM, *(rnd_local(k) for _ in range(3)))) for k in (0, 1)))
    sm = lambda a, b: lin((1, cmp_(cmp_(a, a), cmp_(b, b))), (-1, cmp_(cmp_(a, b), cmp_(a, b))))
    Q2 = lin((1, Q), (1, cmp_(q, q)))       # answers p with 2q: cross brackets are not constants
    check(nm+': second moment of (q,p), (Q,S), (Q+q^2,S) is -3 lambda', all(same(sm(a, b), lin((-3*LAM, ONE))) for a, b in ((q, p), (Q, S), (Q2, S))))
    c = cmp_(cmp_(q, Q), cmp_(p, S)); r1 = cmp_(Q, cmp_(q, cmp_(p, S))); r2 = cmp_(q, cmp_(Q, cmp_(p, S)))
    check(nm+': both counts of (qQ)(pS) give -lambda', same(c, lin((1, r1), (-LAM, ONE))) and same(r1, r2))
    d = defect(LAM, q, s, s)
    want = lin((m*tau(s)*tau(s), q), (m*tau(s)*tau(cmp_(q, s))*Z(-1), ONE))
    check(nm+': defect of q on a localized joint observable '+('vanishes' if not m else 'is nonzero and as predicted'), same(d, want) and z(d) == (not m))
# square of a hermitian localized observable stays positive: s o s = s + mu
check('tilted: s o s = s + mu, with s a projector and mu > 0', same(cmp_(s, s), lin((1, s), (MU, ONE))))
# rescaling keeps both operations, moves the charge
mu = Z(0); r = F(5, 3); qr, pr = lin((r, q)), lin((1/r, p))
check('(q,p) -> (rq, p/r) keeps bracket and second moment', same(rsp(qr, pr), ONE) and same(sm(qr, pr), lin((-3*LAM, ONE))))
# news pair with compact support in retarded time: f=(1-u^2)^3, g=u f, on [-1,1]
def pm(a, b):
    c = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): c[i+j] += x*y
    return c
f = [F(1)]
for _ in range(3): f = pm(f, [F(1), F(0), F(-1)])
g = [F(0)]+f; dg = [i*c for i, c in enumerate(g)][1:]; df = [i*c for i, c in enumerate(f)][1:]
integ = lambda a: sum(c*2/F(i+1) for i, c in enumerate(a) if i % 2 == 0)
om = integ(pm(f, dg))-integ(pm(g, df))
check(f'news profiles f, uf on a bounded interval have nonzero symplectic pairing ({om})', om != 0)
# fine-structure formulas, CODATA 2022 inputs
e, h, cc, eps, GN, me = 1.602176634e-19, 6.62607015e-34, 299792458., 8.8541878188e-12, 6.67430e-11, 9.1093837139e-31
lam = (h/2/pi)**2/4; Sem = e*e/(4*pi*eps*cc); al = Sem/(h/2/pi)
forms = [Sem/2/sqrt(lam), sqrt(3)*Sem/2/sqrt(3*lam), 1/(eps*cc)/(2*h/e**2), e*e/(8*pi*eps*cc*sqrt(lam))]
check(f'five forms of alpha agree, 1/alpha = {1/al:.9f}', all(abs(x/al-1) < 1e-14 for x in forms) and abs(1/al-137.035999177) < 2e-8)
gm = h/e; am = gm*gm*eps*cc*cc/(4*pi*(h/2/pi)*cc)
check(f'alpha_electric * alpha_magnetic = {al*am:.12f} at the smallest Dirac charge', abs(al*am-.25) < 1e-13)
print(f'{sum(res)}/{len(res)}'); sys.exit(not all(res))

"""Exact checks: one constant under gravitational constraints. Standard library, no floats.

One Fourier mode k along z of linearized gravity (six pairs h_ij, pi_ij) with two clocks A, B
held at fixed places. Clock energy is the mass density. Constraints:
    C0  = k^2 (h_xx + h_yy) - kap (wA H_A + wB H_B)        (Hamiltonian constraint)
    C_i = 2 k pi_iz                                        (momentum constraint, matter at rest)
Polynomials are dicts {((var, power), ...): {lambda power: coefficient}} flattened to keys.
quantum pairs get the constant l (formal). hybrid=True keeps gravity at constant 0.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial

PAIRS = ["xx", "yy", "zz", "xz", "yz", "xy", "A", "B", "R"]
IDX = {n: i for i, n in enumerate(PAIRS)}
NV = 2*len(PAIRS); GRAV = range(0, 6)

def clean(d): return {k: v for k, v in d.items() if v}
def add(*fs):
    r = {}
    for f in fs:
        for k, v in f.items(): r[k] = r.get(k, 0)+v
    return clean(r)
def sc(c, f): return clean({k: F(c)*v for k, v in f.items()})
def sub(f, g): return add(f, sc(-1, g))
def lam(f): return {k[:-1]+(k[-1]+1,): v for k, v in f.items()}
def var(pair, mom): return {tuple(int(j == 2*IDX[pair]+mom) for j in range(NV))+(0,): F(1)}
ONE = {(0,)*(NV+1): F(1)}

def both(f, g, hybrid=False):
    T = {}
    for a, x in f.items():
        for b, y in g.items(): T[a, b, 0] = T.get((a, b, 0), 0)+x*y   # last slot: gravity derivatives used
    even, odd, m = {}, {}, 0                                          # m: total order
    while T:
        for (a, b, gr), v in T.items():
            q = m-gr if hybrid else m            # order carrying the constant l
            if hybrid and gr > 1: continue
            key = tuple(i+j for i, j in zip(a, b))
            if hybrid and gr == 1:
                if q % 2: continue
                tgt, c, p = odd, F((-1)**(q//2), factorial(q)), q//2
            else:
                tgt, c, p = (odd if q % 2 else even), F((-1)**(q//2), factorial(q)), q//2
            key = key[:-1]+(key[-1]+p,); tgt[key] = tgt.get(key, 0)+c*v
        N = {}
        for (a, b, gr), v in T.items():
            for i in range(len(PAIRS)):
                isg = i in GRAV
                if hybrid and isg and gr: continue
                # in the hybrid, gravity derivative is taken first so that orders are not overcounted
                if hybrid and isg and m > 0: continue
                for u, w, s in ((2*i, 2*i+1, 1), (2*i+1, 2*i, -1)):
                    if a[u] and b[w]:
                        a2 = a[:u]+(a[u]-1,)+a[u+1:]; b2 = b[:w]+(b[w]-1,)+b[w+1:]
                        k = (a2, b2, gr+(1 if hybrid and isg else 0)); N[k] = N.get(k, 0)+s*v*a[u]*b[w]
        T, m = clean(N), m+1
    return clean(even), clean(odd)
def o(f, g, h=False): return both(f, g, h)[0]
def br(f, g, h=False): return both(f, g, h)[1]
def loop(c, a, x, h=False): return sub(o(c, o(a, x, h), h), o(a, o(c, x, h), h))
ok = []
def check(n, c): ok.append(bool(c)); print(("PASS " if c else "FAIL ")+n)
def show(f): return {k[-1]: str(v) for k, v in f.items() if not any(k[:-1])} if all(not any(k[:-1]) for k in f) else f"{len(f)} terms"

h = {n: var(n, 0) for n in PAIRS}; pi = {n: var(n, 1) for n in PAIRS}
TA, HA, TB, HB, TR, HR = h["A"], pi["A"], h["B"], pi["B"], h["R"], pi["R"]
k, kap, wA, wB = F(2), F(1, 5), F(1), F(3, 4)
C0 = sub(sc(k*k, add(h["xx"], h["yy"])), sc(kap, add(sc(wA, HA), sc(wB, HB))))
Cs = [C0]+[sc(2*k, pi[i]) for i in ("xz", "yz", "zz")]
check("the four constraints commute with each other", all(br(a, b) == {} for a in Cs for b in Cs))

hp, pp = sc(F(1, 2), sub(h["xx"], h["yy"])), sub(pi["xx"], pi["yy"])
check("graviton pair (h_plus, pi_plus) is gauge invariant and has bracket 1", all(br(z, c) == {} for z in (hp, pp) for c in Cs) and br(hp, pp) == ONE)

# dressed clocks: X is the gauge clock conjugate to C0; two dressings differ by a radiative part
X = sc(F(1)/(2*k*k), add(pi["xx"], pi["yy"]))
def dress(T, w, a, b): return add(T, sc(-kap*w, X), sc(kap*a, hp), sc(kap*b, pp))
DA, DB = dress(TA, wA, F(1), F(0)), dress(TB, wB, F(0), F(2))
check("bare clock readings are not gauge invariant, dressed ones are", br(TA, C0) != {} and all(br(D, c) == {} for D in (DA, DB) for c in Cs))
check("plain dressing keeps the clocks independent", br(dress(TA, wA, 0, 0), dress(TB, wB, 0, 0)) == {})
check("radiative dressing does not: {T_A^, T_B^} = kap^2 (a_A b_B - b_A a_B)", br(DA, DB) == sc(2*kap**2, ONE))

# which Joint fields survive
A2 = o(DA, DA)
res = sub(o(A2, o(HA, DB)), o(o(A2, HA), DB))
check("field indep FAILS", br(DA, DB) != {})
check("field cmpA FAILS, residual is exactly -lambda {{a,b},a'}", res != {} and res == sc(-1, lam(br(br(A2, DB), HA))))
check("local response survives dressing: {T_A^, H_A} = 1, {T_B^, H_A} = 0", br(DA, HA) == ONE and br(DB, HA) == {})
phys = [DA, HA, DB, HB, hp, pp, A2, o(DA, HB), o(HA, HA)]
check("Leibniz survives on gauge-invariant comparisons", all(br(a, o(b, c)) == add(o(br(a, b), c), o(b, br(a, c))) for a, b, c in product(phys, repeat=3)))
def E(c, d, v, x, hy=False):
    return sub(add(loop(x, d, br(c, v, hy), hy), loop(x, c, br(d, v, hy), hy)), add(loop(d, v, br(c, x, hy), hy), loop(c, v, br(d, x, hy), hy)))
Q = [A2, o(HA, HA), o(DA, DB), o(HB, hp), DB]
check("exchange identity without subsystems: zero residual on 625 dressed index choices", all(E(*t) == {} for t in product(Q, repeat=4)))

# classical gravity with quantum matter: the joint Leibniz rule must break, by lambda times a matter response
def leibdef(a, b, c): return sub(br(a, o(b, c, True), True), add(o(br(a, b, True), c, True), o(b, br(a, c, True), True)))
x, d, s = o(TA, TA), o(HA, HA), TA
check("hybrid: gravity comparisons are order-free, matter comparisons are not", all(loop(hp, a, b, True) == {} == loop(pp, a, b, True) for a in (x, d, hp, pp) for b in (s, d, hp)) and loop(x, d, s, True) != {})
gap = leibdef(o(pp, d, True), o(hp, s, True), x)
want = lam(br(br(x, d), s))
print("   residual for bare matter:", {str([ (PAIRS[i//2]+('p' if i%2 else 'q'), e) for i, e in enumerate(k_[:-1]) if e])+f' l^{k_[-1]}': str(v) for k_, v in gap.items()})
check("hybrid residual = +-lambda {{x,d},s}, independent of kappa", gap in (want, sc(-1, want)) and gap != {})
xd, sd = o(DA, DA, True), DA
gapd = leibdef(o(pp, d, True), o(hp, sd, True), xd)
check("dressing does not remove it", gapd != {})

# second-moment invariant
def gram(a, b): return sub(o(o(a, a), o(b, b)), o(o(a, b), o(a, b)))
check("dressed clocks: A^2 o B^2 - (A o B)^2 = -3 lambda {A,B}^2", gram(DA, DB) == lam(sc(-3*(2*kap**2)**2, ONE)))
kN, t1, t2 = F(2, 7), F(3), F(11)
OA = add(TA, o(sub(ONE, sc(kN, HB)), sub(sc(t1, ONE), TR))); OB = add(TB, o(sub(ONE, sc(kN, HA)), sub(sc(t2, ONE), TR)))
Con = sub(add(HR, HA, HB), sc(kN, o(HA, HB)))
check("Newtonian clocks O_A(t1), O_B(t2) commute with the constraint", br(OA, Con) == {} == br(OB, Con))
g = gram(OA, OB)
check("Two Ships invariant: O_A^2 o O_B^2 - (O_A o O_B)^2 = -3 lambda kappa^2 (t1-t2)^2, state independent", g == lam(sc(-3*(kN*(t1-t2))**2, ONE)))
k0 = lambda f: {a: b for a, b in f.items() if a[-1] == 0}
check("its classical value is 0", k0(g) == {})
print(f"{sum(ok)}/{len(ok)} checks passed"); raise SystemExit(0 if all(ok) else 1)

"""Exact checks for the one-constant theorem. Standard library only, no floats.

Comparisons of a party with n canonical pairs are polynomials. Exponent keys are
(q1,p1,...,qn,pn,l): the last slot is the power of the constant l (lambda), kept
formal, so an identity that passes holds for every value of lambda.
Comparison product  f o g = sum_k (-l)^k P^(2k)(f,g)/(2k)!
Response bracket    {f,g} = sum_k (-l)^k P^(2k+1)(f,g)/(2k+1)!     {q,p} = 1
l = 0 is classical mechanics, l = hbar^2/4 is quantum mechanics.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial

def clean(d): return {k: v for k, v in d.items() if v}
def add(*fs):
    r = {}
    for f in fs:
        for k, v in f.items(): r[k] = r.get(k, 0) + v
    return clean(r)
def sc(c, f): return clean({k: F(c)*v for k, v in f.items()})
def sub(f, g): return add(f, sc(-1, g))
def lam(f, m=1): return {k[:-1]+(k[-1]+m,): v for k, v in f.items()}
def at(f, val):
    r = {}
    for k, v in f.items():
        kk = k[:-1]+(0,); r[kk] = r.get(kk, 0) + v*F(val)**k[-1]
    return clean(r)

def both(f, g):
    """(comparison product, response bracket) with lambda formal."""
    if not f or not g: return {}, {}
    n = (len(next(iter(f)))-1)//2
    T = {}
    for a, x in f.items():
        for b, y in g.items(): T[a, b] = T.get((a, b), 0) + x*y
    even, odd, m = [], [], 0
    while T:
        s = {}
        for (a, b), v in T.items():
            k = tuple(i+j for i, j in zip(a, b)); k = k[:-1]+(k[-1]+m//2,)
            s[k] = s.get(k, 0) + v*F((-1)**(m//2), factorial(m))
        (odd if m % 2 else even).append(s)
        N = {}
        for (a, b), v in T.items():
            for i in range(n):
                for (u, w, sg) in ((2*i, 2*i+1, 1), (2*i+1, 2*i, -1)):
                    if a[u] and b[w]:
                        a2 = a[:u]+(a[u]-1,)+a[u+1:]; b2 = b[:w]+(b[w]-1,)+b[w+1:]
                        N[a2, b2] = N.get((a2, b2), 0) + sg*v*a[u]*b[w]
        T, m = clean(N), m+1
    return add(*even), add(*odd)
def o(f, g): return both(f, g)[0]
def br(f, g): return both(f, g)[1]
def mono(*e): return {tuple(e)+(0,): F(1)}

ok = []
def check(name, c):
    ok.append(bool(c)); print(("PASS " if c else "FAIL ")+name)

# 1. One pair: Leibniz, and order-dependence of comparing = -lambda * order-dependence of responding
M = [mono(i, j) for i in range(4) for j in range(4) if i+j <= 3]
leib = loop = jac = True
for a, b, c in product(M, repeat=3):
    leib &= br(a, o(b, c)) == add(o(br(a, b), c), o(b, br(a, c)))
    LL = sub(o(a, o(c, b)), o(c, o(a, b)))
    RR = sub(br(a, br(c, b)), br(c, br(a, b)))
    loop &= LL == sc(-1, lam(RR))
    jac &= RR == br(br(a, c), b)
check("Leibniz, all 1000 monomial triples of degree <= 3, lambda formal", leib)
check("[L_a,L_c] = -lambda [R_a,R_c], same triples", loop)
check("Jacobi, same triples", jac)

# 2. Two parties. One shared constant composes; two different constants do not.
def emb(f, slot): return {((k[0], k[1], 0, 0) if slot == 0 else (0, 0, k[0], k[1]))+(k[2],): v for k, v in f.items()}
q, p = mono(1, 0), mono(0, 1); q2, p2, qp = mono(2, 0), mono(0, 2), mono(1, 1)
S = [q, p, q2, p2, qp]
def ten(f, g): return o(emb(f, 0), emb(g, 1))
T2 = [ten(f, g) for f, g in ((q, p2), (qp, q), (p2, qp), (q2, q2), (qp, p2))]
check("shared constant: joint Leibniz holds on 125 joint triples",
      all(br(a, o(b, c)) == add(o(br(a, b), c), o(b, br(a, c))) for a, b, c in product(T2, repeat=3)))
def Dl(c, a, a1, l): return at(sub(o(c, o(a, a1)), o(a, o(c, a1))), l)
def pair(f, g, r, s):
    """tensor f(x)g as a dict, to compare joint values without choosing a joint product"""
    return clean({(a, b): x*y for a, x in f.items() for b, y in g.items()})
def forced_gap(la, lb, c, a, a1, e, b, b1):
    """({c,a} x {e,b}) o (a1 x b1) computed from party A minus the value computed from party B."""
    B = lambda f, g, l: at(br(f, g), l)
    u = pair(Dl(c, a, a1, la), B(B(e, b, lb), b1, lb), 0, 0)
    v = pair(B(B(c, a, la), a1, la), Dl(e, b, b1, lb), 0, 0)
    return sub(u, v)
trip = list(product(S, repeat=3))
def gaps(la, lb): return sum(1 for t in trip for s in trip if forced_gap(la, lb, *t, *s))
w = forced_gap(0, 1, qp, q, p, qp, q, p)
print("   classical x quantum, the same joint product computed two ways differs by", {k: str(v) for k, v in w.items()})
check("constants (0,1): contradiction exhibited", w)
S = [q, p2, qp]; trip = list(product(S, repeat=3))
g01, g11, g00 = gaps(0, 1), gaps(1, 1), gaps(0, 0)
print(f"   contradictory index choices out of {len(trip)**2}: (0,1) {g01}, (1,1) {g11}, (0,0) {g00}")
check("contradictions appear exactly when the constants differ", g01 > 0 and g11 == g00 == 0)

# 3. Lorentz transport in 2+1 from one pair; lambda never enters
J = sc(F(1, 4), add(p2, q2)); K1 = sc(F(1, 4), sub(q2, p2)); K2 = sc(F(1, 2), qp)
check("{K1,K2}=J, {J,K1}=-K2, {J,K2}=K1 with no lambda", br(K1, K2) == J and br(J, K1) == sc(-1, K2) and br(J, K2) == K1)
basis = [J, K1, K2]
def coords(f):
    a, b, c = f.get((2, 0, 0), 0), f.get((0, 2, 0), 0), f.get((1, 1, 0), 0)
    assert set(f) <= {(2, 0, 0), (0, 2, 0), (1, 1, 0)}
    return [2*(a+b), 2*(a-b), 2*c]
ad = lambda x: [coords(br(x, y)) for y in basis]
def tr2(x, y):
    X, Y = ad(x), ad(y); return sum(X[i][j]*Y[j][i] for i in range(3) for j in range(3))
G = [[tr2(x, y)/2 for y in basis] for x in basis]
check("trace of the double response is the Minkowski form diag(-1,1,1)", G == [[-1, 0, 0], [0, 1, 0], [0, 0, 1]])
check("quadratic continuations: response of every comparison of degree <= 6 is free of lambda",
      all(k[-1] == 0 for h in (q, p, q2, p2, qp) for i in range(7) for j in range(7-i) for k in br(h, mono(i, j))))
c3 = br(mono(3, 0), mono(0, 3)); print("   {q^3,p^3} =", {k: str(v) for k, v in c3.items()})
check("first cubic continuation sees it: {q^3,p^3} = 9q^2p^2 - 6 lambda", c3 == {(2, 2, 0): 9, (0, 0, 1): -6})
assoc = sub(o(o(K1, K2), K2), o(K1, o(K2, K2)))
curv = sc(-1, br(br(K1, K2), K2))
check("velocity space: curvature R(K1,K2)K2 = -K1, and associator = -lambda R(K1,K2)K2", curv == sc(-1, K1) and assoc == sc(-1, lam(curv)))

# closed loop of boosts with exact rational Thomas-Wigner rotation
def mm(A, B): return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def isq(x):
    from math import isqrt
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    return F(a, b) if F(a, b)**2 == x else None
found = None
small = [F(m, n) for n in range(1, 5) for m in range(1, 9)]
for b, x, y in product(small, repeat=3):
    if b == 1: continue
    A = [[x, y], [y, (1+y*y)/x]]; B = [[b, 0], [0, 1/b]]   # two boosts: symmetric, positive, det 1
    N = mm(A, B); r = isq((N[0][0]+N[1][1])**2+(N[1][0]-N[0][1])**2)
    if r:
        cs, sn = (N[0][0]+N[1][1])/r, (N[1][0]-N[0][1])/r
        R = [[cs, -sn], [sn, cs]]; P = mm([[cs, sn], [-sn, cs]], N); found = (A, B, R, N, P); break
A, B, R, N, P = found
print("   boosts", [[str(x) for x in r] for r in A], [[str(x) for x in r] for r in B], "leave a rotation with cos, sin =", R[0][0], R[1][0])
check("boost, boost, return boost closes up to a nontrivial rotation", P[0][1] == P[1][0] and P[0][0] > 0 and mm(R, P) == N and R[1][0] != 0)
def act(g, f):
    """substitute (q,p) -> g(q,p) in the polynomial"""
    Q = add(sc(g[0][0], q), sc(g[0][1], p)); Pp = add(sc(g[1][0], q), sc(g[1][1], p))
    r = {}
    def mul(f, h):
        z = {}
        for x, u in f.items():
            for y, v in h.items():
                k = tuple(i+j for i, j in zip(x, y)); z[k] = z.get(k, 0)+u*v
        return clean(z)
    for (i, j, l), v in f.items():
        t = {(0, 0, l): v}
        for _ in range(i): t = mul(t, Q)
        for _ in range(j): t = mul(t, Pp)
        r = add(r, t)
    return r
check("that loop preserves both operations for every lambda (100 pairs, degree <= 3)",
      all(act(N, o(f, g)) == o(act(N, f), act(N, g)) and act(N, br(f, g)) == br(act(N, f), act(N, g)) for f, g in product(M, repeat=2)))
a = F(2); JB = act([[a, 0], [0, 1/a]], J); cj = coords(JB)
check(f"moving clock generator reads gamma = {cj[0]} times the rest clock", cj[0] == (a**2+a**-2)/2 and cj[0]**2-cj[1]**2-cj[2]**2 == 1)

# 4. Finite matrices over Q(i): (re, im) pairs
class C:
    __slots__ = "r", "i"
    def __init__(s, r, i=0): s.r, s.i = F(r), F(i)
    def __add__(s, t): return C(s.r+t.r, s.i+t.i)
    def __mul__(s, t): return C(s.r*t.r-s.i*t.i, s.r*t.i+s.i*t.r)
    def __eq__(s, t): return s.r == t.r and s.i == t.i
def mx(A, B): return [[sum((A[i][k]*B[k][j] for k in range(len(B))), C(0)) for j in range(len(B[0]))] for i in range(len(A))]
def ma(A, B, c=C(1)): return [[x+c*y for x, y in zip(r, s)] for r, s in zip(A, B)]
def ms(c, A): return [[c*x for x in r] for r in A]
def jo(A, B): return ms(C(F(1, 2)), ma(mx(A, B), mx(B, A)))
def rb(A, B): return ms(C(0, F(-1, 2)), ma(mx(A, B), mx(B, A), C(-1)))   # (AB-BA)/(2i): lambda = 1
def kr(A, B): return [[x*y for x in r for y in s] for r in A for s in B]
def I(n): return [[C(int(i == j)) for j in range(n)] for i in range(n)]
X = [[C(0), C(1)], [C(1), C(0)]]; Z = [[C(1), C(0)], [C(0), C(-1)]]
Y = [[C(0), C(0, -1)], [C(0, 1), C(0)]]
Sop = ma(ma(ma(kr(Z, Z), kr(Z, X)), kr(X, Z)), kr(X, X), C(-1))
S2 = mx(Sop, Sop)
check("Bell operator: S^2 = 4 + 4 lambda {A0,A1}x{B0,B1}, here lambda = 1", S2 == ma(ms(C(4), I(4)), ms(C(4), kr(rb(Z, X), rb(Z, X)))))
check("so S^2 has eigenvalues 0 and 8 only: |S| <= 2 sqrt 2, against |S| <= 2 at lambda = 0", mx(S2, S2) == ms(C(8), S2) and S2 != ms(C(0), S2))
H3 = [[[C(1), C(2, 1), C(0, -1)], [C(2, -1), C(-3), C(1, 1)], [C(0, 1), C(1, -1), C(2)]],
      [[C(0), C(1, -2), C(3)], [C(1, 2), C(5), C(0, 1)], [C(3), C(0, -1), C(-1)]]]
tr = lambda A: sum((A[i][i] for i in range(len(A))), C(0))
x, k = H3; kx = rb(k, x)
check("finite matrices: tr(x{k,{k,x}}) = -tr({k,x}^2) < 0, so no boost-like {k,{k,x}} = +x",
      tr(mx(x, rb(k, kx))) == C(-1)*tr(mx(kx, kx)) and tr(mx(kx, kx)).r > 0)
E = [[C(0), C(1)], [C(0), C(0)]]
check("lambda < 0 realised by all real 2x2 matrices has a nonzero comparison with square zero", mx(E, E) == ms(C(0), E))

# 5. Observational commutation is strictly weaker than operator commutation
XZ, ZX = mx(X, Z), mx(Z, X)
conj = lambda U, A: mx(mx(U, A), [[C(U[j][i].r, -U[j][i].i) for j in range(2)] for i in range(2)])
check("XZ != ZX, but the two orders have the same response on every comparison", XZ != ZX and all(conj(XZ, A) == conj(ZX, A) for A in (I(2), X, Y, Z)))
ctl = lambda U: [[C(int(i == j)) if i < 2 or j < 2 else U[i-2][j-2] for j in range(4)] for i in range(4)]
plus = [[C(F(1, 2))]*2]*2; rho = kr(plus, [[C(1), C(0)], [C(0), C(0)]])
def runc(U): D = ctl(U); Dd = [[C(D[j][i].r, -D[j][i].i) for j in range(4)] for i in range(4)]; return mx(mx(D, rho), Dd)
def val(U): return tr(mx(kr(X, I(2)), runc(U)))
check("a composite with a control separates XZ.X from ZX.X: readings differ in sign", val(mx(XZ, X)) == C(-1)*val(mx(ZX, X)) and val(mx(XZ, X)) != C(0))

# 6. The earlier Two Ships commutators are lambda-blind (R, A, B pairs; T=q slot, H=p slot)
v = lambda i: {tuple(int(j == i) for j in range(6))+(0,): F(1)}
one = {(0,)*7: F(1)}; TR, HR, TA, HA, TB, HB = map(v, range(6)); kap, t1, t2 = F(2, 7), F(3), F(11)
OA = add(TA, o(sub(one, sc(kap, HB)), sub(sc(t1, one), TR))); OB = add(TB, o(sub(one, sc(kap, HA)), sub(sc(t2, one), TR)))
Con = sub(add(HR, HA, HB), sc(kap, o(HA, HB)))
check("both clock readings commute with the constraint", br(OA, Con) == {} and br(OB, Con) == {})
check("{O_A(t1),O_B(t2)} = kappa (t1-t2), with no lambda", br(OA, OB) == sc(kap*(t1-t2), one))
# 7. Boundary of the theorem: an irreversible coupling escapes it
P0, P1 = [[C(1), C(0)], [C(0), C(0)]], [[C(0), C(0)], [C(0), C(1)]]
Kr = [kr(kr_g, P) for kr_g, P in ((I(2), P0), (X, P1))]          # read the source, flip the geometry bit if it is 1
Kr = [mx(k_, kr(D_, I(2))) for k_ in Kr for D_ in (P0, P1)]       # geometry stays a classical bit
dag = lambda A: [[C(A[j][i].r, -A[j][i].i) for j in range(len(A))] for i in range(len(A))]
def heis(O):
    r = [[C(0)]*4 for _ in range(4)]
    for k_ in Kr: r = ma(r, mx(mx(dag(k_), O), k_))
    return r
check("measure-and-write: geometry bit responds to the source, source coherence is erased",
      heis(I(4)) == I(4) and heis(kr(Z, I(2))) == kr(Z, Z) and heis(kr(I(2), X)) == [[C(0)]*4 for _ in range(4)])

print(f"{sum(ok)}/{len(ok)} checks passed"); raise SystemExit(0 if all(ok) else 1)

#!/usr/bin/env python3
"""Exact integer checker for the Two Ships D1 separation experiment.

Companion to D1Separation.lean and spec.md in this directory.
Integer arithmetic only -- no floats anywhere.

Declared terms (see spec.md):
  reconstruction  s = (a1, a2, b1, b2), leg-split tick counts, all splits allowed
  report          p(s) = (a1+a2, b1+b2, (a1+a2)-(b1+b2))
  demand          d(s) = a1 - b1            (leg-1 clock difference at E)
  refined report  p*(s) = (p(s), d(s))

Checks:
  1. Enumeration at totals (10, 8): exactly 99 splits (11 x 9), and the
     demand ranges over every integer in [-8, 10].
  2. Witness pair x=(6,4,3,5), y=(4,6,5,3): p(x)=p(y), d(x)=+3, d(y)=-1.
  3. The positive-difference bit separates the pair, as does sign.
  4. The three splits x, y, z=(5,5,3,5) have the same report and distinct
     demands. Every Boolean assignment collides on two of the demands.
     Also, z and x share a sign and have distinct demands.
  5. d is a function of the refined report p* over the enumerated class,
     and is NOT a function of p: the single report (10, 8, +2) carries all
     19 values of d in [-8, 10].
  6. Negative control (equal-split restriction): over all splits with
     totals A, B <= 20 satisfying a2=a1 and b2=b1, 2*d = A - B holds
     without exception, so on that restricted class the demand is
     determined by the report. At totals (10, 8) the restricted class has
     exactly one member, (5,5,4,4), with d=+1.

Exit code 0 iff every check passes.
"""

import sys
from itertools import product


def report(s):
    a1, a2, b1, b2 = s
    return (a1 + a2, b1 + b2, (a1 + a2) - (b1 + b2))


def demand(s):
    a1, a2, b1, b2 = s
    return a1 - b1


def sign(n):
    return 1 if n > 0 else (-1 if n < 0 else 0)


def refined(s):
    return report(s), demand(s)


def main():
    failures = []

    def check(name, cond):
        print(("PASS" if cond else "FAIL"), name)
        if not cond:
            failures.append(name)

    # 1. Enumeration at totals (10, 8)
    splits = [(a1, 10 - a1, b1, 8 - b1) for a1 in range(11) for b1 in range(9)]
    check("enumeration count at totals (10,8) is 99", len(splits) == 99)
    values = sorted({demand(s) for s in splits})
    check("demand attains every integer in [-8,10]",
          values == list(range(-8, 11)))

    # 2. Witness pair
    x, y, z = (6, 4, 3, 5), (4, 6, 5, 3), (5, 5, 3, 5)
    check("p(x) = p(y) = (10, 8, +2)",
          report(x) == report(y) == (10, 8, 2))
    check("d(x) = +3 and d(y) = -1", demand(x) == 3 and demand(y) == -1)

    # 3. One bit separates this pair
    check("the bit d > 0 separates x and y", demand(x) > 0 >= demand(y))
    check("sign separates the pair: +1 vs -1",
          sign(demand(x)) == 1 and sign(demand(y)) == -1)

    # 4. The report and a Boolean supplement cannot recover three demands
    check("z shares report and sign with x but d(z)=+2 != +3",
          report(z) == report(x) and sign(demand(z)) == sign(demand(x))
          and demand(z) == 2 and demand(z) != demand(x))
    demands = [demand(s) for s in (x, y, z)]
    check("every Boolean assignment to x, y, z loses a distinct demand",
          report(x) == report(y) == report(z) and len(set(demands)) == 3
          and all(len(set(zip(bits, demands))) > len(set(bits))
                  for bits in product((False, True), repeat=len(demands))))

    # 5. Function-of checks over the enumerated class
    by_report = {}
    for s in splits:
        by_report.setdefault(report(s), set()).add(demand(s))
    check("projecting the refined report recovers d for each enumerated split",
          all(refined(s)[1] == demand(s) for s in splits))
    check("d is not a function of p: report (10,8,+2) carries all 19 values",
          by_report[(10, 8, 2)] == set(range(-8, 11)))

    # 6. Negative control: equal-split restriction a2=a1, b2=b1
    members = 0
    violations = 0
    for tot_a in range(21):
        for tot_b in range(21):
            for a1 in range(tot_a + 1):
                for b1 in range(tot_b + 1):
                    s = (a1, tot_a - a1, b1, tot_b - b1)
                    if s[1] == s[0] and s[3] == s[2]:
                        members += 1
                        if 2 * demand(s) != tot_a - tot_b:
                            violations += 1
    check("equal-split restriction: 2*d = A - B for all 121 members "
          "(totals <= 20)", members == 121 and violations == 0)
    restricted = [s for s in splits if s[1] == s[0] and s[3] == s[2]]
    check("restricted class at totals (10,8) is exactly [(5,5,4,4)], d=+1",
          restricted == [(5, 5, 4, 4)] and demand(restricted[0]) == 1)

    print()
    if failures:
        print("FAILED:", "; ".join(failures))
        return 1
    print("ALL CHECKS PASSED: 99 splits at totals (10,8); demand range "
          "[-8,10] fully attained; pair obstructed; one bit separates the "
          "pair and fails on the class; equal-split control determines d.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""Exact checks (sympy): the ordering obstruction, its universal repair, transport between
presentations, and the one-space-dimension case where a number is forced."""
import sympy as sp, sys
from fractions import Fraction as F
x = X = sp.symbols('x y z'); res = []
def check(n, ok): res.append(bool(ok)); print(('PASS ' if ok else 'FAIL ')+n, flush=True)
S = lambda e: sp.cancel(sp.together(e))
def data(V):
    """V: rows are vector fields v_a (constraints p.v_a). Returns f[a][b][c], div, trace t."""
    n = V.rows; act = lambda a, g: sum(V[a, i]*sp.diff(g, x[i]) for i in range(n))
    Vi = V.inv(); f = [[None]*n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            br = sp.Matrix([[S(act(a, V[b, i])-act(b, V[a, i])) for i in range(n)]])
            f[a][b] = [S(e) for e in br*Vi]
    dv = [S(sum(sp.diff(V[a, i], x[i]) for i in range(n))) for a in range(n)]
    t = [S(sum(f[a][c][c] for c in range(n))) for a in range(n)]
    return n, act, f, dv, t
def curv(D, beta):                       # [v_a+beta_a, v_b+beta_b] - f (v+beta)
    n, act, f, _, _ = D
    return [S(act(a, beta[b])-act(b, beta[a])-sum(f[a][b][c]*beta[c] for c in range(n))) for a in range(n) for b in range(a)]
h = sp.Rational(1, 2)
xx, y, z = X
# the counterexample
x = (xx, y); u = 1+xx*y
D = data(sp.Matrix([[1, 0], [0, u]])); n, act, f, dv, t = D
check('counterexample: symmetric ordering leaves a nonzero scalar 1/(2(1+xy))', S(curv(D, [h*e for e in dv])[0]+h/u) == 0 or S(curv(D, [h*e for e in dv])[0]-h/u) == 0)
beta = [S(h*(p+q)) for p, q in zip(dv, t)]
check('counterexample: adding half the trace of the structure functions closes it', all(e == 0 for e in curv(D, beta)))
psi = 1/sp.sqrt(u)
check('counterexample: repaired constraints have the common solution (1+xy)^(-1/2)', all(sp.simplify(act(a, psi)+beta[a]*psi) == 0 for a in range(2)))
# a 3-dimensional presentation with all structure functions switched on
x = X
V = sp.Matrix([[1, y*z, 0], [0, 1+xx*z, xx], [y, 0, 1+xx*y]]); D = data(V); n, act, f, dv, t = D
raw = curv(D, [h*e for e in dv]); beta = [S(h*(p+q)) for p, q in zip(dv, t)]
O = [S(sum(act(c, f[a][b][c]) for c in range(n))) for a in range(n) for b in range(a)]
check('3 constraints: symmetric ordering fails by half of sum_c v_c(f_ab^c)', any(raw) and all(S(r-h*o) == 0 for r, o in zip(raw, O)))
check('3 constraints: the same trace term repairs all of them', all(e == 0 for e in curv(D, beta)))
dt = V.det()
check('3 constraints: transported solution is det^(-1/2) (flat presentation has solution 1)', all(S(-h*act(a, dt)/dt+beta[a]) == 0 for a in range(n)))
# rank criterion counterexample
R = sp.Matrix([[1, 1, -2]])
check('exchange record (1,1,-2) allows strengths (1,3,2): rank 1, not 2', R*sp.Matrix([1, 3, 2]) == sp.zeros(1, 1) and R.rank() == 1)
# circle: p + hbar*theta is proper and torsion-free for every theta, but has periodic states only for integer theta
th = sp.symbols('theta', real=True); sol = sp.exp(-sp.I*th*xx)
per = lambda v: sp.simplify((sol.subs(xx, 2*sp.pi)/sol.subs(xx, 0)).subs(th, v)) == 1
check('circle: theta=2 has a periodic state, theta=1/2 has none', per(2) and not per(h))
# one space dimension: L_m. matter central term from D free fields; ghost term = trace of [ad_m, ad_-m] across a cut
matter = lambda m: sum(F(k*(m-k), 2) for k in range(1, m))
def ghost(m): return sum(-F((2*m+n)*(m-n)) for n in range(1-m, 1))
check('one free field gives (m^3-m)/12', all(matter(m) == F(m**3-m, 12) for m in range(1, 12)))
Ds, a = sp.symbols('D a')
eqs = [sp.Rational(matter(m).numerator, matter(m).denominator)*Ds+int(ghost(m))+2*a*m for m in range(1, 9)]
s = sp.solve(eqs, [Ds, a], dict=True); print('   solution', s)
check('cancelling the adjoint trace term for every m forces D = 26', len(s) == 1 and s[0][Ds] == 26)
print(f'{sum(res)}/{len(res)}'); sys.exit(not all(res))
