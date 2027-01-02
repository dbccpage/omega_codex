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
