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
