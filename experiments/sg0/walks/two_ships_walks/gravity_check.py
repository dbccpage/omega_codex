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
