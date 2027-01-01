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
