import sympy as sp
import itertools

def check(cond, msg):
    """Executable failure condition that remains active even under python -O."""
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")

def compute_T_U_W(V, coords, max_r):
    Q = sum(sp.diff(V, c, 2) for c in coords)
    T, U, W = {}, {}, {}
    for r in range(max_r + 1):
        tr = ur = wr = sp.Integer(0)
        for tup in itertools.product(coords, repeat=r):
            dv, dq = V, Q
            for c in tup:
                dv = sp.diff(dv, c)
                dq = sp.diff(dq, c)
            tr += dv * dq
            ur += dv * dv
            wr += dq * dq
        T[r], U[r], W[r] = sp.expand(tr), sp.expand(ur), sp.expand(wr)
    return Q, T, U, W

def lap(expr, coords):
    return sp.expand(sum(sp.diff(expr, c, 2) for c in coords))

# 1. TASK A: Recurrence identities, closed form (k=0..3), and 4 negative controls
x, y, z = sp.symbols('x y z', real=True)
a, b, c = sp.symbols('a b c', real=True)

V_bih2 = ((x**2 + y**2)*(x**4 - 6*x**2*y**2 + y**4 + 2*(x**3 - 3*x*y**2)
          - 3*(x**2 - y**2) + 5*x) + (x**5 - 10*x**3*y**2 + 5*x*y**4) + 7*(x**3 - 3*x*y**2))
Q2, T2, U2, W2 = compute_T_U_W(V_bih2, [x, y], 6)
check(lap(Q2, [x, y]) == 0, "V_bih2 must be biharmonic")

for r in range(5):
    check(lap(T2[r], [x, y]) == sp.expand(2*T2[r+1] + W2[r]), f"Delta T_{r}")
    check(lap(U2[r], [x, y]) == sp.expand(2*U2[r+1] + 2*T2[r]), f"Delta U_{r}")
    check(lap(W2[r], [x, y]) == sp.expand(2*W2[r+1]), f"Delta W_{r}")

cur = sp.expand(a*T2[2] + b*U2[3] + c*W2[1])
for k_val in range(4):
    rhs = sp.expand((a + b*k_val)*T2[k_val + 2] + b*U2[k_val + 3]
                    + (c + sp.Rational(1, 2)*a*k_val + sp.Rational(1, 2)*b*sp.binomial(k_val, 2))*W2[k_val + 1])
    check(sp.expand(cur * sp.Rational(1, 2**k_val) - rhs) == 0, f"Closed form k={k_val}")
    if k_val < 3:
        cur = lap(cur, [x, y])

for k_val, exp_t in enumerate([(24, 6, 17), (30, 6, 29), (36, 6, 44), (42, 6, 62)]):
    check((24 + 6*k_val, 6, 17 + 12*k_val + 3*sp.binomial(k_val, 2)) == exp_t, f"Audit k={k_val}")

H4_3d = (x**2 - y**2)*(6*z**2 - x**2 - y**2)
V_bih3 = sp.expand((x**2 + y**2 + z**2)*(2*z**3 - 3*z*(x**2 + y**2)) + H4_3d)
Q3, T3, U3, W3 = compute_T_U_W(V_bih3, [x, y, z], 5)
check(lap(Q3, [x, y, z]) == 0, "V_bih3 biharmonic")
cur3 = sp.expand(24*T3[2] + 6*U3[3] + 17*W3[1])
for k_val in range(3):
    rhs3 = sp.expand((24 + 6*k_val)*T3[k_val+2] + 6*U3[k_val+3]
                     + (17 + 12*k_val + 3*sp.binomial(k_val, 2))*W3[k_val+1])
    check(sp.expand(cur3 * sp.Rational(1, 2**k_val) - rhs3) == 0, f"d=3 closed form k={k_val}")
    if k_val < 2:
        cur3 = lap(cur3, [x, y, z])

# Negative controls: non-biharmonic, Lorentzian, curved S^2, noncommuting Heisenberg
_, Tnb6, _, Wnb6 = compute_T_U_W(x**6, [x, y], 3)
check(sp.expand(lap(Tnb6[2], [x, y]) - (2*Tnb6[3] + Wnb6[2])) != 0, "Non-biharmonic x^6")

t = sp.Symbol('t', real=True)
V_lor = (t + x)**4
check(sp.expand(-sp.diff(V_lor, t, 2) + sp.diff(V_lor, x, 2)) == 0, "Lorentzian harmonic")
eta = [-1, 1]
U3_lor = sum((eta[i]*eta[j]*eta[k])*sp.diff(V_lor, [t,x][i], [t,x][j], [t,x][k])**2
             for i in range(2) for j in range(2) for k in range(2))
check(sp.expand(U3_lor) == 0 and sp.diff(V_lor, x, 4) == 24, "Lorentzian null witness")

th = sp.Symbol('th', positive=True)
Q_s2 = sp.log(sp.tan(th/2))
Qp, Qpp = sp.simplify(sp.diff(Q_s2, th)), sp.simplify(sp.diff(Q_s2, th, 2))
check(sp.simplify(Qpp + sp.cot(th)*Qp) == 0, "S^2 harmonic")
W1_s2, W2_s2 = sp.simplify(Qp**2), sp.simplify(Qpp**2 + (sp.cot(th)*Qp)**2)
lap_W1_s2 = sp.simplify(sp.diff(W1_s2, th, 2) + sp.cot(th)*sp.diff(W1_s2, th))
check(sp.simplify(lap_W1_s2 - 2*W2_s2 - 2*W1_s2) == 0, "S^2 Bochner gap = +2 W_1")

X_op = lambda f: sp.diff(f, x)
Y_op = lambda f: sp.diff(f, y) + x*sp.diff(f, z)
L_heis = lambda f: sp.expand(X_op(X_op(f)) + Y_op(Y_op(f)))
Q_heis = z**2 - x**4 / 6
check(L_heis(Q_heis) == 0, "Heisenberg harmonic")
W1_h = sp.expand(X_op(Q_heis)**2 + Y_op(Q_heis)**2)
W2_h = sp.expand(X_op(X_op(Q_heis))**2 + X_op(Y_op(Q_heis))**2
                 + Y_op(X_op(Q_heis))**2 + Y_op(Y_op(Q_heis))**2)
check(sp.expand(L_heis(W1_h) - 2*W2_h - sp.Rational(16, 3)*x**4) == 0, "Heisenberg gap")

# 2. TASK B: Sharpness, deg-Q bound, circle witness, ball-integration identity
V_sharp = (x**4 - y**4) - 10*(x**2 - y**2)
Qs, Ts, Us, Ws = compute_T_U_W(V_sharp, [x, y], 4)
R_sharp = sp.expand(24*Ts[2] + 6*Us[3] + 17*Ws[1])
check(lap(Qs, [x, y]) == 0 and R_sharp.subs({x: 0, y: 0}) < 0 and lap(R_sharp, [x, y]) > 0, "Sharpness k=M-1")

V_degQ = (x**4 - 6*x**2*y**2 + y**4) + x*(x**2 + y**2)
QdQ, TdQ, UdQ, WdQ = compute_T_U_W(V_degQ, [x, y], 3)
check(TdQ[2] == 0 and sp.expand(24*TdQ[2] + 6*UdQ[3] + 17*WdQ[1]).subs({x: 0, y: 0}) > 0, "deg Q=1 -> k=0")

V_circ = (x**4 - y**4) - sp.Rational(35, 4)*(x**2 - y**2)
Qc, Tc, Uc, Wc = compute_T_U_W(V_circ, [x, y], 3)
check(sp.expand(24*Tc[2] + 6*Uc[3] + 17*Wc[1] - 20160*(x**2 + y**2 - 1)) == 0, "Unit circle zero set")

r_s, phi_s = sp.symbols('r_s phi_s', real=True, positive=True)
Q4_2, T4_2, _, _ = compute_T_U_W(x**4 - y**4, [x, y], 2)
int_l2 = sp.integrate(sp.integrate(T4_2[2].subs({x: r_s*sp.cos(phi_s), y: r_s*sp.sin(phi_s)})*r_s, (r_s, 0, 1)), (phi_s, 0, 2*sp.pi))
int_q2 = sp.integrate(sp.integrate((Q4_2**2).subs({x: r_s*sp.cos(phi_s), y: r_s*sp.sin(phi_s)})*r_s, (r_s, 0, 1)), (phi_s, 0, 2*sp.pi))
check(int_l2 == 6 * int_q2, "Ball identity d=2, N=4")

P4_3 = sp.expand((x**2 + y**2 + z**2)*(2*z**2 - x**2 - y**2))
Q4_3, T4_3, _, _ = compute_T_U_W(P4_3, [x, y, z], 2)
subs_sph = {x: r_s*sp.sin(th)*sp.cos(phi_s), y: r_s*sp.sin(th)*sp.sin(phi_s), z: r_s*sp.cos(th)}
int_l3 = sp.integrate(sp.integrate(sp.integrate(T4_3[2].subs(subs_sph)*r_s**2*sp.sin(th), (r_s, 0, 1)), (th, 0, sp.pi)), (phi_s, 0, 2*sp.pi))
int_q3 = sp.integrate(sp.integrate(sp.integrate((Q4_3**2).subs(subs_sph)*r_s**2*sp.sin(th), (r_s, 0, 1)), (th, 0, sp.pi)), (phi_s, 0, 2*sp.pi))
check(int_l3 == 7 * int_q3, "Ball identity d=3, N=4")

# 3. TASK D: Parametric boundary counterexamples & exhaustion-failure witness
def check_R_abc_zero(V, coords, av, bv, cv, msg):
    Qv, Tv, Uv, Wv = compute_T_U_W(V, coords, 3)
    check(lap(Qv, coords) == 0 and sp.expand(av*Tv[2] + bv*Uv[3] + cv*Wv[1]) == 0 and Uv[3] != 0, msg)

check_R_abc_zero(x**3 - 3*x*y**2, [x, y], a, 0, c, "b=0")
check_R_abc_zero((x**2 + y**2)*x, [x, y], a, 1, sp.Rational(-3, 4), "d=2 c=-3/4")
check_R_abc_zero((x**2 + y**2 + z**2)*x, [x, y, z], a, 1, sp.Rational(-3, 5), "d=3 c=-3/5")
check_R_abc_zero((x**2 + y**2)*x + sp.Rational(1, 3)*(x**3 - 3*x*y**2), [x, y], a, 1, -1, "d=2 c=-1")
check_R_abc_zero(x**4 - y**4, [x, y], -2, 1, 0, "E(2,1)=0")
check_R_abc_zero((x**4 - y**4) + sp.Rational(1, 4)*(x**4 - 6*x**2*y**2 + y**4), [x, y], -2, 1, sp.Rational(-1, 4), "a=-2, c=-1/4")
_, T_ex, U_ex, W_ex = compute_T_U_W(x**4 - y**4, [x, y], 3)
R_fail = sp.expand(sp.Rational(-5, 2)*T_ex[2] + U_ex[3] + sp.Rational(1, 8)*W_ex[1])
check(sp.expand(R_fail + 72*(x**2 + y**2)) == 0 and lap(R_fail, [x, y]) == -288, "Exhaustion fails at (-5/2,1,1/8)")

# 4. TASK E: Finite-dimensional PSD-cone matrix exhaustion
S_mat = sp.Matrix([[0,1,0,0],[0,0,1,0],[0,0,0,1],[0,0,0,0]])
N0 = sp.Matrix([[0,0,1,0],[0,0,2,0],[0,0,-1,0],[0,0,0,0]])
M0 = sp.Matrix([[1,2,3,4],[0,-1,2,1],[3,0,1,-2],[1,1,0,1]])
check(N0 * S_mat != sp.zeros(4, 4) and N0 * S_mat**2 == sp.zeros(4, 4), "N0 nilpotent order 2")
M_seq = [M0 * S_mat**r - r * N0 * S_mat**r for r in range(4)]
N_seq = [N0 * S_mat**r for r in range(4)]
U_m = [M_seq[r].T * M_seq[r] for r in range(4)]
T_m = [M_seq[r].T * N_seq[r] + N_seq[r].T * M_seq[r] for r in range(4)]
W_m = [N_seq[r].T * N_seq[r] for r in range(4)]
L_m = lambda X: S_mat.T * X * S_mat
for r in range(3):
    check(L_m(U_m[r]) == U_m[r+1] + T_m[r+1] + W_m[r+1], f"L(U_{r})")
    check(L_m(T_m[r]) == T_m[r+1] + 2*W_m[r+1], f"L(T_{r})")
    check(L_m(W_m[r]) == W_m[r+1], f"L(W_{r})")
R_mat = 10*T_m[0] + U_m[0] + W_m[0]
check(T_m[2] == sp.zeros(4, 4) and L_m(L_m(R_mat)) == U_m[2] and U_m[2] != sp.zeros(4, 4), "PSD exhaustion")
check(any((sp.Matrix([0,1,v2,v3]).T * R_mat * sp.Matrix([0,1,v2,v3]))[0] < 0
          for v2 in range(-5, 6) for v3 in range(-5, 6)), "R_mat indefinite")

# 5. TASK G & H: V_G1 in Q[s]/(s^2-6), cylindrical d=3, M_5 congruence, Goursat, Family 2
s = sp.Symbol('s')
def mod_s(expr, s_sq):
    num, den = sp.fraction(sp.together(expr))
    return sp.rem(sp.Poly(sp.expand(num), s), sp.Poly(s**2 - s_sq, s)).as_expr()

def eval_R_alg(V_expr, coords, s_sq, av=24, bv=6, cv=17):
    Q_e = sp.together(sum(sp.diff(V_expr, ci, 2) for ci in coords))
    t2 = sum(sp.diff(V_expr, c1, c2)*sp.diff(Q_e, c1, c2) for c1 in coords for c2 in coords)
    u3 = sum(sp.diff(V_expr, c1, c2, c3)**2 for c1 in coords for c2 in coords for c3 in coords)
    w1 = sum(sp.diff(Q_e, c1)**2 for c1 in coords)
    return Q_e, t2, mod_s(u3, s_sq), mod_s(av*t2 + bv*u3 + cv*w1, s_sq)

V_G1 = ((6 - s)*x**4 - 36*x**2*y**2 + (6 + s)*y**4) / (x**2 + y**2)**3
Q_g1, T2_g1, U3_g1, R_g1 = eval_R_alg(V_G1, [x, y], 6)
check(mod_s(sum(sp.diff(Q_g1, ci, 2) for ci in (x, y)), 6) == 0, "V_G1 biharmonic")
check(R_g1 == 0 and U3_g1 != 0, "V_G1: R=0, D^3 V != 0")
check(sp.simplify(T2_g1.subs({x: 1, y: 0, s: sp.sqrt(6)})) < 0, "T_2[V_G1](1,0) < 0")
T3_g1 = sum(sp.diff(V_G1, c1, c2, c3).subs({x: 1, y: 0})*sp.diff(Q_g1, c1, c2, c3).subs({x: 1, y: 0})
            for c1 in (x, y) for c2 in (x, y) for c3 in (x, y))
check(sp.simplify(T3_g1.subs(s, sp.sqrt(6))) < 0, "T_3[V_G1](1,0) < 0")

V_cyl = V_G1 + 5*z**2 + 3*z - 2
Q_cyl, _, U3_cyl, R_cyl = eval_R_alg(V_cyl, [x, y, z], 6)
check(mod_s(sum(sp.diff(Q_cyl, ci, 2) for ci in (x, y, z)), 6) == 0 and R_cyl == 0 and U3_cyl != 0, "d=3 cylindrical")

M5 = sp.Matrix([[172,48,0,0,0],[48,12,0,0,0],[0,0,0,0,12],[0,0,0,12,0],[0,0,12,0,0]])
P_c = sp.Matrix([[1,0,0,0,0],[sp.Rational(12,43),1,0,0,0],[0,0,1,0,1],[0,0,0,1,0],[0,0,1,0,-1]])
D_c = sp.diag(172, sp.Rational(-60, 43), 6, 12, -6)
check(P_c * D_c * P_c.T == M5 and P_c.det() != 0, "M_5 congruence")
check((sum(1 for i in range(5) if D_c[i,i] > 0), sum(1 for i in range(5) if D_c[i,i] < 0)) == (3, 2), "Signature (3,2)")

zc, zb, z_s = x + sp.I*y, x - sp.I*y, sp.Symbol('z_s')
f_s = z_s**4 + (2 + 3*sp.I)*z_s**3 - sp.I*z_s**2
g_s = (1 - sp.I)*z_s**5 + 4*z_s**3 + (5 + sp.I)*z_s**2
V_gt = sp.expand(sp.re(zb*f_s.subs(z_s, zc) + g_s.subs(z_s, zc)))
_, _, _, R_gt = eval_R_alg(V_gt, [x, y], 1)
u_v = sp.Matrix([sp.diff(f_s, z_s, 2), z_s*sp.diff(f_s, z_s, 3), sp.diff(f_s, z_s, 3),
                 sp.diff(g_s, z_s, 3), 4*sp.diff(g_s, z_s, 2) + z_s*sp.diff(g_s, z_s, 3)]).subs(z_s, zc)
check(sp.expand(R_gt - 2*(u_v.H * M5 * u_v)[0]) == 0, "R = 2 u^H M_5 u")

k_f2 = -2 + sp.sqrt(15)/3
z_sym, zb_sym = sp.symbols('z_sym zb_sym')
u_f2 = sp.Matrix([k_f2*(k_f2-1)*z_sym**(k_f2-2), k_f2*(k_f2-1)*(k_f2-2)*z_sym**(k_f2-2),
                  k_f2*(k_f2-1)*(k_f2-2)*z_sym**(k_f2-3), 0, 0])
u_f2H = sp.Matrix([[k_f2*(k_f2-1)*zb_sym**(k_f2-2), k_f2*(k_f2-1)*(k_f2-2)*zb_sym**(k_f2-2),
                    k_f2*(k_f2-1)*(k_f2-2)*zb_sym**(k_f2-3), 0, 0]])
check(sp.simplify((u_f2H * M5 * u_f2)[0]) == 0, "Family 2 real root")

# 6. TASK I: Polarization counterexample
s_p, t_p = sp.symbols('s_p t_p', real=True)
M_p = sp.diag(1, 1, -1)
u_p = lambda tau: sp.Matrix([1 - tau**2, 2*tau, 1 + tau**2])
check(sp.expand((u_p(t_p).T * M_p * u_p(t_p))[0]) == 0, "Polarization diagonal")
check(sp.expand((u_p(s_p).T * M_p * u_p(t_p))[0] + 2*(s_p - t_p)**2) == 0, "Polarization cross")

# 7. Mutation tests
_, _, _, R_m1 = eval_R_alg(V_G1, [x, y], 6, av=24, bv=6, cv=18)
check(R_m1 != 0, "Mutation 1 (c: 17->18) caught")
_, _, _, R_m2 = eval_R_alg(V_G1, [x, y], 5)
check(R_m2 != 0, "Mutation 2 (sqrt 6 -> sqrt 5) caught")
cur_m = lap(sp.expand(24*T2[2] + 6*U2[3] + 17*W2[1]), [x, y])
check(sp.expand(cur_m * sp.Rational(1, 2) - (30*T2[3] + 6*U2[4] + 28*W2[2])) != 0, "Mutation 3 (12k->11k) caught")
print("ALL CHECKS PASSED WITH EXACT ARITHMETIC.")
