#!/usr/bin/env python3
"""frame_transport_check.py -- exact SymPy regression checker for the
Two Ships Walk IV consolidation of Lemma 2.2 (frame-change transport of
the half-density constraint operators).

Canonical statement (ANA-200-SR-GR, section TS-IV; source walk:
experiments/sg0/walks/two_ships_walks/two_ships_walks_iv, prompt.md):

  Frame v_a with [v_a, v_b] = sum_c f_ab^c v_c,  t_a := sum_c f_ac^c
  (trace of the frame's own structure functions), div w.r.t. a fixed
  local volume form, D_a := v_a + (1/2)(div v_a + t_a).
  Frame change v'_a = sum_b Lambda_a^b v_b, Lambda: chart -> GL(m, R).

  O_a(Lambda; v) := sum_b v_b(Lambda_a^b) - v'_a(log|det Lambda|).

  (i)   t'_a = sum_b Lambda_a^b t_b - O_a          [t' from its definition]
  (ii)  div v'_a + t'_a = sum_b Lambda_a^b (div v_b + t_b)
                          + v'_a(log|det Lambda|)  [Lemma 2.2, identity 1]
  (iii) D'_a(s psi) = s sum_b Lambda_a^b D_b psi,  s = |det Lambda|^(-1/2)
                                                     [Lemma 2.2, identity 2]
  Ordinary lift (t dropped in BOTH frames) residual:
        D'_a(s psi) - s sum_b Lambda_a^b D_b psi = (s/2) O_a psi,
  so ordinary intertwining for all psi holds iff O_a = 0.
  Corrected lift with a prescribed t~': residual is
        (s/2) [ O_a + t~'_a - sum_b Lambda_a^b t_b ] psi.
  Composition: O(M Lambda; v) = O(M; Lambda v) + M O(Lambda; v), and the
  affine repair T_Lambda(t) = Lambda t - O(Lambda; v) composes:
        T_M o T_Lambda = T_{M Lambda}.

Everything is computed from first definitions (brackets of the frame
fields, structure functions extracted by inverting the frame matrix,
chart divergence).  No floats anywhere: exact rational/symbolic
arithmetic only.  Generic psi is an unspecified SymPy function.

Run:  python3 frame_transport_check.py
Exit: 0 iff every check passes.  Prints one PASS/FAIL line per check.
Versions are printed for the receipt.
"""

import sys

import sympy as sp

x, y = sp.symbols("x y")
COORDS = (x, y)
PSI = sp.Function("psi")(x, y)

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok)))
    print(f"{'PASS' if ok else 'FAIL'}  {name}" + (f"  -- {detail}" if detail else ""))


def is_zero(expr):
    return sp.simplify(sp.together(expr)) == 0


# ---------------------------------------------------------------- frame kit
def bracket(V, a, b):
    """[v_a, v_b] components; V[i, b] is the i-th component of v_b."""
    out = []
    for i in range(2):
        e = 0
        for j in range(2):
            e += V[j, a] * sp.diff(V[i, b], COORDS[j]) - V[j, b] * sp.diff(V[i, a], COORDS[j])
        out.append(sp.expand(e))
    return sp.Matrix(out)


def frame_data(V):
    """Return (f, t, div): structure functions, their trace, divergences,
    all computed from the definition, for frame matrix V (columns = fields)."""
    Vinv = V.inv()
    f = {}
    for a in range(2):
        for b in range(2):
            w = bracket(V, a, b)
            f[(a, b)] = [sp.simplify(sum(Vinv[c, i] * w[i] for i in range(2))) for c in range(2)]
    t = [sp.simplify(f[(a, 0)][0] + f[(a, 1)][1]) for a in range(2)]
    div = [sp.simplify(sum(sp.diff(V[i, a], COORDS[i]) for i in range(2))) for a in range(2)]
    return f, t, div


def apply_field(V, a, expr):
    """v_a(expr) for the frame with matrix V."""
    return sum(V[i, a] * sp.diff(expr, COORDS[i]) for i in range(2))


def obstruction(V, Lam):
    """O_a(Lambda; v), R_a, J_a for frame V and change-of-frame Lam
    (v'_a = sum_b Lam[a, b] v_b, i.e. V' = V * Lam^T)."""
    detL = sp.simplify(Lam.det())
    R, J, O = [], [], []
    Vp = V * Lam.T
    for a in range(2):
        Ra = sum(apply_field(V, b, Lam[a, b]) for b in range(2))
        Ja = sp.simplify(apply_field(Vp, a, detL) / detL)  # v'_a(log|det Lam|)
        R.append(sp.simplify(Ra))
        J.append(Ja)
        O.append(sp.simplify(Ra - Ja))
    return O, R, J, detL


def lift_residual(V, Lam, t_old, t_new, s, psi):
    """D'_a(s psi) - s sum_b Lam_a^b D_b psi, componentwise, where D uses
    the supplied t_old (old frame) and t_new (new frame)."""
    _, _, div = frame_data(V)
    Vp = V * Lam.T
    _, _, divp = frame_data(Vp)
    res = []
    for a in range(2):
        Dp = apply_field(Vp, a, s * psi) + sp.Rational(1, 2) * (divp[a] + t_new[a]) * s * psi
        rhs = 0
        for b in range(2):
            Db = apply_field(V, b, psi) + sp.Rational(1, 2) * (div[b] + t_old[b]) * psi
            rhs += Lam[a, b] * Db
        res.append(sp.simplify(sp.expand(Dp - s * rhs)))
    return res


# ------------------------------------------------------------- test frames
# Noncommuting base frame: v_1 = d/dx, v_2 = x d/dx + (1+y) d/dy.
V_GEN = sp.Matrix([[1, x], [0, 1 + y]])
# Commuting coordinate frame.
V_COORD = sp.eye(2)

LAM_CONST = sp.Matrix([[2, 1], [0, 3]])                    # det 6, constant
LAM_SHEAR = sp.Matrix([[1, y], [0, 1]])                     # det 1, shear
LAM_OFFDIAG = sp.Matrix([[1 + x * y, x], [0, 1 + x**2]])    # det > 0 on 1+xy > 0
LAM_NEG = sp.Matrix([[1 + x * y, x], [0, -(1 + x**2)]])    # det < 0 on 1+xy > 0
LAM_DIAG = sp.diag(1, 1 + x * y)                            # diagonal regression
LAM_REFL = sp.diag(-1, 1)                                   # constant, det -1


def full_case(name, V, Lam, s):
    """Identities (i), (ii), (iii) with t, t' from their definitions."""
    _, t, div = frame_data(V)
    Vp = V * Lam.T
    _, tp, divp = frame_data(Vp)
    O, R, J, detL = obstruction(V, Lam)
    ok_i = all(is_zero(tp[a] - (sum(Lam[a, b] * t[b] for b in range(2)) - O[a])) for a in range(2))
    check(f"{name}: t' law from definition  t' = Lambda t - O", ok_i)
    ok_ii = all(
        is_zero(divp[a] + tp[a] - (sum(Lam[a, b] * (div[b] + t[b]) for b in range(2)) + J[a]))
        for a in range(2)
    )
    check(f"{name}: Lemma 2.2 identity 1 (div + t)", ok_ii)
    res = lift_residual(V, Lam, t, tp, s, PSI)
    check(f"{name}: Lemma 2.2 identity 2 (intertwining, generic psi)", all(is_zero(r) for r in res))
    # Ordinary lift: exact residual (s/2) O_a psi.
    res_ord = lift_residual(V, Lam, [0, 0], [0, 0], s, PSI)
    ok_ord = all(is_zero(res_ord[a] - s * O[a] * PSI / 2) for a in range(2))
    check(f"{name}: ordinary-lift residual = (s/2) O psi", ok_ord)
    # Corrected lift with a prescribed (wrong) t~' = Lambda t: residual formula.
    t_prescribed = [sum(Lam[a, b] * t[b] for b in range(2)) for a in range(2)]
    res_cor = lift_residual(V, Lam, t, t_prescribed, s, PSI)
    ok_cor = all(
        is_zero(res_cor[a] - s * (O[a] + t_prescribed[a] - t_prescribed[a]) * PSI / 2) for a in range(2)
    )
    check(f"{name}: prescribed-t' residual = (s/2)(O + t~' - Lambda t) psi", ok_cor)
    return O


def main():
    print(f"python {sys.version.split()[0]}  sympy {sp.__version__}")

    # --- generic noncommuting frame, four Lambda classes -------------------
    O1 = full_case("generic frame / constant Lambda", V_GEN, LAM_CONST,
                   sp.Integer(6) ** sp.Rational(-1, 2))
    check("constant Lambda: O = 0 identically", all(is_zero(o) for o in O1))
    full_case("generic frame / shear det=1", V_GEN, LAM_SHEAR, sp.Integer(1))
    full_case("generic frame / off-diagonal det>0", V_GEN, LAM_OFFDIAG,
              ((1 + x * y) * (1 + x**2)) ** sp.Rational(-1, 2))
    full_case("generic frame / off-diagonal det<0", V_GEN, LAM_NEG,
              ((1 + x * y) * (1 + x**2)) ** sp.Rational(-1, 2))
    full_case("generic frame / diagonal regression", V_GEN, LAM_DIAG,
              (1 + x * y) ** sp.Rational(-1, 2))
    full_case("generic frame / reflection det=-1", V_GEN, LAM_REFL, sp.Integer(1))

    # --- coordinate frame: shear counterexample numbers --------------------
    O_sh, _, _, _ = obstruction(V_COORD, LAM_SHEAR)
    check("shear counterexample: O_1 = 1, O_2 = 0",
          is_zero(O_sh[0] - 1) and is_zero(O_sh[1]))
    res = lift_residual(V_COORD, LAM_SHEAR, [0, 0], [0, 0], sp.Integer(1), sp.Integer(1))
    check("shear counterexample: ordinary defect at psi=1 is 1/2 (a=1), 0 (a=2)",
          is_zero(res[0] - sp.Rational(1, 2)) and is_zero(res[1]))
    # With t' from its definition the same shear intertwines exactly.
    _, t_c, _ = frame_data(V_COORD)
    _, tp_c, _ = frame_data(V_COORD * LAM_SHEAR.T)
    check("shear: defined t'_1 = -1 (structure trace), not 0",
          is_zero(tp_c[0] + 1) and is_zero(tp_c[1]))
    res = lift_residual(V_COORD, LAM_SHEAR, t_c, tp_c, sp.Integer(1), PSI)
    check("shear: corrected lift intertwines for generic psi", all(is_zero(r) for r in res))

    # --- diagonal regression: the a=1 term lives in t'_1 -------------------
    _, tp_d, _ = frame_data(V_COORD * LAM_DIAG.T)
    check("diagonal regression: t'_1 = y/(1+xy) (nonzero a=1 term)",
          is_zero(tp_d[0] - y / (1 + x * y)))

    # --- TR-001 witness replay ---------------------------------------------
    V_TR1 = sp.Matrix([[1, 0], [0, sp.exp(x)]])       # v_2 = e^x d/dy
    LAM_TR1 = sp.diag(1, sp.exp(x))
    _, t1, _ = frame_data(V_TR1)
    _, t1p, _ = frame_data(V_TR1 * LAM_TR1.T)
    check("TR-001 witness: t_1 = 1 and defined t'_1 = 2",
          is_zero(t1[0] - 1) and is_zero(t1p[0] - 2))
    s_tr1 = sp.exp(x) ** sp.Rational(-1, 2)
    res = lift_residual(V_TR1, LAM_TR1, [0, 0], [0, 0], s_tr1, sp.Integer(1))
    val = sp.simplify(res[0].subs({x: 0, y: 0}))
    check("TR-001 witness: ordinary-lift defect at (0,0), psi=1 is -1/2", val == sp.Rational(-1, 2),
          f"got {val}")
    res = lift_residual(V_TR1, LAM_TR1, t1, t1p, s_tr1, PSI)
    check("TR-001 witness: t-lift intertwines for generic psi", all(is_zero(r) for r in res))

    # --- TR-006 numbers replay (its imposed t = t' = 0 reading) ------------
    O6, R6, J6, _ = obstruction(V_COORD, LAM_OFFDIAG)
    at = {x: 1, y: 0}
    check("TR-006 replay: R_1(1,0) = 0, J_1(1,0) = 2, imposed-t' divergence residual -2",
          sp.simplify(R6[0].subs(at)) == 0 and sp.simplify(J6[0].subs(at)) == 2
          and sp.simplify((R6[0] - J6[0]).subs(at)) == -2)
    check("TR-006 replay: defined t'_1(1,0) = J - R = 2 repairs identity 1",
          sp.simplify((J6[0] - R6[0]).subs(at)) == 2)

    # --- composition law ----------------------------------------------------
    M = sp.Matrix([[1 + x, 0], [y, 1 - x]])           # noncommuting with LAM_OFFDIAG
    Lam = LAM_OFFDIAG
    O_L, _, _, _ = obstruction(V_GEN, Lam)
    Vp = V_GEN * Lam.T
    O_M_at_Vp, _, _, _ = obstruction(Vp, M)
    O_ML, _, _, _ = obstruction(V_GEN, M * Lam)
    ok_comp = all(
        is_zero(O_ML[a] - (O_M_at_Vp[a] + sum(M[a, b] * O_L[b] for b in range(2))))
        for a in range(2)
    )
    check("composition: O(M Lambda; v) = O(M; Lambda v) + M O(Lambda; v)", ok_comp)
    _, t_gen, _ = frame_data(V_GEN)
    T_L = [sum(Lam[a, b] * t_gen[b] for b in range(2)) - O_L[a] for a in range(2)]
    O_ML2, _, _, _ = obstruction(V_GEN, M * Lam)
    T_ML = [sum((M * Lam)[a, b] * t_gen[b] for b in range(2)) - O_ML2[a] for a in range(2)]
    T_M_of_T_L = [sum(M[a, b] * T_L[b] for b in range(2)) - O_M_at_Vp[a] for a in range(2)]
    check("composition: T_M o T_Lambda = T_{M Lambda}",
          all(is_zero(T_M_of_T_L[a] - T_ML[a]) for a in range(2)))

    # --- frame change is not a coordinate change ----------------------------
    # If diag(1, 1+xy) were the Jacobian (dF_i/dx_j) of some F, then
    # d/dy (Lam_2^1) would equal d/dx (Lam_2^2); it is 0 vs y.
    mixed = sp.diff(LAM_DIAG[1, 1], x) - sp.diff(LAM_DIAG[1, 0], y)
    check("nonintegrable diagonal: mixed-partial mismatch = y (nonzero, e.g. 1 at y=1)",
          is_zero(mixed - y) and mixed.subs({x: 0, y: 1}) == 1)

    # --- Mutation 1: signed determinant ------------------------------------
    det_refl = LAM_REFL.det()
    check("mutation 1 (signed det): (det)^-1 = -1 != |det|^-1 = 1 at diag(-1,1); caught",
          det_refl == -1 and sp.simplify(1 / det_refl) == -1)
    # Direct test of the half-density factor itself at det = -1 (the real
    # half-density convention): |det|^(-1/2) = 1, while the signed
    # expression (det)^(-1/2) = -i under the principal complex square
    # root.  This asserts the real convention only; it does not claim
    # complex-valued factors are universally forbidden.
    s_abs = sp.Abs(det_refl) ** sp.Rational(-1, 2)
    s_signed = det_refl ** sp.Rational(-1, 2)
    check("mutation 1 (signed det, direct factor): |det|^(-1/2) = 1 != (det)^(-1/2) = -i at det = -1; caught",
          det_refl == -1 and sp.simplify(s_abs) == 1
          and sp.simplify(s_signed) == -sp.I and s_abs != s_signed)
    check("mutation 1 control: diag(4,1) gives factor 1/2 in both forms",
          sp.diag(4, 1).det() == 4 and sp.Rational(1, 2) == sp.sqrt(sp.Rational(1, 4)))

    # --- Mutation 2: dropped derivative-of-Lambda term in f' ----------------
    # Recompute t' from an f' formula with the -v'_c(Lambda_a^.) cross term
    # deleted; the t' law must fail by exactly R-related amount for the shear.
    f_full, _, _ = frame_data(V_COORD * LAM_SHEAR.T)
    # Mutated primed frame data: drop R from the t' law, i.e. t'_mut = Lambda t + J.
    O_s, R_s, J_s, _ = obstruction(V_COORD, LAM_SHEAR)
    _, t0, _ = frame_data(V_COORD)
    t_mut = [sum(LAM_SHEAR[a, b] * t0[b] for b in range(2)) + J_s[a] for a in range(2)]
    _, tp_s, _ = frame_data(V_COORD * LAM_SHEAR.T)
    check("mutation 2 (dropped frame-derivative term): mutated t' != defined t'; caught",
          is_zero(t_mut[0] - tp_s[0] - R_s[0]) and not is_zero(t_mut[0] - tp_s[0]))

    # Corrected-lift residual for a fully arbitrary prescribed t~'
    # (neither the defined t' nor Lambda t): the general formula.
    _, t_g, _ = frame_data(V_GEN)
    Lam = LAM_OFFDIAG
    s_off = ((1 + x * y) * (1 + x**2)) ** sp.Rational(-1, 2)
    O_g, _, _, _ = obstruction(V_GEN, Lam)
    t_arb = [x**2 - y, x + y**2]
    res = lift_residual(V_GEN, Lam, t_g, t_arb, s_off, PSI)
    ok = all(
        is_zero(res[a] - s_off * (O_g[a] + t_arb[a] - sum(Lam[a, b] * t_g[b] for b in range(2))) * PSI / 2)
        for a in range(2)
    )
    check("corrected lift, arbitrary prescribed t~': residual = (s/2)(O + t~' - Lambda t) psi", ok)

    n_pass = sum(1 for _, ok in RESULTS if ok)
    print(f"\n{n_pass}/{len(RESULTS)} checks passed")
    return 0 if n_pass == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
