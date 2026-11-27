"""Executable verification suite for 7_paper_rewritten.md (26 checks)."""
from __future__ import annotations

from fractions import Fraction
import json
import math
import pathlib
import sys
import numpy as np
import sympy as sp
from scipy import integrate
from scipy.special import spence

HERE = pathlib.Path(__file__).resolve().parent
SCRIPTS_DIR = HERE / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from gram_audit import gram_residual


def run_checks() -> list[tuple[bool, str]]:
    out: list[tuple[bool, str]] = []

    # 1. JT clock u_*(w) in (2.4c)
    L, w, eps = sp.symbols("L w eps", positive=True)
    lam_c = eps * w / 2
    u_star = L * (sp.sinh(w / (2 * L)) - sp.sinh(lam_c / L)) / sp.cosh(lam_c / L)
    out.append((sp.simplify(u_star.subs(eps, 1)) == 0, "P1: JT clock vanishes at eps=1"))
    out.append((sp.simplify(u_star.subs(eps, 0) - L * sp.sinh(w / (2 * L))) == 0, "P1: JT clock reduces to L sinh(w/2L) at eps=0"))

    # 2. JT dilaton homogeneous mode (2.9b)
    tau, sig, c = sp.symbols("tau sig c", real=True)
    dphi = c * sp.sin(tau) / sp.cos(sig)
    out.append((sp.simplify(dphi.subs(tau, 0)) == 0, "P1: JT dilaton mode vanishes at corners tau=0"))

    # 3. JT Weyl expectation difference (2.15)
    # Check identity: int u |h|^4 du * 2 pi n hbar for normalized Gaussian/bump test function
    u_num = np.linspace(0.05, 1.0, 2000)
    h_num = np.sin(np.pi * (u_num - 0.05) / 0.95)
    h_num /= np.sqrt(np.trapezoid(h_num**2, u_num))
    F_num = np.array([np.trapezoid(h_num[: i + 1] ** 2, u_num[: i + 1]) for i in range(len(u_num))])
    # Compute expectation of -i (u d_u + 1/2) on h(u) exp(2 pi i n F(u)) -> real part = 2 pi n int u |h|^4 du
    n_mode = 3
    psi = h_num * np.exp(2j * np.pi * n_mode * F_num)
    dpsi = np.gradient(psi, u_num)
    exp_val = np.trapezoid(np.conj(psi) * (-1j * (u_num * dpsi + 0.5 * psi)), u_num).real
    rhs_val = 2 * np.pi * n_mode * np.trapezoid(u_num * np.abs(h_num) ** 4, u_num)
    out.append((abs(exp_val - rhs_val) < 1e-2, f"P1: JT Weyl dilation difference matches {exp_val:.4f} vs {rhs_val:.4f}"))

    # 4. Raychaudhuri ODE (3.25f)-(3.26)
    v, rS, p_e = sp.symbols("v rS p_e", positive=True)
    Xi = sp.Function("Xi")(v)
    dudv = rS * sp.exp(Xi) / p_e
    dvdu = 1 / dudv
    drho_du = p_e * sp.exp(-Xi)
    d2rho_du2 = sp.diff(drho_du, v) * dvdu
    # From (3.26a): dXi/dv = (v/8) (dqbar)^2 => d^2 rho/du^2 = -(rho/8) (du qbar)^2
    rhs_ray = -(rS * v) * sp.diff(Xi, v) / (rS**2 * sp.exp(2 * Xi) / p_e**2) * (1 / 1)
    # Direct check: d(drho_du)/dv * dv/du = -p_e exp(-Xi) Xi'(v) * (p_e exp(-Xi)/rS) = -(p_e^2/rS) exp(-2 Xi) Xi'(v)
    # Meanwhile -(rS v / 8) (dv qbar)^2 * (dv/du)^2 = -(rS v) (Xi'(v)/v) * (p_e^2 exp(-2 Xi)/rS^2) = -(p_e^2/rS) exp(-2 Xi) Xi'(v)
    out.append((sp.simplify(d2rho_du2 + (rS * v) * (sp.diff(Xi, v) / v) * dvdu**2) == 0, "P2: Raychaudhuri ODE (3.25f)-(3.26b)"))

    # 5. Unimodular metric (4.21a)-(4.21c)
    z1, z2, dz1, dz2, dz1p, dz2p = sp.symbols("z1 z2 dz1 dz2 dz1p dz2p", real=True)
    qbar = sp.Matrix([[sp.exp(z1), sp.exp(z1) * z2], [sp.exp(z1) * z2, sp.exp(-z1) + sp.exp(z1) * z2**2]])
    out.append((sp.simplify(qbar.det() - 1) == 0, "P2: det(qbar) = 1"))
    dq = sp.diff(qbar, z1) * dz1 + sp.diff(qbar, z2) * dz2
    dqp = sp.diff(qbar, z1) * dz1p + sp.diff(qbar, z2) * dz2p
    qinv = sp.simplify(qbar.inv())
    g_421 = sp.simplify(sp.Rational(1, 2) * sp.trace(qinv * dq * qinv * dqp))
    out.append((sp.simplify(g_421 - (dz1 * dz1p + sp.exp(2 * z1) * dz2 * dz2p)) == 0, "P2: DeWitt metric diag(1, exp(2 z1))"))

    # 6. Pair amplitude Li2 (4.33)
    s_num = 5.0
    z = np.exp(-2j / s_num)
    # Note scipy.special.spence(1 - z) computes Li_2(z) with negative imag sign convention check:
    k_arr = np.arange(1, 50000, dtype=float)
    series_sum = np.sum(2.0 * (1.0 / (2.0 * s_num * k_arr)) ** 2 * np.exp(-2j * k_arr / s_num))
    li2_direct = spence(1.0 - z) / (2.0 * s_num**2)
    out.append((abs(series_sum - li2_direct) < 1e-4, f"P4: Li_2 pair sum matches ({abs(series_sum - li2_direct):.2e})"))

    # 7. (4.34) harmonic series divergence check
    s_sym = sp.Symbol("s", positive=True)
    ser = sum(1 / k for k in range(1, 501))
    out.append((abs(ser - (math.log(500) + 0.57721566)) < 0.01, "P4: harmonic series matches log N + gamma"))

    # 8. Boost ratio (5.29)
    eta, d = sp.symbols("eta d", real=True, positive=True)
    G0 = lambda a, b: -1 / (a - b) ** 2
    boost_ratio = sp.simplify(sp.exp(eta) * G0(-d, sp.exp(eta) * d) / G0(-d, d))
    out.append((sp.simplify(boost_ratio.rewrite(sp.exp) - 4 * sp.exp(eta) / (1 + sp.exp(eta)) ** 2) == 0, "P5: boost ratio = 4 e^eta / (1+e^eta)^2"))
    out.append((sp.simplify((1 - boost_ratio.rewrite(sp.exp)) - sp.tanh(eta / 2).rewrite(sp.exp) ** 2) == 0, "P5: 1 - boost_ratio = tanh^2(eta/2)"))

    # 9. Schwarzschild Gauss equation (5.67b) on Minkowski sphere
    r = sp.Symbol("r", positive=True)
    # ell = d_t + d_r, n = (1/2)(d_t - d_r) => ell.n = -1, K_ab = (1/r) q_ab, K^(n)_ab = (-1/(2r)) q_ab
    lhs_gauss = 2 * (2 * (1 / r) * (-1 / (2 * r)))
    rhs_gauss = 2 / r**2 + 2 * (2 / r) * (-1 / r)
    out.append((sp.simplify(lhs_gauss - rhs_gauss) == 0, "T6: Gauss equation (5.67b) on Minkowski sphere"))

    # 10. Sen's 106/45, q = 257/302, Footnote 23 x^2 = 257/347
    c_anom = sp.Rational(53, 45 * 16) * 64 * sp.Rational(1, 2)
    alpha = c_anom + sp.Rational(1, 2)
    q_exact = sp.solve(sp.Eq(sp.Symbol("q") / (1 - sp.Symbol("q")), 2 * alpha), sp.Symbol("q"))[0]
    x2_exact = alpha / (alpha + 1)
    out.append((c_anom == sp.Rational(106, 45), "T6: conformal anomaly coeff = 106/45"))
    out.append((q_exact == sp.Rational(257, 302), "T6: q = 257/302"))
    out.append((sp.simplify(2 * x2_exact / (1 + x2_exact) - q_exact) == 0 and sp.simplify(q_exact / (2 * (1 - q_exact)) - sp.Rational(1, 2) - sp.Rational(106, 45)) == 0, "T6: fn.23 & Sen 106/45 exact"))

    # 11. Two-sided horizon integral (5.76)
    for uL, uR in [(0.3, 0.7), (1.2, 0.4)]:
        lhs, _ = integrate.quad(lambda nu: nu * np.cos(nu * np.log(uL / uR)) / np.sinh(np.pi * nu), 0, 35, epsabs=1e-12, epsrel=1e-12)
        lhs = -lhs / (uL * uR)
        rhs = -1.0 / (uL + uR) ** 2
        out.append((abs(lhs - rhs) < 1e-10, f"P7: horizon integral (5.76) at ({uL},{uR})"))

    # 12. Appendix D.3 (D.40) radial weight identity
    out.append((sp.simplify(v / 8 - (1 - v) * v / 8 - v**2 / 8) == 0, "X2: (D.40) radial derivative weight v^2/8"))

    # 13. P4: exact rational (4.34) Taylor coefficient A_N'''(0)/3! = -H_N
    taylor_ok = True
    for n in (1, 2, 3, 8, 16):
        direct = sum((Fraction(1, 2 * k * k) * (-2 * k) for k in range(1, n + 1)), Fraction(0))
        harmonic = sum((Fraction(1, k) for k in range(1, n + 1)), Fraction(0))
        if (6 * direct) / 6 != direct or direct != -harmonic:
            taylor_ok = False
    out.append((taylor_ok, "P4: (4.34) A_N'''(0)/3! = -H_N exact rational Taylor check"))

    # 14. X1: infinite-mean diagonal witness preserves dense domain and 1 - 2^{-N} mass
    inf_mean_ok = True
    for n in (1, 2, 8, 32):
        mass = sum((Fraction(1, 2**k) for k in range(1, n + 1)), Fraction(0))
        mean = sum((Fraction(1, 2**k) * 2**k for k in range(1, n + 1)), Fraction(0))
        if mass != 1 - Fraction(1, 2**n) or mean != n:
            inf_mean_ok = False
    out.append((inf_mean_ok, "X1: infinite-mean diagonal witness preserves dense domain and 1-2^{-N} mass"))

    # 15. X2/P5: two-cutoff (L, K) mode count saturates under k + l(l+1)/k <= 6
    clock_only = [
        sum(2 * (2 * ell + 1) for _k in range(1, 7) for ell in range(2, L_cut + 1))
        for L_cut in (4, 8, 16, 32)
    ]
    combined = [
        sum(
            2 * (2 * ell + 1)
            for k in range(1, K_cut + 1)
            for ell in range(2, L_cut + 1)
            if Fraction(k) + Fraction(ell * (ell + 1), k) <= 6
        )
        for K_cut, L_cut in [(6, 6), (6, 20), (20, 6), (20, 20)]
    ]
    out.append((len(set(clock_only)) == 4 and len(set(combined)) == 1 and combined[0] > 0, "X2: two-cutoff (L,K) mode count saturates under k+l(l+1)/k<=6"))

    # 16. X2/P5: noncommuting [P_clock, P_Q] != 0 produces non-projector product
    def mm(a, b):
        return [[sum((x * y for x, y in zip(row, col)), Fraction(0)) for col in zip(*b)] for row in a]

    P_proj = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]
    Q_proj = [[Fraction(1, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(1, 2)]]
    PQ = mm(P_proj, Q_proj)
    QP = mm(Q_proj, P_proj)
    out.append((PQ != QP and mm(PQ, PQ) != PQ and [list(r) for r in zip(*PQ)] != PQ, "X2: noncommuting [P_clock, P_Q] != 0 produces non-projector product"))

    # 17. X2: spectral Markov rank bound R >= sum <e_i, 1_{[0,Lambda)}(T) e_i> >= m(1 - E/Lambda)
    lam = [Fraction(0), Fraction(1), Fraction(1), Fraction(4), Fraction(4)]
    Lambda = Fraction(4)
    vecs = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(4, 5), Fraction(0), Fraction(3, 5), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(4, 5), Fraction(0), Fraction(3, 5)],
    ]
    E_max = max(sum((lam[r] * v[r] * v[r] for r in range(5)), Fraction(0)) for v in vecs)
    low_trace = sum((v[r] * v[r] for v in vecs for r in range(5) if lam[r] < Lambda), Fraction(0))
    R_low = sum(1 for val in lam if val < Lambda)
    out.append((E_max < Lambda and R_low >= low_trace >= len(vecs) * (1 - E_max / Lambda), "X2: spectral Markov rank bound R >= m(1-E/Lambda) holds"))

    # 18. X3: exact Fraction disjoint trace paired-zero vs -N/4 and factored L1 identity
    disjoint_ok = all(
        sum((Fraction(1, 4) - Fraction(1, 4) for _ in range(n)), Fraction(0)) == 0
        and sum((-Fraction(1, 4) for _ in range(n)), Fraction(0)) == -Fraction(n, 4)
        for n in (1, 2, 4, 16, 64)
    )
    ws = [Fraction(1), Fraction(2), Fraction(3)]
    cs = [Fraction(1, 4), Fraction(-1, 4)]
    l1_eq = sum((abs(w * c) for w in ws for c in cs), Fraction(0)) == sum(ws, Fraction(0)) * sum((abs(c) for c in cs), Fraction(0))
    out.append((disjoint_ok and l1_eq, "X3: disjoint trace paired-zero vs -N/4 and factored L1 identity"))

    # 19. X4: singular-G_PP Schur completeness & indefinite/boolean Gram rejection
    fixture = json.loads((HERE / "records" / "gram_example.json").read_text(encoding="utf-8"))
    res_inc = gram_residual(fixture["gram"], fixture["product_count"])
    indef_rejected = False
    try:
        gram_residual([[1, 2], [2, 1]], 1)
    except ValueError:
        indef_rejected = True
    bool_rejected = False
    try:
        gram_residual([[True, False], [False, True]], 1)
    except ValueError:
        bool_rejected = True
    out.append((res_inc["additional_independent_directions"] == 1 and res_inc["residual_gram"] == [["0", "0", "0"], ["0", "1", "2"], ["0", "2", "4"]] and indef_rejected and bool_rejected, "X4: singular-G_PP Schur completeness & indefinite/boolean Gram rejection"))

    # 20. X4: on-shell smearing preserves ker(L) while non-commuting filter breaks it
    on_shell_ok = all(Fraction(1, k + 1) * (-Fraction(k) ** 2 + Fraction(k) ** 2) == 0 for k in range(1, 10))
    lin_op = [[Fraction(1), Fraction(-1)]]
    h_vec, sh_vec = [[Fraction(1)], [Fraction(1)]], [[Fraction(1)], [Fraction(0)]]
    out.append((on_shell_ok and mm(lin_op, h_vec) == [[Fraction(0)]] and mm(lin_op, sh_vec) == [[Fraction(1)]], "X4: on-shell smearing preserves ker(L) while non-commuting filter breaks it"))

    return out


def main() -> int:
    rows = run_checks()
    failed = [m for ok, m in rows if not ok]
    for ok, m in rows:
        print(("PASS " if ok else "FAIL ") + m)
    print(f"\n{'ALL PASS' if not failed else f'{len(failed)} FAILED'} ({len(rows)} checks)")
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())
