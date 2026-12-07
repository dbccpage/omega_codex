"""Reproducible verifier for GRH Attempt 1 (Fugu Ultra v2.0 + Fugu Max) and Codex Gaussian D_chi(u).

Uses exact fractions.Fraction for algebraic identities and falsifiers, and mpmath for
finite high-precision numerical comparisons. Fails closed under `python -O` (no bare asserts).
"""
from __future__ import annotations

from fractions import Fraction
import json
import hashlib
from pathlib import Path

import mpmath as mp

mp.mp.dps = 30


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def von_mangoldt(m: int) -> mp.mpf:
    if m < 2:
        return mp.mpf(0)
    n = m
    p = 2
    while p * p <= n:
        if n % p == 0:
            while n % p == 0:
                n //= p
            return mp.log(p) if n == 1 else mp.mpf(0)
        p += 1
    return mp.log(m)


def chi5_complex(n: int) -> mp.mpc:
    """Primitive odd complex Dirichlet character mod 5 with chi(2) = i."""
    return [mp.mpc(0), mp.mpc(1), mp.mpc(0, 1), mp.mpc(0, -1), mp.mpc(-1)][n % 5]


def chi10_imprim(n: int) -> mp.mpc:
    """Imprimitive character mod 10 induced by primitive chi5."""
    return mp.mpc(0) if n % 2 == 0 else chi5_complex(n)


def L_chi5(s: mp.mpc, conj: bool = False) -> mp.mpc:
    vals = [mp.mpc(1), mp.mpc(0, -1 if conj else 1), mp.mpc(0, 1 if conj else -1), mp.mpc(-1)]
    return mp.power(5, -s) * sum(vals[r - 1] * mp.zeta(s, mp.mpf(r) / 5) for r in range(1, 5))


def xi_chi5(s: mp.mpc, conj: bool = False) -> mp.mpc:
    return mp.power(mp.mpf(5) / mp.pi, (s + 1) / 2) * mp.gamma((s + 1) / 2) * L_chi5(s, conj=conj)


def xi_zeta(s: mp.mpc) -> mp.mpc:
    return s * (s - 1) * mp.power(mp.pi, -s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def G_gauss(v: mp.mpf) -> mp.mpf:
    return mp.exp(-v * v / 4) / mp.sqrt(4 * mp.pi)


def main_term_principal(u: mp.mpf) -> mp.mpf:
    return mp.exp(u / 2 + mp.mpf("0.25")) * mp.mpf("0.5") * mp.erfc(-(u + 1) / 2)


def D_chi(u: mp.mpf, chi_fn, is_principal: bool, n_max: int = 40000) -> mp.mpc:
    acc = mp.mpc(0)
    for n in range(2, n_max + 1):
        lam = von_mangoldt(n)
        if lam == 0.0:
            continue
        c = chi_fn(n)
        if c == 0:
            continue
        ln = mp.log(n)
        if abs(u - ln) > 12:
            continue
        acc += c * mp.mpf(lam) / mp.sqrt(n) * G_gauss(u - ln)
    if is_principal:
        acc -= main_term_principal(u)
    return acc


def run_exact_fraction_checks() -> dict:
    # Attempt 1A Mobius identity: |rho + x - 1|^2 - |rho - x|^2 == (2x - 1)(2 Re rho - 1)
    x_f = Fraction(3, 2)
    a_f = Fraction(1, 5)
    t_f = Fraction(7, 3)
    sig_f = Fraction(1, 2) + a_f
    lhs = ((sig_f + x_f - 1) ** 2 + t_f ** 2) - ((sig_f - x_f) ** 2 + t_f ** 2)
    rhs = (2 * x_f - 1) * (2 * sig_f - 1)
    require(lhs == rhs, f"Mobius identity failed: {lhs} != {rhs}")

    # Character orthogonality on a finite q=3 example, including two terms
    # in one unit residue class and one term at a nonunit.
    coeff = {1: 2, 2: -1, 3: 11, 4: -3}
    principal, quadratic = (0, 1, 1), (0, 1, -1)
    family = sum(sum(a * ch[n % 3] for n, a in coeff.items()) ** 2
                 for ch in (principal, quadratic))
    grouped = 2 * sum(a * b for n, a in coeff.items() for k, b in coeff.items()
                      if n % 3 == k % 3 and n % 3 != 0)
    require(family == grouped == 4, "Character-orthogonality example failed")

    # The rational pair is evaluated in isolation.
    val_0 = Fraction(1, -a_f) + Fraction(1, a_f)
    val_1 = -Fraction(1, (-a_f) ** 2) - Fraction(1, a_f ** 2)
    delta = Fraction(1, 4)
    val_shifted = Fraction(1, delta - a_f) + Fraction(1, delta + a_f)
    require(val_0 == 0, f"Expected 0th order cancellation, got {val_0}")
    require(val_1 == Fraction(-50, 1), f"Expected 1st derivative -50, got {val_1}")
    require(val_shifted == Fraction(200, 9), f"Expected shifted 200/9, got {val_shifted}")

    return {
        "mobius_identity": {"lhs": str(lhs), "rhs": str(rhs), "passed": True},
        "q3_family_sum": family,
        "q3_residue_class_sum": grouped,
        "attempt_1b_falsifier": {
            "order_0_at_s0": str(val_0),
            "order_1_derivative_at_s0": str(val_1),
            "shifted_eval_delta_1_4_a_1_5": str(val_shifted),
            "passed": True,
        },
    }


def run_attempt_1a_analytic_checks() -> dict:
    # 1. Eq. (1) Laguerre-prime transfer germ on complex chi5 at x = 3
    x = mp.mpf("3.0")
    c = 2 * x - 1
    r_c = mp.mpf("0.05")
    n_quad = 64

    def s_x(z: mp.mpc) -> mp.mpc:
        return x + c * z / (1 - z)

    def F_chi5(z: mp.mpc) -> mp.mpc:
        s = s_x(z)
        return (c / (1 - z) ** 2) * mp.diff(lambda w: mp.log(xi_chi5(w, conj=False)), s)

    def A_chi5(z: mp.mpc) -> mp.mpc:
        s = s_x(z)
        return (c / (1 - z) ** 2) * (
            mp.mpf("0.5") * mp.log(mp.mpf(5) / mp.pi) + mp.mpf("0.5") * mp.psi(0, (s + 1) / 2)
        )

    B_direct, A_direct = [], []
    for n in range(4):
        vf, va = mp.mpc(0), mp.mpc(0)
        for k in range(n_quad):
            z = r_c * mp.expj(2 * mp.pi * k / n_quad)
            vf += F_chi5(z) * mp.power(z, -n)
            va += A_chi5(z) * mp.power(z, -n)
        B_direct.append(vf / n_quad)
        A_direct.append(va / n_quad)

    prime_sums = [mp.mpc(0) for _ in range(4)]
    for m in range(2, 5001):
        lam = von_mangoldt(m)
        if lam == 0.0:
            continue
        ch = chi5_complex(m)
        if ch == 0:
            continue
        w = mp.mpf(lam) * ch / mp.power(m, x)
        y = c * mp.log(m)
        for n in range(4):
            prime_sums[n] += w * mp.laguerre(n, 1, y)

    eq1 = []
    for n in range(4):
        bf = A_direct[n] - c * prime_sums[n]
        err = abs(B_direct[n] - bf)
        require(err < mp.mpf("2e-5"), f"Eq. (1) mismatch at n={n}: {err}")
        eq1.append({"n": n, "abs_diff": mp.nstr(err, 6)})

    # 2. Complex-character Li conjugation bug check at x = 1
    def F_x1(z: mp.mpc) -> mp.mpc:
        s = 1 / (1 - z)
        return (1 / (1 - z) ** 2) * mp.diff(lambda w: mp.log(xi_chi5(w, conj=False)), s)

    r_s = mp.mpf("0.08")
    # Illustrative single-pole model, independent of the sampled zero list.
    rho0 = mp.mpc("0.5", "6.183578195")
    b1_0 = sum(F_x1(r_c * mp.expj(2 * mp.pi * k / n_quad)) for k in range(n_quad)) / n_quad
    lam1_deriv = sum(
        mp.log(xi_chi5(1 + r_s * mp.expj(2 * mp.pi * k / n_quad), conj=False))
        / (r_s * mp.expj(2 * mp.pi * k / n_quad))
        for k in range(n_quad)
    ) / n_quad
    require(abs(b1_0 - lam1_deriv) < mp.mpf("1e-25"), "Series and derivative Li definitions diverged")
    require(abs(b1_0 - mp.conj(lam1_deriv)) > mp.mpf("0.17"), "Expected nonzero complex imaginary part on chi5")

    pos_term = 1 - (1 - 1 / rho0)
    neg_term = 1 - mp.power(1 - 1 / rho0, -1)
    single_f0 = sum(
        (1 / (1 - r_c * mp.expj(2 * mp.pi * k / n_quad)) ** 2)
        / (1 / (1 - r_c * mp.expj(2 * mp.pi * k / n_quad)) - rho0)
        for k in range(n_quad)
    ) / n_quad
    require(abs(single_f0 - neg_term) < mp.mpf("1e-25"), "Single-zero coefficient must match 1 - (1-1/rho)^(-1)")
    require(abs(single_f0 - pos_term) > mp.mpf("0.3"), "Expected sign flip vs 1 - (1-1/rho)^(+1)")

    # 3. Eq. (14) non-even Weil explicit formula on zeta and complex chi5
    sig = mp.mpf("0.35")
    omega = mp.mpf("-14.134725")

    def h_z(u: mp.mpf) -> mp.mpc:
        return mp.sqrt(mp.pi) * sig * mp.exp(-u * u / (4 * sig * sig) + 1j * omega * u)

    def H_z(s: mp.mpc) -> mp.mpc:
        return 2 * mp.pi * sig * sig * mp.exp(sig * sig * (s - mp.mpf("0.5") + 1j * omega) ** 2)

    zside = sum(H_z(mp.zetazero(k)) + H_z(mp.conj(mp.zetazero(k))) for k in range(1, 35))
    pole = H_z(0) + H_z(1)
    cond = mp.log(1 / mp.pi) * h_z(0)
    gam = (1 / (2 * mp.pi)) * mp.quad(
        lambda t: H_z(mp.mpc("0.5", t)) * mp.re(mp.psi(0, mp.mpc("0.25", t / 2))), [-20, 40]
    )
    pr = sum(
        (mp.mpf(von_mangoldt(m)) / mp.sqrt(m)) * (h_z(mp.log(m)) + h_z(-mp.log(m)))
        for m in range(2, 6000)
        if von_mangoldt(m) > 0
    )
    err_zeta = abs(zside - (pole + cond + gam - pr))
    require(err_zeta < mp.mpf("1e-13"), f"Eq. (14) zeta mismatch: {err_zeta}")

    # Complex chi5 non-even check around first positive zero t1 ~ 6.1835782
    zeros5: list[mp.mpc] = []
    ts = [mp.mpf(-25) + mp.mpf(i) * mp.mpf("0.2") for i in range(251)]
    vals = [abs(L_chi5(mp.mpc("0.5", t))) for t in ts]
    for i in range(1, len(ts) - 1):
        if vals[i] < vals[i - 1] and vals[i] < vals[i + 1] and vals[i] < 0.5:
            try:
                r = mp.findroot(lambda w: L_chi5(w, conj=False), mp.mpc("0.5", ts[i]))
                require(abs(L_chi5(r)) < mp.mpf("1e-20"), "Inaccurate chi5 root candidate")
                if abs(r.real - mp.mpf("0.5")) < 1e-6 and all(abs(r - z) > 1e-3 for z in zeros5):
                    zeros5.append(r)
            except ValueError:
                continue
    zeros5.sort(key=lambda z: float(z.imag))
    positive_heights = [z.imag for z in zeros5 if z.imag > 0]
    require(bool(positive_heights), "No positive chi5 sample root found")
    t_pos = min(positive_heights)
    sig5 = mp.mpf("0.5")
    omega5 = -t_pos

    def h5(u: mp.mpf) -> mp.mpc:
        return mp.sqrt(mp.pi) * sig5 * mp.exp(-u * u / (4 * sig5 * sig5) + 1j * omega5 * u)

    def H5(s: mp.mpc) -> mp.mpc:
        return 2 * mp.pi * sig5 * sig5 * mp.exp(sig5 * sig5 * (s - mp.mpf("0.5") + 1j * omega5) ** 2)

    zside5 = sum(H5(z) for z in zeros5)
    cond5 = mp.log(mp.mpf(5) / mp.pi) * h5(0)
    gam5 = (1 / (2 * mp.pi)) * mp.quad(
        lambda t: H5(mp.mpc("0.5", t)) * mp.re(mp.psi(0, mp.mpc("0.75", t / 2))),
        [t_pos - 15, t_pos + 15],
    )
    pr5 = sum(
        (mp.mpf(von_mangoldt(m)) / mp.sqrt(m))
        * (chi5_complex(m) * h5(mp.log(m)) + mp.conj(chi5_complex(m)) * h5(-mp.log(m)))
        for m in range(2, 6000)
        if von_mangoldt(m) > 0 and chi5_complex(m) != 0
    )
    err_chi5 = abs(zside5 - (cond5 + gam5 - pr5))
    require(err_chi5 < mp.mpf("1e-15"), f"Eq. (14) chi5 mismatch: {err_chi5}")

    endpoints = [mp.limit(xi_zeta, s) for s in (0, 1)]
    require(all(abs(v - 1) < mp.mpf("1e-25") for v in endpoints), "xi endpoints must equal 1")
    return {
        "eq1_chi5_at_x3": eq1,
        "sampled_chi5_roots": len(zeros5),
        "li_derivative_vs_conjugate_k1": mp.nstr(abs(b1_0 - mp.conj(lam1_deriv)), 6),
        "eq14_non_even_zeta_diff": mp.nstr(err_zeta, 6),
        "eq14_non_even_chi5_diff": mp.nstr(err_chi5, 6),
        "xi1_0": mp.nstr(endpoints[0], 10),
        "xi1_1": mp.nstr(endpoints[1], 10),
    }


def run_codex_gaussian_D_checks() -> dict:
    n_max = 40000
    for u_val in ["2.5", "-3.0"]:
        u = mp.mpf(u_val)
        q_val = mp.quad(lambda y: mp.exp(y / 2) * G_gauss(u - y), [0, mp.inf])
        c_val = main_term_principal(u)
        require(abs(q_val - c_val) < mp.mpf("1e-20"), f"Principal main term mismatch at u={u_val}")

    imprim = []
    for u_val in ["2.0", "3.0", "4.0"]:
        u = mp.mpf(u_val)
        d5 = D_chi(u, chi5_complex, is_principal=False, n_max=n_max)
        d10 = D_chi(u, chi10_imprim, is_principal=False, n_max=n_max)
        diff = d10 - d5
        # Same finite cutoff as D_chi. Only powers of 2 are omitted by chi10.
        correction = -sum(
            (mp.mpc(0, 1) ** k) * mp.log(2) / mp.power(2, mp.mpf(k) / 2) * G_gauss(u - k * mp.log(2))
            for k in range(1, n_max.bit_length()) if abs(u - k * mp.log(2)) <= 12
        )
        ferr = abs(diff - correction)
        require(ferr < mp.mpf("1e-25"), f"Imprimitive diff formula mismatch at u={u_val}: {ferr}")
        imprim.append({
            "u": u_val,
            "abs_diff": mp.nstr(abs(diff), 8),
            "abs_diff_times_exp_u_over_2": mp.nstr(abs(diff) * mp.exp(u / 2), 8),
            "formula_err": mp.nstr(ferr, 6),
        })

    z_test = mp.mpf("0.55")
    lap = mp.exp(z_test * z_test) * (
        -mp.diff(lambda w: mp.log(mp.zeta(w)), mp.mpf("0.5") + z_test) - 1 / (z_test - mp.mpf("0.5"))
    )
    require(lap.real < 0, f"Expected negative Laplace transform at z=0.55, got {lap.real}")

    return {
        "principal_main_term_closed_form": True,
        "imprimitive_chi10_vs_chi5": imprim,
        "negative_laplace_z_055": mp.nstr(lap.real, 10),
    }


def check_transcripts() -> dict:
    directory = Path(__file__).resolve().parent
    result = {}
    for stem in ("attempt_1a_fugu_ultra_v2", "attempt_1b_fugu_max"):
        meta = json.loads((directory / "receipts" / f"{stem}_receipt.json").read_bytes())
        name = f"{stem}.md"
        require(meta["output_file"] == name, f"Wrong transcript name for {stem}")
        payload = (directory / name).read_bytes().replace(b"\r\n", b"\n")
        digest = hashlib.sha256(payload).hexdigest()
        require(len(payload) == meta["output_bytes"] and digest == meta["output_sha256"],
                f"Transcript digest or byte count mismatch for {name}")
        result[name] = digest
    return result


def main() -> int:
    report = {
        "status": "PASS",
        "mpmath_version": mp.__version__,
        "decimal_working_precision": mp.mp.dps,
        "transcript_lf_sha256": check_transcripts(),
        "exact_fraction_checks": run_exact_fraction_checks(),
        "attempt_1a_analytic_checks": run_attempt_1a_analytic_checks(),
        "codex_gaussian_D_checks": run_codex_gaussian_D_checks(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
