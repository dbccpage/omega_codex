"""Reproducible verifier for PO-000 Arithmetic Carrier Attempts P1, P2, and P3.

Verifies:
1. LF-normalized SHA-256 and byte-length custody of all three prompts and verbatim
   model transcripts (P1, P2, P3) against their sanitized Sakana API receipts.
2. Exact rational witnesses across P1, P2, and P3 (`fractions.Fraction`).
3. 40-digit `mpmath` comparisons for P1 weighted Hilbert integrals and P3
   automorphic scattering / Sz.-Nagy-Foias inner functions (SL_2(Z), q=5 odd chi_5,
   q=5 even chi_2).

Fails closed under `python -O`. Finite checks confirm identities and witnesses on
tested samples; they do not decide GRH.
"""
from __future__ import annotations

from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path

import mpmath as mp

mp.mp.dps = 40
HERE = Path(__file__).resolve().parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def sha256_lf(path: Path) -> tuple[int, str]:
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    return len(raw), sha256(raw).hexdigest()


def check_artifact_custody() -> dict:
    checks = {}
    pairs = [
        ("attempt_p1", "receipts/attempt_p1_fugu_ultra_v2_receipt.json"),
        ("attempt_p2", "receipts/attempt_p2_fugu_max_receipt.json"),
        ("attempt_p3", "receipts/attempt_p3_fugu_ultra_v2_receipt.json"),
    ]
    for label, rec_rel in pairs:
        rec = json.loads((HERE / rec_rel).read_text(encoding="utf-8"))
        _, prompt_hash = sha256_lf(HERE / rec["prompt_file"])
        out_len, out_hash = sha256_lf(HERE / rec["output_file"])
        require(prompt_hash == rec["prompt_sha256"], f"{label} prompt sha256 mismatch")
        require(out_hash == rec["output_sha256"], f"{label} output sha256 mismatch")
        require(out_len == rec["output_bytes"], f"{label} output byte length mismatch")
        checks[label] = {
            "response_id": rec["response_id"],
            "model": rec["returned_model"],
            "prompt_sha256_verified": True,
            "output_sha256_verified": True,
            "output_bytes": out_len,
        }
    return checks


def check_p1_exact_rationals() -> dict:
    a = Q(1, 4)
    x = a * a
    mode_norm2 = Q(1) / (Q(1) - x)
    B = x * (x + 2) / ((1 - x) * (4 - x))
    tag_norm2 = 1 + B
    pair_distance2 = 2 * x / (1 - x)
    require(mode_norm2 == Q(16, 15), f"mode_norm2={mode_norm2}")
    require(B == Q(11, 315), f"B={B}")
    require(tag_norm2 == Q(326, 315), f"tag_norm2={tag_norm2}")
    require(pair_distance2 == Q(2, 15), f"pair_distance2={pair_distance2}")

    B_num = mp.quad(lambda t: (mp.exp(t / 4) - 1) ** 2 * mp.exp(-2 * abs(t)), [-mp.inf, 0, mp.inf])
    D_num = mp.quad(lambda t: (mp.exp(t / 4) - mp.exp(-t / 4)) ** 2 * mp.exp(-2 * abs(t)), [-mp.inf, 0, mp.inf])
    require(abs(B_num - mp.mpf(11) / 315) < mp.mpf("1e-25"), "B(1/4) integral mismatch")
    require(abs(D_num - mp.mpf(2) / 15) < mp.mpf("1e-25"), "pair_distance2 integral mismatch")

    z = [Q(4, 5), Q(2, 5), Q(2, 5), Q(1, 5)]
    require(sum(t * t for t in z) == 1, "z not unit")
    P = [[z[i] * z[j] for j in range(4)] for i in range(4)]
    P2 = [[sum(P[i][k] * P[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    require(P2 == P, "P not idempotent")

    before = (Q(1, 16) ** 2 - Q(1, 32) ** 2) / 2
    after = Q(1, 256) * ((Q(1) - Q(1, 2) ** 2) / 2)
    require(before == Q(3, 2048) and after == before, "Shift norm witness mismatch")

    return {
        "B_1_4": str(B),
        "tag_norm2": str(tag_norm2),
        "pair_distance2": str(pair_distance2),
        "B_quad_err": mp.nstr(abs(B_num - mp.mpf(11) / 315), 6),
        "P4_idempotent": True,
        "shift_norm_attained": str(before),
    }


def check_p2_and_p3_exact_rationals() -> dict:
    beta = Q(3, 5)
    z_rho = (beta - 1) / 2
    z_partner = -beta / 2
    require(z_rho == Q(-1, 5) and z_partner == Q(-3, 10), "P2 exponent mismatch")
    require(z_rho + Q(1, 4) == Q(1, 20) and z_rho + Q(1, 4) > 0, "P2 gap mismatch")

    U = [
        [Q(0), Q(3, 5), Q(4, 5), Q(0)],
        [Q(0), Q(0), Q(0), Q(1)],
        [Q(1), Q(0), Q(0), Q(0)],
        [Q(0), Q(4, 5), Q(-3, 5), Q(0)],
    ]
    UtU = [[sum(U[k][i] * U[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    I4 = [[Q(1) if i == j else Q(0) for j in range(4)] for i in range(4)]
    require(UtU == I4, "U not orthogonal")

    x = [Q(7), Q(11), Q(0), Q(0)]
    Ux = [sum(U[i][j] * x[j] for j in range(4)) for i in range(4)]
    p_norm2 = Ux[0] ** 2 + Ux[1] ** 2
    c_norm2 = Ux[2] ** 2 + Ux[3] ** 2
    require(p_norm2 == Q(9, 25) * 121, "PUx norm mismatch")
    require(c_norm2 == 49 + Q(16, 25) * 121, "(I-P)Ux norm mismatch")
    require(p_norm2 + c_norm2 == 49 + 121, "Pythagorean sum mismatch")

    t = 2
    for j in range(6):
        det_qt = (t * t + 1) * 1 - (-t) * (-t)
        require(det_qt == 1, f"det(Q_t) != 1 at j={j}")
        require((t * t + 1) % (5 ** (j + 1)) == 0, f"5^{j+1} does not divide t^2+1")
        t = t + (t * t + 1)

    v, w = (Q(1), Q(0)), (Q(1), Q(1, 32))
    det_vw = v[0] * w[1] - v[1] * w[0]
    cos2_w = (w[1] ** 2) / (w[0] ** 2 + w[1] ** 2)
    require(det_vw == Q(1, 32) and det_vw != 0, "Shear pair should have full rank")
    require(cos2_w == Q(1, 1025), f"Expected 1/1025, got {cos2_w}")

    return {
        "p2_beta_3_5_shift": str(z_rho + Q(1, 4)),
        "p3_U4_orthogonal_and_pythagorean": True,
        "quotient_shear_hensel_depth_6_verified": True,
        "shear_projector_full_rank_1_over_1025": str(cos2_w),
    }


def L_dirichlet(s: mp.mpc, q: int, vals: list[mp.mpc]) -> mp.mpc:
    if abs(s - 1) < mp.mpf("1e-25"):
        return -sum(vals[r] * mp.psi(0, mp.mpf(r) / q) for r in range(1, q) if vals[r] != 0) / q
    return mp.power(q, -s) * sum(vals[r] * mp.zeta(s, mp.mpf(r) / q) for r in range(1, q) if vals[r] != 0)


def check_p3_scattering_and_inner_functions() -> dict:
    def xi0(z: mp.mpc) -> mp.mpc:
        if abs(z - 1) < mp.mpf("1e-20"):
            return mp.mpf("0.5")
        return mp.mpf("0.5") * z * (z - 1) * mp.power(mp.pi, -z / 2) * mp.gamma(z / 2) * mp.zeta(z)

    def theta0(w: mp.mpc) -> mp.mpc:
        return xi0(2 * w) / xi0(2 * w + 1)

    phi_tilde_1 = theta0(mp.mpf("0.5"))
    require(abs(phi_tilde_1 - 3 / mp.pi) < mp.mpf("1e-30"), f"tilde_phi(1) mismatch: {phi_tilde_1}")

    max_theta0 = mp.mpf(0)
    for re_w in ["0.05", "0.25", "0.5", "1.0", "2.5"]:
        for im_w in ["0.0", "1.3", "7.067", "10.5"]:
            val = abs(theta0(mp.mpc(re_w, im_w)))
            require(val <= mp.mpf("1.0") + mp.mpf("1e-25"), f"|theta0| > 1 at {re_w}+{im_w}i: {val}")
            if val > max_theta0:
                max_theta0 = val
    bdry_err0 = max(abs(abs(theta0(mp.mpc(0, y))) - 1) for y in ["0.5", "3.1", "9.7"])
    require(bdry_err0 < mp.mpf("1e-25"), f"|theta0(iy)| != 1: {bdry_err0}")

    chi5_vals = [mp.mpc(0), mp.mpc(1), mp.mpc(0, 1), mp.mpc(0, -1), mp.mpc(-1)]
    tau5 = sum(chi5_vals[a] * mp.expj(2 * mp.pi * a / 5) for a in range(1, 5))
    tau5_claimed = -mp.sqrt(10 - 2 * mp.sqrt(5)) / 2 + 1j * mp.sqrt(10 + 2 * mp.sqrt(5)) / 2
    require(abs(tau5 - tau5_claimed) < mp.mpf("1e-30"), "tau(chi_5) mismatch")

    eps5 = tau5 / (1j * mp.sqrt(5))
    L5_0 = L_dirichlet(mp.mpf(0), 5, chi5_vals)
    L5_1 = L_dirichlet(mp.mpf(1), 5, chi5_vals)
    require(abs(L5_0 - mp.mpc(3, 1) / 5) < mp.mpf("1e-30"), "L(0, chi5) mismatch")
    L5_1_claimed = mp.pi * 1j * tau5 / 25 * mp.mpc(-3, 1)
    require(abs(L5_1 - L5_1_claimed) < mp.mpf("1e-30"), "L(1, chi5) mismatch")

    def R_chi5(s: mp.mpc) -> mp.mpc:
        return (
            mp.sqrt(mp.pi / 5)
            * mp.gamma(s)
            / mp.gamma(s + mp.mpf("0.5"))
            * L_dirichlet(2 * s - 1, 5, chi5_vals)
            / L_dirichlet(2 * s, 5, chi5_vals)
        )

    R5_half = R_chi5(mp.mpf("0.5"))
    R5_claimed = (mp.mpc(4, 3) / 5) * mp.conj(eps5)
    require(abs(R5_half - R5_claimed) < mp.mpf("1e-30"), "R_chi5(1/2) mismatch")
    require(abs(abs(R5_half) - 1) < mp.mpf("1e-30"), "|R_chi5(1/2)| != 1")

    chi5bar_vals = [mp.conj(v) for v in chi5_vals]

    def R_chi5bar(s: mp.mpc) -> mp.mpc:
        return (
            mp.sqrt(mp.pi / 5)
            * mp.gamma(s)
            / mp.gamma(s + mp.mpf("0.5"))
            * L_dirichlet(2 * s - 1, 5, chi5bar_vals)
            / L_dirichlet(2 * s, 5, chi5bar_vals)
        )

    s_fe = mp.mpc("0.73", "2.1")
    fe_err = abs(R_chi5(s_fe) * R_chi5bar(1 - s_fe) - 1)
    require(fe_err < mp.mpf("1e-28"), "R_chi5 functional eq mismatch")

    max_theta5 = mp.mpf(0)
    for re_w in ["0.05", "0.25", "0.5", "1.0", "2.0"]:
        for im_w in ["-3.0", "0.0", "3.09", "8.0"]:
            val = abs(R_chi5(mp.mpf("0.5") + mp.mpc(re_w, im_w)))
            require(val <= mp.mpf("1.0") + mp.mpf("1e-25"), f"|theta_chi5| > 1: {val}")
            if val > max_theta5:
                max_theta5 = val

    chi2_vals = [mp.mpc(0), mp.mpc(1), mp.mpc(-1), mp.mpc(-1), mp.mpc(1)]

    def R_chi2(s: mp.mpc) -> mp.mpc:
        return (
            mp.sqrt(mp.pi / 5)
            * mp.gamma(s - mp.mpf("0.5"))
            / mp.gamma(s)
            * L_dirichlet(2 * s - 1, 5, chi2_vals)
            / L_dirichlet(2 * s, 5, chi2_vals)
        )

    R2_half = R_chi2(mp.mpf("0.5") + mp.mpf("1e-12"))
    R2_half_err = abs(R2_half - 1)
    require(R2_half_err < mp.mpf("1e-10"), f"R_chi2(1/2) != 1: {R2_half}")

    return {
        "tilde_phi_1": mp.nstr(phi_tilde_1.real, 30),
        "tilde_phi_1_minus_3_over_pi": mp.nstr(abs(phi_tilde_1 - 3 / mp.pi), 6),
        "theta0_max_on_grid": mp.nstr(max_theta0, 10),
        "theta0_bdry_max_err": mp.nstr(bdry_err0, 6),
        "R_chi5_half": f"{mp.nstr(R5_half.real, 28)} + {mp.nstr(R5_half.imag, 28)}j",
        "R_chi5_half_err_vs_formula": mp.nstr(abs(R5_half - R5_claimed), 6),
        "R_chi5_fe_err": mp.nstr(fe_err, 6),
        "theta_chi5_max_on_grid": mp.nstr(max_theta5, 10),
        "R_chi2_half_limit": mp.nstr(R2_half.real, 12),
        "R_chi2_half_err_vs_1": mp.nstr(R2_half_err, 6),
    }


def main() -> int:
    report = {
        "status": "PASS",
        "working_precision_dps": mp.mp.dps,
        "artifact_custody": check_artifact_custody(),
        "p1_exact_rationals": check_p1_exact_rationals(),
        "p2_p3_exact_rationals": check_p2_and_p3_exact_rationals(),
        "p3_scattering_and_inner_functions": check_p3_scattering_and_inner_functions(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
