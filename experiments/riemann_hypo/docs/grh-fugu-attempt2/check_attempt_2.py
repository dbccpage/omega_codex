"""Reproducible verifier for GRH Attempt 2 (Fugu Ultra v2.0 + Fugu Max) and review repairs.

Verifies:
1. SHA-256 custody of both deposited prompts and transcripts, and transcript byte counts
   against their sanitized Sakana API receipts (LF-normalized).
2. Exact Z-module Vaughan identity across n = 1..600 and three (U, V) pairs,
   including the explicit n = 2p edge case, plus Eq. (51) amplifier prime-product uniqueness.
3. Finite numerical comparisons (mpmath, 25 decimal digits working precision) for:
   - Attempt 2A Eq. (26) J0/J1 and Eq. (33) Vaughan-Poisson decomposition of D(u) at u = 3,
   - Attempt 2A Eq. (12) weighted Plancherel energy E_{chi_5}(1.0),
   - Attempt 2B Mechanism 1 Jacobi theta t != 0 strict-positivity convolution identity,
   - Attempt 2B Mechanism 2A exact Fraction Maass-Selberg Im((rho/2)(1 - rho/2)) identity,
   - Attempt 2B Mechanism 2B twisted Beurling-Nyman Mellin identity and exact Riesz norm on L^2(0, 1].

Fails closed under `python -O` (no bare asserts). Finite checks confirm identities and
obstructions on tested samples; they do not decide asymptotic bounds or prove GRH.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

import mpmath as mp

mp.mp.dps = 25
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
        ("attempt_2a", "attempt_2a_fugu_ultra_v2"),
        ("attempt_2b", "attempt_2b_fugu_max"),
    ]
    for label, stem in pairs:
        rec = json.loads((HERE / "receipts" / f"{stem}_receipt.json").read_text(encoding="utf-8"))
        require(rec["output_file"] == f"{stem}.md", f"{label} unexpected output path")
        prompt_name = stem.replace("attempt_", "prompt_", 1)
        require(rec["prompt_file"] == f"prompts/{prompt_name}.md", f"{label} unexpected prompt path")
        prompt_path = HERE / rec["prompt_file"]
        output_path = HERE / rec["output_file"]
        _, prompt_hash = sha256_lf(prompt_path)
        out_len, out_hash = sha256_lf(output_path)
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


def mobius_sieve(n_max: int) -> list[int]:
    mu = [1] * (n_max + 1)
    is_prime = [True] * (n_max + 1)
    mu[0] = 0
    for i in range(2, n_max + 1):
        if is_prime[i]:
            for j in range(i, n_max + 1, i):
                is_prime[j] = False
                mu[j] = -mu[j]
            sq = i * i
            for j in range(sq, n_max + 1, sq):
                mu[j] = 0
    return mu


def von_mangoldt_prime_power(n: int) -> int:
    if n < 2:
        return 0
    m = n
    p = 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            return p if m == 1 else 0
        p += 1
    return n


def factor_log_dict(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    m = n
    p = 2
    while p * p <= m:
        while m % p == 0:
            out[p] = out.get(p, 0) + 1
            m //= p
        p += 1
    if m > 1:
        out[m] = out.get(m, 0) + 1
    return out


def add_log_vec(acc: dict[int, int], vec: dict[int, int], coeff: int) -> None:
    for p, e in vec.items():
        val = acc.get(p, 0) + coeff * e
        if val == 0:
            acc.pop(p, None)
        else:
            acc[p] = val


def check_exact_vaughan_and_amplifier() -> dict:
    n_max = 600
    mu = mobius_sieve(n_max)
    lam_p = [von_mangoldt_prime_power(n) for n in range(n_max + 1)]
    log_vecs = [factor_log_dict(n) if n >= 1 else {} for n in range(n_max + 1)]

    cases = [(5, 5), (7, 11), (10, 15)]
    for U, V in cases:
        for n in range(1, n_max + 1):
            lhs = {lam_p[n]: 1} if lam_p[n] > 0 else {}
            rhs: dict[int, int] = {}
            if n <= U and lam_p[n] > 0:
                add_log_vec(rhs, {lam_p[n]: 1}, 1)
            for d in range(1, min(V, n) + 1):
                if n % d == 0 and mu[d] != 0:
                    add_log_vec(rhs, log_vecs[n // d], mu[d])
            for d in range(1, min(V, n) + 1):
                if mu[d] == 0 or n % d != 0:
                    continue
                rem = n // d
                for m in range(2, min(U, rem) + 1):
                    if rem % m == 0 and lam_p[m] > 0:
                        add_log_vec(rhs, {lam_p[m]: 1}, -mu[d])
            for m in range(U + 1, n + 1):
                if n % m == 0 and lam_p[m] > 0:
                    k = n // m
                    if k > V:
                        b_v = sum(mu[d] for d in range(1, min(V, k) + 1) if k % d == 0)
                        if b_v != 0:
                            add_log_vec(rhs, {lam_p[m]: 1}, -b_v)
            require(lhs == rhs, f"Exact Vaughan failed at n={n}, U={U}, V={V}")

    p_edge = 101
    n_edge = 2 * p_edge
    require(lam_p[n_edge] == 0, "Expected Lambda(2p) == 0")

    R = 20
    primes_big = [p for p in range(25, 51) if von_mangoldt_prime_power(p) == p]
    for p in primes_big:
        for ell in range(1, R + 1):
            r = ell * p
            valid_ds = [d for d in range(1, R + 1) if r % d == 0 and von_mangoldt_prime_power(r // d) > 0]
            require(valid_ds == [ell], f"Eq. (51) uniqueness failed at ell={ell}, p={p}: {valid_ds}")

    return {
        "exact_vaughan_checked_up_to_n": n_max,
        "uv_pairs_verified": cases,
        "edge_2p_checked": n_edge,
        "eq51_amplifier_uniqueness_verified": True,
    }


def G(v: mp.mpf) -> mp.mpf:
    return mp.exp(-v * v / 4) / mp.sqrt(4 * mp.pi)


def W_u(u: mp.mpf, x: mp.mpf) -> mp.mpf:
    return G(u - mp.log(x)) / mp.sqrt(x)


def check_attempt_2a_vaughan_poisson_and_plancherel() -> dict:
    u = mp.mpf("3.0")
    J0 = mp.exp(u / 2 + mp.mpf("0.25"))
    J1 = (u + 1) * J0
    J0_num = mp.quad(lambda y: mp.exp(y / 2) * G(u - y), [-20, 4, 28])
    J1_num = mp.quad(lambda y: y * mp.exp(y / 2) * G(u - y), [-20, 4, 28])
    require(abs(J0 - J0_num) < mp.mpf("1e-18"), "J0 mismatch")
    require(abs(J1 - J1_num) < mp.mpf("1e-18"), "J1 mismatch")

    U, V = 5, 5
    N_cut = 25000
    mu = mobius_sieve(N_cut)
    lam = [mp.log(p) if (p := von_mangoldt_prime_power(n)) > 0 else mp.mpf(0) for n in range(N_cut + 1)]

    int_1_inf = J0 * mp.mpf("0.5") * mp.erfc(-(u + 1) / 2)
    D_direct = sum(
        lam[n] * W_u(u, mp.mpf(n))
        for n in range(2, N_cut + 1)
        if lam[n] > 0 and abs(u - mp.log(n)) < 12
    ) - int_1_inf

    term_le_U = sum(lam[n] * W_u(u, mp.mpf(n)) for n in range(2, U + 1) if lam[n] > 0)
    A_V = sum(mp.mpf(mu[d]) / d for d in range(1, V + 1))
    C_V = sum(mp.mpf(mu[d]) * mp.log(d) / d for d in range(1, V + 1))
    L_U = sum(lam[m] / m for m in range(2, U + 1) if lam[m] > 0)
    B_UV = (u + 1 - L_U) * A_V - C_V - 1

    R_I = mp.mpf(0)
    for d in range(1, V + 1):
        if mu[d] == 0:
            continue
        s_log = sum(
            mp.log(r) * W_u(u, mp.mpf(d * r))
            for r in range(1, N_cut // d + 1)
            if abs(u - mp.log(d * r)) < 12
        )
        R_I += mu[d] * (s_log - (J1 - mp.log(d) * J0) / d)
    for d in range(1, V + 1):
        if mu[d] == 0:
            continue
        for m in range(2, U + 1):
            if lam[m] == 0:
                continue
            dm = d * m
            s_0 = sum(
                W_u(u, mp.mpf(dm * r))
                for r in range(1, N_cut // dm + 1)
                if abs(u - mp.log(dm * r)) < 12
            )
            R_I -= mu[d] * lam[m] * (s_0 - J0 / dm)

    b_V = [0] * (N_cut + 1)
    for k in range(V + 1, N_cut + 1):
        b_V[k] = sum(mu[d] for d in range(1, V + 1) if k % d == 0)
    T_II = mp.mpf(0)
    for m in range(U + 1, N_cut // (V + 1) + 1):
        if lam[m] == 0:
            continue
        for k in range(V + 1, N_cut // m + 1):
            if b_V[k] != 0 and abs(u - mp.log(m * k)) < 12:
                T_II += lam[m] * b_V[k] * W_u(u, mp.mpf(m * k))

    D_eq33 = term_le_U + R_I - T_II + J0 * B_UV + (J0 - int_1_inf)
    eq33_err = abs(D_direct - D_eq33)
    require(eq33_err < mp.mpf("1e-20"), f"Eq. (33) mismatch: {eq33_err}")

    def chi5(n: int) -> mp.mpc:
        return [mp.mpc(0), mp.mpc(1), mp.mpc(0, 1), mp.mpc(0, -1), mp.mpc(-1)][n % 5]

    def L5(s: mp.mpc) -> mp.mpc:
        vals = [1, 1j, -1j, -1]
        return mp.power(5, -s) * sum(vals[r - 1] * mp.zeta(s, mp.mpf(r) / 5) for r in range(1, 5))

    sig = mp.mpf("1.0")
    pp5 = [(n, chi5(n) * lam[n] / mp.sqrt(n), mp.log(n)) for n in range(2, 8000) if lam[n] > 0 and chi5(n) != 0]

    def D5(u_val: mp.mpf) -> mp.mpc:
        return sum(w * G(u_val - ln) for _, w, ln in pp5 if abs(u_val - ln) < 10)

    lhs_planch = mp.quad(lambda u_val: mp.exp(-2 * sig * u_val) * abs(D5(u_val)) ** 2, [-6, 0, 4, 8])

    def freq_integrand(t: mp.mpf) -> mp.mpf:
        s = mp.mpc(mp.mpf("0.5") + sig, t)
        ld = -mp.diff(L5, s) / L5(s)
        return mp.exp(2 * (sig * sig - t * t)) * (abs(ld) ** 2)

    rhs_planch = (1 / (2 * mp.pi)) * mp.quad(freq_integrand, [-8, 0, 8])
    planch_err = abs(lhs_planch - rhs_planch)
    require(planch_err < mp.mpf("1e-6"), f"Plancherel Eq. (12) mismatch: {planch_err}")

    return {
        "eq33_vaughan_poisson_u3_D_direct": mp.nstr(D_direct, 12),
        "eq33_vaughan_poisson_u3_D_eq33": mp.nstr(D_eq33, 12),
        "eq33_abs_diff": mp.nstr(eq33_err, 6),
        "eq33_J0_B_UV": mp.nstr(J0 * B_UV, 10),
        "eq33_T_II": mp.nstr(T_II, 10),
        "eq33_R_I": mp.nstr(R_I, 10),
        "eq12_plancherel_chi5_sigma1_lhs": mp.nstr(lhs_planch, 10),
        "eq12_plancherel_chi5_sigma1_rhs": mp.nstr(rhs_planch, 10),
        "eq12_plancherel_abs_diff": mp.nstr(planch_err, 6),
    }


def check_attempt_2b_mechanisms() -> dict:
    beta = Fraction(7, 10)
    gamma = Fraction(1413, 100)
    im_lam = (gamma / 2) * (1 - beta / 2) - (beta / 2) * (gamma / 2)
    expected_im = (gamma / 2) * (1 - beta)
    require(im_lam == expected_im, f"Maass-Selberg Im(lambda) mismatch: {im_lam} != {expected_im}")

    # A complex coefficient makes the two orientations of the shift distinguishable.
    b = {1: 1, 2: 2, 5: mp.j}
    c_map: dict[int, mp.mpc] = {}
    for j, bj in b.items():
        for k, bk in b.items():
            c_map[j - k] = c_map.get(j - k, 0) + bj * mp.conj(bk)
    d_ord = 4
    t_val = mp.mpf("0.3")
    u_val = mp.mpf("2.7")
    C_direct = sum(
        c_map.get(l, 0) * mp.exp(-t_val * t_val * l * l - 1j * t_val * l * (u_val + 1))
        for l in range(-8, 9, d_ord)
    )

    def P_trig(th: mp.mpf) -> mp.mpf:
        z = mp.expj(th)
        q = sum(bv * (z ** k) for k, bv in b.items())
        return abs(q) ** 2

    def theta_ker(phi: mp.mpf) -> mp.mpf:
        return 1 + 2 * sum(
            mp.exp(-t_val * t_val * d_ord * d_ord * m * m) * mp.cos(d_ord * m * phi)
            for m in range(1, 25)
        )

    C_conv = (1 / (2 * mp.pi)) * mp.quad(lambda th: P_trig(th) * theta_ker(th + t_val * (u_val + 1)), [0, 2 * mp.pi])
    theta_err = abs(C_direct - C_conv)
    require(theta_err < mp.mpf("1e-20"), f"Jacobi theta convolution mismatch: {theta_err}")
    require(abs(mp.im(C_direct)) < mp.mpf("1e-20"), "Expected a real principal coefficient")
    require(C_conv > 0, "Expected strictly positive Jacobi theta leading coefficient")

    s_bn = mp.mpc("0.8", "1.2")
    vals = [1, 1j, -1j, -1]
    L5_val = mp.power(5, -s_bn) * sum(vals[r - 1] * mp.zeta(s_bn, mp.mpf(r) / 5) for r in range(1, 5))
    S_per = [0, 1, 1 + 1j, 1, 0]
    mellin_num = sum(
        S_per[N % 5] * (mp.power(N, -s_bn) - mp.power(N + 1, -s_bn)) / s_bn
        for N in range(1, 4001)
    )
    bn_err = abs(mellin_num - L5_val / s_bn)
    require(bn_err < mp.mpf("2e-3"), f"Twisted BN Mellin mismatch: {bn_err}")

    # A model point for the power-vector integral. No zero is assumed here.
    rho_off = mp.mpc("0.7", "1.2")
    norm_sq = mp.quad(lambda u: mp.exp(-u) * abs(mp.exp(-u * (mp.conj(rho_off) - 1))) ** 2, [0, mp.inf])
    exact_norm_sq = 1 / (2 * beta - 1)
    expected_norm_sq = mp.mpf(exact_norm_sq.numerator) / exact_norm_sq.denominator
    require(abs(norm_sq - expected_norm_sq) < mp.mpf("1e-18"), "Riesz norm mismatch")

    return {
        "maass_selberg_exact_fraction_im_lambda": str(im_lam),
        "jacobi_theta_t_nonzero_C_direct": mp.nstr(C_direct.real, 12),
        "jacobi_theta_t_nonzero_C_conv": mp.nstr(C_conv.real, 12),
        "jacobi_theta_abs_diff": mp.nstr(theta_err, 6),
        "twisted_bn_mellin_diff_M4000": mp.nstr(bn_err, 6),
        "bn_riesz_norm_sq_exact": str(exact_norm_sq),
        "bn_riesz_norm_sq_observed": mp.nstr(norm_sq, 10),
    }


def main() -> int:
    report = {
        "status": "PASS",
        "mpmath_version": mp.__version__,
        "working_precision_dps": mp.mp.dps,
        "artifact_custody": check_artifact_custody(),
        "vaughan_and_amplifier_exact": check_exact_vaughan_and_amplifier(),
        "attempt_2a_vaughan_poisson_and_plancherel": check_attempt_2a_vaughan_poisson_and_plancherel(),
        "attempt_2b_mechanisms": check_attempt_2b_mechanisms(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
