#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Round 3 core 2: the conjugate shadow wall W' = (88 − 3√6)/100, exactly.

Galois transport of the round-2 witness.  The automorphism σ = σ₇ of
Q(ζ₂₄) (ζ ↦ ζ⁷) fixes ω = ζ⁸ and √2, and flips √3, √6, i.  It maps the
canonical triple {Z₂⊗Z₃, X₂⊗Q₀, Y₂⊗Q₁} to ITSELF as ray sets (verified
exactly below: each image column is a unimodular field phase times a
column of the same basis).  Because σ commutes with complex conjugation
(the Galois group of Q(ζ₂₄)/Q is abelian), transporting the witness
Gram Λ' = σ(Λ) over the transported eigenvectors w'_k = σ(w_k) yields a
genuine unit vector v' whose overlap profile is the σ-image of the
extremal profile — {σ(a), σ(a), σ(b), σ(b), σ(c), σ(c)} against every
basis — and whose feasibility is EXACTLY

    f(v') = σ(W) = W' = (88 − 3√6)/100 = 0.806515307716505… ,

NOTE: strictly above the product ceiling 4/5.  Moreover v' is an exact
STATIONARY point of f (a Galois shadow of the wall, conjecturally a
saddle — its index is measured in core 3), located exactly where the
round-2 closed form predicted a second critical value.

This module also upgrades the witness's FULL-SPACE stationarity from
60-digit numerics (round 2) to an exact identity: with A = Σ_j t_j P_j
(t_j = p_j − 1/6) and μ = (4−√6)/40,

    ‖(A − μ)v*‖² = Σ_kl Λ_kl ⟨(A−μ)w_k, (A−μ)w_l⟩ = 0   exactly,

(radical-free through the Gram), and the same identity for v' with
μ' = σ(μ) = (4+√6)/40.  Positivity of the transported Gram diagonal is
re-proved exactly (σ is not order-preserving, so this is not automatic):
σ(n_c) = (7−2√6)/20 > 0, σ(N₀) = 3(3−√3) > 0, σ(n_a)+σ(n_b) =
(13+2√6)/20 > 0, σ(n_a)σ(n_b) = ((1−√6)/20)² > 0.

Everything is exact Fraction arithmetic in Q(ζ₂₄)(√5), reusing the
attainment module's field classes; numerics appear only in a clearly
separated sanity stage.
"""
from __future__ import annotations

import json
import math
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

from mub6_d6_wall_attainment_exact import (
    C1, Cyc, L1, N0, N1, N2, SQRT2, SQRT3, SQRT6, W0, W1, W2,
    _pos_quad, build_triple, coefficient_gram, cyc_to_l1,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "d6-w-prime-galois-shadow-2026-06-11.json")

SIXTH = Cyc.rat(Fraction(1, 6))


# ---------------------------------------------------------------------------
# σ₇: ζ ↦ ζ⁷ on Q(ζ₂₄), extended to L1 by √5 ↦ √5
# ---------------------------------------------------------------------------

def sigma_cyc(c: Cyc) -> Cyc:
    out = Cyc()
    for k, x in enumerate(c.a):
        if x:
            out = out + Cyc([x * y for y in Cyc.zeta(7 * k).a])
    return out


def sigma_l1(e: L1) -> L1:
    return L1(sigma_cyc(e.p), sigma_cyc(e.q))


def main() -> int:
    triple = build_triple()
    eig = [W0, W1, W2]
    lam = coefficient_gram()

    # σ sanity: field action
    assert sigma_cyc(SQRT2) == SQRT2
    assert sigma_cyc(SQRT3) == -SQRT3
    assert sigma_cyc(SQRT6) == -SQRT6
    assert sigma_cyc(Cyc.zeta(8)) == Cyc.zeta(8)          # ω fixed
    assert sigma_cyc(Cyc.zeta(6)) == -Cyc.zeta(6)         # i ↦ −i
    # σ commutes with complex conjugation (abelian Galois group) — spot exact
    for k in range(8):
        z = Cyc.zeta(k)
        assert sigma_cyc(z.conj()) == sigma_cyc(z).conj()

    # ---- 1) σ stabilizes each basis ray-wise, exactly --------------------
    perms = []
    for bi, cols in enumerate(triple):
        perm = []
        for ci, col in enumerate(cols):
            img = [sigma_cyc(x) for x in col]
            hit = None
            for cj, other in enumerate(cols):
                # phase = <other, img> (unit if img ∝ other); then check equality
                ph = Cyc()
                for x, y in zip(other, img):
                    ph = ph + x.conj() * y
                ok = all((img[i] - ph * other[i]).is_zero() for i in range(6))
                if ok:
                    assert (ph * ph.conj()) == C1, "phase not unimodular"
                    hit = cj
                    break
            assert hit is not None, f"σ breaks basis {bi} column {ci}"
            perm.append(hit)
        assert sorted(perm) == list(range(6)), f"σ not a permutation on basis {bi}"
        perms.append(perm)

    print("EXACT: σ₇ maps every basis of the triple to itself as rays")
    print(f"       (column permutations {perms})")

    # ---- 2) transported witness: Λ' = σ(Λ) over w'_k = σ(w_k) ------------
    lam_p = [[sigma_l1(lam[k][l]) for l in range(3)] for k in range(3)]
    eig_p = [[sigma_cyc(x) for x in w] for w in eig]
    norms_p = []
    for w in eig_p:
        n = Cyc()
        for x in w:
            n = n + x.conj() * x
        norms_p.append(n)
    # σ swaps the norm values: σ(3(3+√3)) = 3(3−√3)
    assert norms_p[0] == N1 and norms_p[1] == N0 and norms_p[2] == N1
    # orthogonality survives σ
    for i in range(3):
        for j in range(i + 1, 3):
            ip = Cyc()
            for x, y in zip(eig_p[i], eig_p[j]):
                ip = ip + x.conj() * y
            assert ip.is_zero()

    # Gram conditions for Λ': Hermitian, positive diagonal, rank 1
    for k in range(3):
        for l in range(3):
            assert (lam_p[k][l].conj() - lam_p[l][k]).is_zero()
    for k in range(3):
        assert (lam_p[k][k].conj() - lam_p[k][k]).is_zero()
    # exact positivity of the transported data (σ is NOT order-preserving):
    # σ(N0) = 3(3−√3) > 0, σ(N1) = 3(3+√3) > 0 (swap), and for the moduli:
    # σ(n_c) = (7−2√6)/20 > 0; σ(n_a)+σ(n_b) = (13+2√6)/20 > 0;
    # σ(n_a)σ(n_b) = ((1−√6)/20)², the square of a real nonzero.
    assert _pos_quad(Fraction(9), Fraction(-3), 3)
    assert _pos_quad(Fraction(9), Fraction(3), 3)
    assert _pos_quad(Fraction(7, 20), Fraction(-1, 10), 6)
    assert _pos_quad(Fraction(13, 20), Fraction(1, 10), 6)
    one_minus = L1((C1 - SQRT6) * Cyc.rat(Fraction(1, 20)))
    assert not one_minus.is_zero() and (one_minus.conj() - one_minus).is_zero()
    # diag entries are σ(n_x)/σ(N_k); tie them to the σ'd quantities:
    n_b_p = lam_p[0][0] * L1(norms_p[0])
    n_c_p = lam_p[1][1] * L1(norms_p[1])
    n_a_p = lam_p[2][2] * L1(norms_p[2])
    assert (n_a_p + n_b_p + n_c_p) == L1.rat(1), "transported moduli don't sum to 1"
    assert (n_c_p - L1((Cyc.rat(7) - Cyc.rat(2) * SQRT6) * Cyc.rat(Fraction(1, 20)))).is_zero()
    assert (n_a_p * n_b_p - one_minus * one_minus).is_zero()
    assert ((n_a_p + n_b_p)
            - L1((Cyc.rat(13) + Cyc.rat(2) * SQRT6) * Cyc.rat(Fraction(1, 20)))).is_zero()
    # rank-1: minors + phase coherence + nonzero off-diagonals
    for k in range(3):
        for l in range(k + 1, 3):
            assert (lam_p[k][l] * lam_p[k][l].conj()
                    - lam_p[k][k] * lam_p[l][l]).is_zero()
    assert (lam_p[0][1] * lam_p[1][2] - lam_p[0][2] * lam_p[1][1]).is_zero()
    assert not lam_p[0][1].is_zero() and not lam_p[0][2].is_zero()

    # ---- 3) overlaps of v' and f(v') = W' exactly -------------------------
    a_p = sigma_cyc((Cyc.rat(21) + Cyc.rat(6) * SQRT2 - Cyc.rat(3) * SQRT3 + SQRT6)
                    * Cyc.rat(Fraction(1, 120)))
    b_p = sigma_cyc((Cyc.rat(21) - Cyc.rat(6) * SQRT2 + Cyc.rat(3) * SQRT3 + SQRT6)
                    * Cyc.rat(Fraction(1, 120)))
    c_p = sigma_cyc((Cyc.rat(9) - SQRT6) * Cyc.rat(Fraction(1, 60)))
    claimed = {0: a_p, 1: b_p, 2: c_p}

    t_list, s_all = [], []
    for bi, cols in enumerate(triple):
        counts = {0: 0, 1: 0, 2: 0}
        for col in cols:
            s = []
            for w in eig_p:
                ip = Cyc()
                for x, y in zip(col, w):
                    ip = ip + x.conj() * y
                s.append(cyc_to_l1(ip))
            p = L1.rat(0)
            for k in range(3):
                for l in range(3):
                    p = p + lam_p[k][l] * s[k].conj() * s[l]
            match = None
            for key, val in claimed.items():
                if (p - cyc_to_l1(val)).is_zero():
                    match = key
                    break
            assert match is not None, "transported overlap ∉ σ{a,b,c}"
            counts[match] += 1
            t_list.append(p - L1(SIXTH))
            s_all.append(s)
        assert counts == {0: 2, 1: 2, 2: 2}, "transported profile not democratic"

    ssum = Cyc()
    for val in (a_p, b_p, c_p):
        d = val - SIXTH
        ssum = ssum + d * d
    f_prime = Cyc.rat(1) - Cyc.rat(Fraction(36, 5)) * ssum
    w_prime = (Cyc.rat(88) - Cyc.rat(3) * SQRT6) * Cyc.rat(Fraction(1, 100))
    assert f_prime == w_prime, "f(v') ≠ (88−3√6)/100"
    # strictly above the product ceiling 4/5: W' − 4/5 = (8−3√6)/100 > 0
    assert _pos_quad(Fraction(8, 100), Fraction(-3, 100), 6)
    print("EXACT: transported witness v' exists with democratic profile σ{a,b,c}")
    print("       and f(v') = (88−3√6)/100 = W' — strictly above 4/5.")

    # ---- 4) FULL stationarity, exactly, for BOTH critical points ---------
    def stationarity_residual_sq(eigv, lam_m, t_per_col, mu: Cyc) -> L1:
        """‖(A−μ)v‖² = Σ_kl Λ_kl ⟨(A−μ)w_k, (A−μ)w_l⟩ with A = Σ t_j P_j.

        t_per_col are L1 (they are Cyc-valued in fact); compute the 6×6
        matrix A−μI over L1, its square via matrix products against w's.
        """
        cols = [c for B in triple for c in B]
        # build (A − μI) as 6×6 L1
        amu = [[L1.rat(0)] * 6 for _ in range(6)]
        for j, col in enumerate(cols):
            t = t_per_col[j]
            for i in range(6):
                for m in range(6):
                    amu[i][m] = amu[i][m] + t * cyc_to_l1(col[i] * col[m].conj())
        mu_l = cyc_to_l1(mu)
        for i in range(6):
            amu[i][i] = amu[i][i] - mu_l
        # u_k = (A−μ) w_k ; B_kl = <u_k, u_l>
        u = []
        for w in eigv:
            u.append([sum((amu[i][m] * cyc_to_l1(w[m]) for m in range(6)),
                          L1.rat(0)) for i in range(6)])
        total = L1.rat(0)
        for k in range(3):
            for l in range(3):
                bkl = L1.rat(0)
                for i in range(6):
                    bkl = bkl + u[k][i].conj() * u[l][i]
                total = total + lam_m[k][l] * bkl
        return total

    # witness v*: t_j from the round-2 profile, μ = (4−√6)/40
    lam0 = coefficient_gram()
    t_star = []
    for cols in triple:
        for col in cols:
            s = []
            for w in eig:
                ip = Cyc()
                for x, y in zip(col, w):
                    ip = ip + x.conj() * y
                s.append(cyc_to_l1(ip))
            p = L1.rat(0)
            for k in range(3):
                for l in range(3):
                    p = p + lam0[k][l] * s[k].conj() * s[l]
            t_star.append(p - L1(SIXTH))
    mu_star = (Cyc.rat(4) - SQRT6) * Cyc.rat(Fraction(1, 40))
    res_star = stationarity_residual_sq(eig, lam0, t_star, mu_star)
    assert res_star.is_zero(), "v* full stationarity fails"

    mu_prime = (Cyc.rat(4) + SQRT6) * Cyc.rat(Fraction(1, 40))
    res_prime = stationarity_residual_sq(eig_p, lam_p, t_list, mu_prime)
    assert res_prime.is_zero(), "v' full stationarity fails"
    print("EXACT: full-space stationarity ‖(A−μ)v‖² = 0 for v* (μ = (4−√6)/40)")
    print("       and for v' (μ' = (4+√6)/40) — both critical points certified.")

    # ---- numeric sanity ----------------------------------------------------
    print(f"\nNUMERIC: W' = {complex(w_prime).real:.15f}; transported moduli "
          f"{[round(abs(complex(x)), 9) for x in (n_b_p, n_c_p, n_a_p)]}")

    result = {
        "schema": "invariant_systems.mub6_d6_w_prime_galois_shadow.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "results": {
            "sigma_action": "zeta -> zeta^7 fixes omega, sqrt2; flips sqrt3, sqrt6, i; stabilizes every basis ray-wise (exact permutations recorded)",
            "w_prime_critical_point": ("exact stationary v' with democratic profile "
                                       "sigma{a,b,c} and f(v') = (88-3*sqrt6)/100, "
                                       "strictly above the product ceiling 4/5"),
            "full_stationarity_upgrade": ("||(A-mu)v||^2 = 0 verified exactly for the "
                                          "round-2 witness (mu=(4-sqrt6)/40) and the "
                                          "shadow (mu'=(4+sqrt6)/40)"),
        },
        "verification": {
            "arithmetic": "exact Fractions in Q(zeta_24)(sqrt5)",
            "identities": ["sigma field action", "sigma/conjugation commutation",
                            "18 ray-stabilization identities with unimodular phases",
                            "transported Gram: Hermitian + exact positivity + rank-1",
                            "18 transported overlaps in sigma{a,b,c}, counts 2/2/2",
                            "f(v') = W' closed form", "W' - 4/5 > 0 (exact)",
                            "full stationarity residuals zero for v* and v'"],
        },
        "non_claims": [
            "the_index_of_v_prime_saddle_vs_max_is_measured_numerically_in_core_3_not_here",
            "no_claim_that_W_prime_is_the_second_largest_critical_value",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"evidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
