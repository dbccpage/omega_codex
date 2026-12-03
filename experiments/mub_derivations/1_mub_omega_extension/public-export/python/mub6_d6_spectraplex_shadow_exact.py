#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Round 3 core 1: the mixed fourth-MUB shadow in E, and a convex no-go.

Two EXACT results about the wall eigenspace E (the dim-3 e^{-iπ/12}
eigenspace of the triple's cycler, round 2), both verified in the same
float-free field arithmetic as the attainment certificate:

1. THE MIXED SHADOW.  The density matrix

       ρ* = (1/4) ŵ₀ŵ₀† + (1/2) ŵ₁ŵ₁† + (1/4) ŵ₂ŵ₂†

   (ŵ_k the joint (U,g)-eigenbasis of E, spectrum (1/4, 1/2, 1/4)) is
   EXACTLY unbiased to the entire triple: Tr(ρ* P) = 1/6 for all 18
   basis projectors P.  A mixed "fourth MUB element" exists inside E,
   while the max pure value is W = (88+3√6)/100 < 1 (attainment theorem
   + the global certificate mub6_global_wall_exact_certificate.py,
   independently checked by verify_global_certificate.py).  The d=6
   obstruction restricted to E is therefore purely a PURITY phenomenon.
   (Equivalently: the (1/4,1/2,1/4)-weighted average of the three
   eigenvector overlap profiles is the uniform distribution, exactly.)

2. CONVEX NO-GO.  Feasibility extends to density matrices as the
   concave functional Φ(ρ) = 1 − (6/5) Σ_j (Tr(ρP_j) − 1/6)², with
   f(v) = Φ(vv*).  Result 1 gives Φ(ρ*) = 1, so

       max over the E-spectraplex of Φ = 1  >  W,

   with gap EXACTLY 1 − W = (12 − 3√6)/100: the spectraplex/convex
   relaxation of the in-E wall is provably loose, and no naive convex
   duality (KKT-at-the-witness) certificate of the upper bound can
   exist.  The upper-bound lane genuinely needs pure-state (rank-1 /
   quartic SOS / interval) methods.  Recorded as a no-go so the lane
   does not re-walk this road.

3. THE WITNESS'S COMPRESSED GRADIENT SPECTRUM (bonus exact structure).
   At the round-2 witness v*, the gradient matrix A = Σ_j t_j P_j
   (t_j = p_j − 1/6) compresses on E to a 3×3 Hermitian M whose
   characteristic polynomial is EXACTLY

       (x + c)(x − μ)²,   c = (9 − √6)/60,   μ = (4 − √6)/40,

   i.e. the bottom eigenvalue is MINUS the profile value c and the
   witness sits in the doubly-degenerate top eigenspace (M Λ̂ᵀ = μ Λ̂ᵀ
   verified exactly through the coefficient Gram — no radical
   bookkeeping).  The degeneracy of the top eigenvalue is the exact
   fingerprint of the flat maximizer geometry seen by the ascent.

Discovery provenance: round-3 numeric KKT pre-check (the relaxation
came out loose with the unbiased ρ visible as diag(1/4,1/2,1/4) to
machine precision; the spectrum (−c, μ, μ) matched closed forms
instantly).  Everything below re-derives those facts exactly.
"""
from __future__ import annotations

import json
import math
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

from mub6_d6_wall_attainment_exact import (
    C1, Cyc, L1, N0, N1, N2, SQRT6, W0, W1, W2, _pos_quad,
    build_triple, coefficient_gram, cyc_to_l1,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "d6-spectraplex-shadow-exact-2026-06-11.json")

C_VAL_LOCAL = (Cyc.rat(9) - SQRT6) * Cyc.rat(Fraction(1, 60))
MU_VAL = (Cyc.rat(4) - SQRT6) * Cyc.rat(Fraction(1, 40))
SIXTH = Cyc.rat(Fraction(1, 6))


def main() -> int:
    triple = build_triple()
    eig = [W0, W1, W2]
    norms = [N0, N1, N2]
    inv_n = [n.inv() for n in norms]
    weights = [Cyc.rat(Fraction(1, 4)), Cyc.rat(Fraction(1, 2)),
               Cyc.rat(Fraction(1, 4))]

    # 0) re-assert the inherited eigenbasis facts locally (import-time trust
    #    hardening): norms, orthogonality, and the norm-product denesting
    for w, n_claim in zip(eig, norms):
        nn = Cyc()
        for x in w:
            nn = nn + x.conj() * x
        assert nn == n_claim, "eigenvector norm mismatch (local)"
    for i in range(3):
        for j in range(i + 1, 3):
            ip = Cyc()
            for x, y in zip(eig[i], eig[j]):
                ip = ip + x.conj() * y
            assert ip.is_zero(), "eigenvectors not orthogonal (local)"
    three_s6 = Cyc.rat(3) * SQRT6
    assert three_s6 * three_s6 == N0 * N1, "(3*sqrt6)^2 != N0*N1 (local)"

    # ---- 1) the mixed shadow: Tr(rho* P_j) = 1/6 for all 18 j, exactly ----
    checked = 0
    for cols in triple:
        for col in cols:
            total = Cyc()
            for k, w in enumerate(eig):
                ip = Cyc()
                for x, y in zip(col, w):
                    ip = ip + x.conj() * y
                total = total + weights[k] * (ip * ip.conj()) * inv_n[k]
            assert total == SIXTH, "mixed shadow not unbiased"
            checked += 1
    assert checked == 18

    # rho* is PSD with rational spectrum by construction (diagonal 1/4,1/2,1/4
    # in an exactly-orthogonal basis — norms/orthogonality certified in the
    # attainment module); trace = 1/4+1/2+1/4 = 1.
    print("EXACT: ρ* = diag(1/4, 1/2, 1/4) in the joint eigenbasis is")
    print("       unbiased to all 18 triple vectors — Tr(ρ*P) = 1/6 exactly.")

    # convex no-go: Φ(ρ*) = 1 − (6/5)·0 = 1; gap to W is (12−3√6)/100 exactly
    gap = Cyc.rat(1) - (Cyc.rat(88) + Cyc.rat(3) * SQRT6) * Cyc.rat(Fraction(1, 100))
    assert gap == (Cyc.rat(12) - Cyc.rat(3) * SQRT6) * Cyc.rat(Fraction(1, 100))
    assert _pos_quad(Fraction(12, 100), Fraction(-3, 100), 6), "gap not positive"
    print("EXACT: spectraplex relaxation gap = 1 − W = (12 − 3√6)/100 — convex")
    print("       duality cannot certify the in-E upper bound (no-go recorded).")

    # ---- 3) compressed gradient spectrum at the witness ------------------
    lam = coefficient_gram()
    # witness overlaps p_j exactly (recompute as in the attainment module)
    s_list, p_list = [], []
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
                    p = p + lam[k][l] * s[k].conj() * s[l]
            s_list.append(s)
            p_list.append(p)

    # M_kl = Σ_j t_j ⟨ŵ_k, col_j⟩⟨col_j, ŵ_l⟩ = Σ_j t_j conj(s_jk) s_jl /√(N_kN_l)
    # work UNNORMALIZED (drop the 1/√(N_kN_l)): Mu_kl = Σ_j t_j s̄_jk s_jl;
    # then M = D⁻¹ᐟ² Mu D⁻¹ᐟ² with D = diag(N_k).  Char-poly and eigen checks
    # are done on the normalized M via exact pairwise products:
    # M_kl·M_lm·… patterns — simplest: form M exactly using the same pairwise
    # denesting trick as the Gram: 1/√(N_kN_l) ∈ K for all pairs.
    inv_sqrt_pair = {}
    three_sqrt6_inv = (Cyc.rat(3) * SQRT6).inv()
    inv_sqrt_pair[(0, 1)] = L1(three_sqrt6_inv)          # 1/√(N0N1) = 1/(3√6)
    inv_sqrt_pair[(1, 2)] = L1(three_sqrt6_inv)
    inv_sqrt_pair[(0, 2)] = L1(N0.inv())                 # 1/√(N0N2) = 1/N0
    for k in range(3):
        inv_sqrt_pair[(k, k)] = L1(norms[k].inv())       # 1/√(N_k N_k) = 1/N_k

    sixth_l1 = L1(SIXTH)
    M = [[L1.rat(0)] * 3 for _ in range(3)]
    for j in range(18):
        t = p_list[j] - sixth_l1
        for k in range(3):
            for l in range(3):
                key = (min(k, l), max(k, l))
                M[k][l] = M[k][l] + t * s_list[j][k].conj() * s_list[j][l] * inv_sqrt_pair[key]

    # Hermitian check
    for k in range(3):
        for l in range(3):
            assert (M[k][l].conj() - M[l][k]).is_zero(), "M not Hermitian"

    # characteristic polynomial via exact symmetric invariants:
    tr = M[0][0] + M[1][1] + M[2][2]
    # sum of principal 2x2 minors
    m2 = (M[0][0] * M[1][1] - M[0][1] * M[1][0]
          + M[0][0] * M[2][2] - M[0][2] * M[2][0]
          + M[1][1] * M[2][2] - M[1][2] * M[2][1])
    det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
           - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
           + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    c_l1, mu_l1 = L1(C_VAL_LOCAL), L1(MU_VAL)
    # (x + c)(x − μ)² = x³ + (c − 2μ)x² + (μ² − 2cμ)x + cμ²
    assert (tr - (mu_l1 + mu_l1 - c_l1)).is_zero(), "trace ≠ 2μ − c"
    assert (m2 - (mu_l1 * mu_l1 - (c_l1 + c_l1) * mu_l1)).is_zero(), "m2 mismatch"
    assert (det + c_l1 * mu_l1 * mu_l1).is_zero(), "det ≠ −cμ²"
    # exact ordering: μ + c = (6−√6)/24 > 0 makes μ the TOP eigenvalue
    assert _pos_quad(Fraction(6, 24), Fraction(-1, 24), 6), "mu + c not positive"

    # witness in the top eigenspace: M ĉ = μ ĉ, where ĉ_k = λ_k √N_k are the
    # NORMALIZED-basis coordinates.  Radical-free form: M Λ̂ᵀ = μ Λ̂ᵀ with
    # Λ̂_kl = Λ_kl·√(N_k N_l) (all pairwise roots in K).
    three_sqrt6 = L1(Cyc.rat(3) * SQRT6)
    sqrt_pair = {(0, 1): three_sqrt6, (1, 2): three_sqrt6, (0, 2): L1(N0),
                 (0, 0): L1(N0), (1, 1): L1(N1), (2, 2): L1(N2)}

    def lam_hat_t(k: int, l: int) -> L1:
        key = (min(k, l), max(k, l))
        return lam[k][l].conj() * sqrt_pair[key]

    for k in range(3):
        for l in range(3):
            acc = L1.rat(0)
            for m in range(3):
                acc = acc + M[k][m] * lam_hat_t(m, l)
            assert (acc - mu_l1 * lam_hat_t(k, l)).is_zero(), "M Λ̂ᵀ ≠ μ Λ̂ᵀ"

    print("EXACT: char(M) = (x + c)(x − μ)², c = (9−√6)/60, μ = (4−√6)/40;")
    print("       the witness lies in the doubly-degenerate top eigenspace.")

    # ---- numeric cross-check (sanity only) --------------------------------
    import numpy as np
    Mn = np.array([[complex(M[k][l]) for l in range(3)] for k in range(3)])
    ev = np.linalg.eigvalsh(Mn)
    c_f = complex(C_VAL_LOCAL).real
    mu_f = complex(MU_VAL).real
    err = max(abs(ev[0] + c_f), abs(ev[1] - mu_f), abs(ev[2] - mu_f))
    print(f"\nNUMERIC CROSS-CHECK: eigenvalues {np.round(ev, 12)} vs (−c, μ, μ); "
          f"max |Δ| = {err:.2e}")
    assert err < 1e-12

    result = {
        "schema": "invariant_systems.mub6_d6_spectraplex_shadow_exact.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "results": {
            "mixed_shadow": ("rho* = (1/4,1/2,1/4) on the joint eigenbasis is exactly "
                             "unbiased to all 18 triple vectors: Tr(rho* P) = 1/6"),
            "purity_statement": ("mixed reaches 1 inside E exactly; the max pure value "
                                 "is W (attainment + the global certificate "
                                 "mub6_global_wall_exact_certificate.py, independently "
                                 "checked by verify_global_certificate.py) — the in-E "
                                 "obstruction is purity, now a theorem"),
            "convex_no_go": ("spectraplex relaxation gap = 1 - W = (12-3*sqrt6)/100 "
                             "exactly; convex duality cannot certify the in-E upper "
                             "bound — pure-state methods (SOS/interval) required"),
            "compressed_gradient_spectrum": ("char(M) = (x + c)(x - mu)^2 with "
                                             "c = (9-sqrt6)/60, mu = (4-sqrt6)/40; "
                                             "witness in the degenerate top eigenspace"),
        },
        "verification": {
            "arithmetic": "exact Fractions in Q(zeta_24)(sqrt5), reusing the attainment module field",
            "identities": ["local eigenbasis re-asserts (norms, orthogonality, denesting)",
                            "18 unbiasedness identities Tr(rho* P_j) = 1/6",
                            "gap > 0 and mu + c > 0 (exact ordered-field)",
                            "gap closed form", "M Hermitian",
                            "char-poly invariants tr/m2/det vs (x+c)(x-mu)^2",
                            "M Lambda^T = mu Lambda^T (witness eigen-membership)"],
        },
        "non_claims": [
            "no_statement_about_the_full_CP5_upper_bound",
            "in_E_pure_maximality_of_W_not_certified_here_round_2_proves_attainment_only",
            "the_no_go_applies_to_the_naive_spectraplex_relaxation_not_to_SOS_hierarchies",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"evidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
