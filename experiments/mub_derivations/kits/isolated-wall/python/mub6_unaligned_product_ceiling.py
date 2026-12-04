#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""THE UNALIGNED (CONDITIONED) PRODUCT CEILING — lemma found and proven.

Round 6 observed that T1 — the INDIRECT product triple of C^6 (McNulty–
Weigert Eq. 40, third basis |0_y⟩⊗H_y ∪ |1_y⟩⊗H_w) — empirically obeys the
same product-constrained ceiling 4/5 as the aligned triple T0, although the
PRODUCT_CEILING_LAW theorem hypothesis (ALIGNED direct products A_i ⊗ B_i)
fails for T1.  This module states and proves the missing lemma, exhibits the
EXACT attainment set, and verifies everything in exact arithmetic (sympy,
Q(i,√2,√3)) plus float64 replays.

THEOREM (conditioned-product ceiling).  Let d = a·b and let M_1, …, M_k be
pairwise mutually unbiased bases of C^d = C^a ⊗ C^b, each of CONDITIONED
product form

    M_i = { a_j^{(i)} ⊗ b  :  j = 1..a,  b ∈ B_{i,j} },

where A_i = {a_j^{(i)}} is an orthonormal basis of C^a and each B_{i,j} is
an orthonormal basis of C^b that may DEPEND on the A-outcome j (j-independent
B_{i,j} = the aligned/direct case).  If k = a+1 and {A_1, …, A_{a+1}} is a
COMPLETE MUB chain of C^a, then for every product unit vector v = α ⊗ β:

    (i)  f(α⊗β) ≤ (d − a)/(d − 1);
    (ii) equality holds iff β is unbiased to EVERY conditional basis B_{i,j}
         whose conditioning outcome α touches (⟨a_j^{(i)}, α⟩ ≠ 0).

PROOF.  Write q_j^{(i)} = |⟨a_j^{(i)}, α⟩|², r_l^{(i,j)} = |⟨b_l^{(i,j)}, β⟩|²,
R_{ij} = Σ_l (r_l^{(i,j)})² ≥ 1/b (the collision floor), and
Q_i = Σ_j (q_j^{(i)})².  The outcome distribution of α⊗β against M_i is
p_{jl} = q_j r_l^{(j)}, so per conditioning branch (i,j), using Σ_l r_l = 1:

    Σ_l (q_j r_l − 1/d)² = q_j² R_{ij} − 2 q_j/d + b/d².

Summing over j (Σ_j q_j = 1, ab/d² = 1/d) and then over i:

    S(α⊗β) := Σ_i Σ_{jl} (p_{jl}^{(i)} − 1/d)²
            = Σ_i Σ_j q_j^{(i)2} R_{ij}  −  k/d
            ≥ (1/b) Σ_i Q_i  −  k/d                            [R_{ij} ≥ 1/b]
            = 2/b − (a+1)/(ab)                                  [see below]
            = (a − 1)/d,

where Σ_{i=1}^{a+1} Q_i = 2 is the Ivanovic / Wootters–Fields purity identity
for the COMPLETE A-chain (PRODUCT_CEILING_LAW.md Lemma 2).  By the
feasibility identity (Lemma 1 there), f = 1 − S/(1 − 1/d), so

    f(α⊗β) ≤ 1 − (a−1)/(d−1) = (d − a)/(d − 1).

Each slack term q_j^{(i)2}(R_{ij} − 1/b) ≥ 0 individually, so equality holds
iff R_{ij} = 1/b whenever q_j^{(i)} > 0 — statement (ii).  ∎

The ALIGNED theorem of PRODUCT_CEILING_LAW.md is the special case B_{i,j}
independent of j.  The key mechanism for the conditioned case: the indirect
basis SPENDS one A-chain basis (for T1: the qubit y-basis) as conditioning,
and its non-uniformity contribution splits as Σ_j q_j² R_{ij} — but the
COEFFICIENTS q_j² still recombine into Q_i, so the complete-chain tiling
Σ Q_i = 2 closes the bound exactly as in the aligned case.  Alignment was
never needed; only A-side completeness is.

COROLLARY (T1, exact attainment).  For T1 = {Z2⊗Jz; X2⊗Jx; |0_y⟩⊗H_y ∪
|1_y⟩⊗H_w} the ceiling is (6−2)/(6−1) = 4/5, and it is ATTAINED on exactly
SIX rays:

    |0_y⟩ ⊗ (H_w column m)   and   |1_y⟩ ⊗ (H_y column m),   m = 0,1,2.

PROOF.  The four qutrit bases {Jz, Jx, H_y, H_w} form a COMPLETE MUB chain
of C³ (the pair (H_y, H_w) is mutually unbiased — verified exactly below; the
other five pairs are forced by T1's own MU relations).  Equality in (ii)
requires β unbiased to Jz and Jx (both conditioning branches of bases 0, 1
are touched by every α), plus H_y if s := |⟨0_y, α⟩|² > 0 and H_w if s < 1.
β unbiased to all four is impossible: the complete-chain identity in C³
gives Σ Q = 2 ≠ 4/3.  Hence s ∈ {0,1}: α is a y-basis vector.  For s = 1,
β must be unbiased to {Jz, Jx, H_y}, so Q(Jz) = Q(Jx) = Q(H_y) = 1/3 and the
identity forces Q(H_w) = 2 − 1 = 1, i.e. β is a point mass — an H_w column.
(s = 0 symmetrically gives H_y columns.)  Conversely each of the six rays
satisfies (ii).  ∎

Contrast with T0: the aligned triple attains its 4/5 on a MANIFOLD
(arbitrary α ⊗ unbiased β); T1's attainment set is FINITE (6 rays).  That is
why round 6's product-constrained ascent on T1 found the plateau rarely
(18/256 within 1e-6) and stalled at 0.7999999998645 — a lower bound now
replaced by exact attainment.

This module verifies, in EXACT arithmetic over Q(i,√2,√3):
  1. T1 is an orthonormal pairwise-MU triple (closing the float gates);
  2. {Jz, Jx, H_y, H_w} is a complete qutrit MUB chain (the H_y–H_w pair);
  3. all six rays attain f = 4/5 EXACTLY (S = 1/6 exactly);
  4. the equality bookkeeping at the witness: Q(Z2)=Q(X2)=1/2, s=1,
     R(Jz)=R(Jx)=R(H_y)=1/3, R(H_w)=1, and Lemma-2 instances Σ Q = 2 on
     both factor chains;
and at float64: the decomposition identity S = Σ q² R − k/d on random
product vectors, a 20000-sample product sweep + frozen-seed product-manifold
ascent staying ≤ 4/5, and strictness under perturbation off the attainment
rays.  Evidence JSON; sampled sweeps are lower-bound probes — the theorem
itself is the docstring proof, machine-checked at its claims.
"""
from __future__ import annotations

import json
import math
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from mub6_projector_polytope_wall_study import Room
from mub6_t1_wall_study import build_t1_np, lemma1_feasibility_np

try:
    import sympy as sp
    HAVE_SYMPY = True
except ImportError:  # pragma: no cover — run under the nix sympy shell
    HAVE_SYMPY = False

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "unaligned-product-ceiling-2026-06-12.json")

RNG = np.random.default_rng(26061201)  # frozen seed — replayable
D = 6
CEILING = 0.8                          # (d−a)/(d−1) = 4/5 at (a,b) = (2,3)


# ---------------------------------------------------------------------------
# exact stage: T1, the complete qutrit chain, and the six attainment rays
# ---------------------------------------------------------------------------

def _exact_t1():
    """T1 and its ingredient bases in exact Q(i,√2,√3) arithmetic.
    ω = (−1 + i√3)/2 keeps every entry a closed surd (fast exact expand)."""
    I = sp.I
    w = sp.Rational(-1, 2) + I * sp.sqrt(3) / 2          # e^{2πi/3}
    s2 = 1 / sp.sqrt(2)
    s3 = 1 / sp.sqrt(3)
    wp = [sp.Integer(1), w, sp.expand(w * w)]

    y0 = [s2, I * s2]
    y1 = [s2, -I * s2]
    z2 = [[sp.Integer(1), sp.Integer(0)], [sp.Integer(0), sp.Integer(1)]]
    x2 = [[s2, s2], [s2, -s2]]
    Jz = [[sp.Integer(1 if j == m else 0) for m in range(3)]
          for j in range(3)]
    Jx = [[wp[(j * m) % 3] * s3 for m in range(3)] for j in range(3)]
    hy_exp = [[0, 0, 0], [1, 2, 0], [1, 0, 2]]          # Eq. (16) rows j
    hw_exp = [[0, 0, 0], [2, 0, 1], [2, 1, 0]]          # Eq. (17) rows j
    Hy = [[wp[hy_exp[j][m]] * s3 for m in range(3)] for j in range(3)]
    Hw = [[wp[hw_exp[j][m]] * s3 for m in range(3)] for j in range(3)]

    def col(mat, m):
        return [mat[j][m] for j in range(len(mat))]

    def kron(a2, b3):
        return [a2[j2] * b3[j3] for j2 in range(2) for j3 in range(3)]

    b0 = [kron(col(z2, m2), col(Jz, m3)) for m2 in range(2) for m3 in range(3)]
    b1 = [kron(col(x2, m2), col(Jx, m3)) for m2 in range(2) for m3 in range(3)]
    b2 = ([kron(y0, col(Hy, m)) for m in range(3)]
          + [kron(y1, col(Hw, m)) for m in range(3)])
    qutrit = {"Jz": Jz, "Jx": Jx, "Hy": Hy, "Hw": Hw}
    return [b0, b1, b2], qutrit, (y0, y1)


def _ip_exact(u, v):
    return sp.expand(sum(sp.conjugate(a) * b for a, b in zip(u, v)))


def _p_exact(u, v):
    ip = _ip_exact(u, v)
    return sp.expand(ip * sp.conjugate(ip))


def _is0(expr) -> bool:
    e = sp.expand(expr)
    if e == 0:
        return True
    e = sp.simplify(e)
    return e == 0 or e.equals(0) is True


def exact_stage() -> dict:
    t1, qutrit, (y0, y1) = _exact_t1()

    # 1. T1 exact: orthonormal bases, pairwise mutually unbiased at 1/6
    for cols in t1:
        for m in range(D):
            for mm in range(m, D):
                target = 1 if m == mm else 0
                assert _is0(_ip_exact(cols[m], cols[mm]) - target), \
                    "T1 orthonormality broken (exact)"
    for b1 in range(3):
        for b2 in range(b1 + 1, 3):
            for m in range(D):
                for mm in range(D):
                    assert _is0(_p_exact(t1[b1][m], t1[b2][mm])
                                - sp.Rational(1, 6)), \
                        "T1 mutual unbiasedness broken (exact)"

    # 2. {Jz, Jx, Hy, Hw} is a complete qutrit MUB chain (exact, all pairs)
    names = ["Jz", "Jx", "Hy", "Hw"]
    for i in range(4):
        for j in range(i + 1, 4):
            A, B = qutrit[names[i]], qutrit[names[j]]
            for m in range(3):
                for mm in range(3):
                    u = [A[r][m] for r in range(3)]
                    v = [B[r][mm] for r in range(3)]
                    assert _is0(_p_exact(u, v) - sp.Rational(1, 3)), \
                        f"{names[i]}–{names[j]} not unbiased (exact)"

    # 3. the six rays attain f = 4/5 exactly: S = Σ(p−1/6)² = 1/6
    def kron(a2, b3col):
        return [a2[j2] * b3col[j3] for j2 in range(2) for j3 in range(3)]

    rays = ([("y0xHw", kron(y0, [qutrit["Hw"][r][m] for r in range(3)]), m)
             for m in range(3)]
            + [("y1xHy", kron(y1, [qutrit["Hy"][r][m] for r in range(3)]), m)
               for m in range(3)])
    attain = []
    for label, v, m in rays:
        S = sp.Integer(0)
        for cols in t1:
            for u in cols:
                S += sp.expand((_p_exact(u, v) - sp.Rational(1, 6)) ** 2)
        assert _is0(S - sp.Rational(1, 6)), f"{label}_{m}: S ≠ 1/6 (exact)"
        # f = 1 − S/(1−1/6) = 1 − (1/6)/(5/6) = 4/5
        attain.append(f"{label}_{m}")

    # 4. equality bookkeeping at the witness α = |0_y⟩, β = Hw column 0
    beta = [qutrit["Hw"][r][0] for r in range(3)]
    Qs = {}
    for nm in names:
        Qs[nm] = sp.expand(sum(
            _p_exact([qutrit[nm][r][mm] for r in range(3)], beta) ** 2
            for mm in range(3)))
    assert _is0(Qs["Jz"] - sp.Rational(1, 3))
    assert _is0(Qs["Jx"] - sp.Rational(1, 3))
    assert _is0(Qs["Hy"] - sp.Rational(1, 3))
    assert _is0(Qs["Hw"] - 1)
    assert _is0(sum(Qs.values()) - 2)            # Lemma-2 instance (a = 3)
    # qubit side: α = |0_y⟩ has Q(Z) = Q(X) = 1/2, Q(Y) = 1; Σ = 2
    qz = sum(_p_exact([sp.Integer(1 if r == mm else 0) for r in range(2)],
                      y0) ** 2 for mm in range(2))
    s2 = 1 / sp.sqrt(2)
    xcols = [[s2, s2], [s2, -s2]]
    qx = sum(_p_exact([xcols[r][mm] for r in range(2)], y0) ** 2
             for mm in range(2))
    qy = (_p_exact(y0, y0) ** 2 + _p_exact(y1, y0) ** 2)
    assert _is0(qz - sp.Rational(1, 2)) and _is0(qx - sp.Rational(1, 2))
    assert _is0(qy - 1) and _is0(qz + qx + qy - 2)

    return {
        "arithmetic": "sympy exact over Q(i, sqrt2, sqrt3); "
                      "omega = (-1+i*sqrt3)/2",
        "t1_orthonormal_exact": True,
        "t1_pairwise_mu_exact": True,
        "qutrit_chain_complete_exact": {
            "bases": names,
            "all_pairs_unbiased_at_1_3": True,
            "note": "the Hy–Hw pair is the one NOT implied by T1's own MU "
                    "relations — it closes the complete chain of C^3",
        },
        "attainment_rays_exact": {
            "rays": attain,
            "S_equals_1_6_exact": True,
            "f_equals_4_5_exact": True,
            "count": 6,
            "structure": "|0_y> x (Hw col m) and |1_y> x (Hy col m) — the "
                         "y-pole conditions the OPPOSITE Hadamard, and the "
                         "complete-chain identity forces beta to be a basis "
                         "vector of the remaining (untouched) basis",
        },
        "equality_bookkeeping_exact": {
            "beta_collisions": {k: str(sp.nsimplify(v))
                                for k, v in Qs.items()},
            "alpha_collisions": {"Z": "1/2", "X": "1/2", "Y": "1"},
            "lemma2_sums_equal_2": True,
        },
    }


# ---------------------------------------------------------------------------
# float64 stage: decomposition identity, sweeps, strictness
# ---------------------------------------------------------------------------

def _t1_factors_np():
    import cmath
    w = cmath.exp(2j * math.pi / 3)
    s2, s3 = 1 / math.sqrt(2), 1 / math.sqrt(3)
    y0 = np.array([1, 1j]) * s2
    y1 = np.array([1, -1j]) * s2
    X2 = np.array([[1, 1], [1, -1]]) * s2
    Jx = np.array([[w ** (j * m) for m in range(3)]
                   for j in range(3)]) * s3
    Hy = np.array([[1, 1, 1], [w, w ** 2, 1], [w, 1, w ** 2]]) * s3
    Hw = np.array([[1, 1, 1], [w ** 2, 1, w], [w ** 2, w, 1]]) * s3
    return y0, y1, X2, Jx, Hy, Hw


def float64_stage(room: Room, t1: list[np.ndarray]) -> dict:
    y0, y1, X2, Jx, Hy, Hw = _t1_factors_np()

    # decomposition identity S = Q0 R0 + Q1 R1 + s²Ry + (1−s)²Rw − 1/2
    id_gap = 0.0
    for _ in range(64):
        a = RNG.standard_normal(2) + 1j * RNG.standard_normal(2)
        b = RNG.standard_normal(3) + 1j * RNG.standard_normal(3)
        a /= np.linalg.norm(a)
        b /= np.linalg.norm(b)
        v = np.kron(a, b)
        S_direct = sum(float(np.sum((np.abs(B.conj().T @ v) ** 2 - 1 / 6) ** 2))
                       for B in t1)
        Q0 = float(np.sum(np.abs(a) ** 4))
        Q1 = float(np.sum(np.abs(X2.conj().T @ a) ** 4))
        s = abs(np.vdot(y0, a)) ** 2
        R0 = float(np.sum(np.abs(b) ** 4))
        R1 = float(np.sum(np.abs(Jx.conj().T @ b) ** 4))
        Ry = float(np.sum(np.abs(Hy.conj().T @ b) ** 4))
        Rw = float(np.sum(np.abs(Hw.conj().T @ b) ** 4))
        S_form = Q0 * R0 + Q1 * R1 + s * s * Ry + (1 - s) ** 2 * Rw - 0.5
        id_gap = max(id_gap, abs(S_direct - S_form))
    assert id_gap < 1e-12, "decomposition identity broken at float64"

    # random product sweep: never above the ceiling
    sweep_max = -1.0
    for _ in range(20000):
        a = RNG.standard_normal(2) + 1j * RNG.standard_normal(2)
        b = RNG.standard_normal(3) + 1j * RNG.standard_normal(3)
        v = np.kron(a / np.linalg.norm(a), b / np.linalg.norm(b))
        sweep_max = max(sweep_max, room.feasibility(v))
    assert sweep_max <= CEILING + 1e-12

    # product-manifold ascent (frozen seed, this module's RNG)
    from mub6_t1_wall_study import ascend_product_seeded
    ascent_max = -1.0
    for _ in range(128):
        v0 = RNG.standard_normal(D) + 1j * RNG.standard_normal(D)
        _, val = ascend_product_seeded(room, v0)
        ascent_max = max(ascent_max, val)
    assert ascent_max <= CEILING + 1e-12

    # the exact rays at float64
    ray_vals = ([room.feasibility(np.kron(y0, Hw[:, m])) for m in range(3)]
                + [room.feasibility(np.kron(y1, Hy[:, m])) for m in range(3)])
    ray_gap = max(abs(v - CEILING) for v in ray_vals)
    assert ray_gap < 5e-15, "exact rays do not attain 4/5 at float64"

    # strictness off the attainment set
    thetas = [0.02, 0.1, 0.3, math.pi / 4, math.pi / 2 - 0.1]
    alpha_perturb = []
    for th in thetas:
        a = math.cos(th) * y0 + math.sin(th) * y1
        f = room.feasibility(np.kron(a, Hw[:, 0]))
        alpha_perturb.append({"theta": round(th, 6),
                              "f": round(f, 15),
                              "below_ceiling": bool(f < CEILING - 1e-15)})
    eps_list = [1e-2, 1e-1, 0.4]
    beta_perturb = []
    for eps in eps_list:
        b = Hw[:, 0] + eps * Hw[:, 1]
        b /= np.linalg.norm(b)
        f = room.feasibility(np.kron(y0, b))
        beta_perturb.append({"eps": eps, "f": round(f, 15),
                             "below_ceiling": bool(f < CEILING - 1e-15)})
    assert all(x["below_ceiling"] for x in alpha_perturb + beta_perturb)

    return {
        "decomposition_identity_max_gap": id_gap,
        "random_product_sweep": {"samples": 20000,
                                 "max": sweep_max,
                                 "ceiling_minus_max": CEILING - sweep_max},
        "product_manifold_ascent": {"restarts": 128,
                                    "max": ascent_max,
                                    "minus_4_over_5": ascent_max - CEILING},
        "exact_rays_at_float64": {"values": [round(v, 15) for v in ray_vals],
                                  "max_abs_gap_to_4_5": ray_gap},
        "strictness_probes": {"alpha_off_pole": alpha_perturb,
                              "beta_off_column": beta_perturb},
    }


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main() -> int:
    if not HAVE_SYMPY:
        print("sympy is required: run under the nix sympy shell\n"
              "  nix shell --impure --expr '(builtins.getFlake \"nixpkgs\")."
              "legacyPackages.x86_64-linux.python3.withPackages "
              "(ps: [ ps.numpy ps.sympy ])' -c python3 ...")
        return 1

    t1 = build_t1_np()
    room = Room(6, t1, "d=6 after T1 (McNulty-Weigert indirect product)")

    print("exact stage (sympy, Q(i,sqrt2,sqrt3)) ...")
    exact = exact_stage()
    print("  T1 exact ON+MU: ok")
    print("  {Jz,Jx,Hy,Hw} complete qutrit MUB chain: ok (Hy-Hw closes it)")
    print("  six rays attain f = 4/5 EXACTLY: "
          + ", ".join(exact["attainment_rays_exact"]["rays"]))

    print("\nfloat64 stage ...")
    f64 = float64_stage(room, t1)
    print(f"  decomposition identity max gap: "
          f"{f64['decomposition_identity_max_gap']:.2e}")
    print(f"  20000-sample product sweep max: "
          f"{f64['random_product_sweep']['max']:.12f} (<= 4/5)")
    print(f"  product ascent max (128 restarts): "
          f"{f64['product_manifold_ascent']['max']:.12f} (<= 4/5)")
    print(f"  exact rays at float64: max |f - 4/5| = "
          f"{f64['exact_rays_at_float64']['max_abs_gap_to_4_5']:.2e}")
    print("  strictness off the rays: all below 4/5")

    result = {
        "schema": "invariant_systems.mub6_unaligned_product_ceiling.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "seed": 26061201,
        "statement": {
            "theorem": "conditioned-product ceiling: for k = a+1 pairwise-MU "
                       "conditioned product bases {a_j^(i) x B_ij} of "
                       "C^a x C^b whose A-side bases form a COMPLETE MUB "
                       "chain of C^a, every product vector obeys "
                       "f <= (d-a)/(d-1); equality iff beta is unbiased to "
                       "every conditional basis the alpha-outcome touches",
            "proof_location": "module docstring (full derivation) + "
                              "docs/UNALIGNED_CEILING_NOTE.md",
            "subsumes": "PRODUCT_CEILING_LAW.md theorem (aligned = "
                        "j-independent B_ij special case)",
            "t1_corollary": "f_prod(T1) <= 4/5 with attainment EXACTLY on 6 "
                            "rays: |0_y> x Hw_m and |1_y> x Hy_m (m=0,1,2)",
            "status": "PROVEN (general lemma + T1 attainment), "
                      "machine-checked in exact arithmetic below",
        },
        "exact_stage": exact,
        "float64_stage": f64,
        "round6_comparison": {
            "empirical_product_max_round6": 0.7999999998645437,
            "explanation": "T1's attainment set is FINITE (6 rays) versus "
                           "T0's manifold — the rank-1-snap ascent rarely "
                           "lands on it (18/256 plateau hits in round 6) and "
                           "crawls; the exact rays close the 1.35e-10 gap",
            "evidence": "t1-wall-study-2026-06-12.json",
        },
        "consequence": {
            "entanglement": "combined with PRODUCT_CEILING_LAW: every vector "
                            "of a hypothetical fourth MUB joined to EITHER "
                            "product triple of C^6 (T0 direct or T1 indirect "
                            "— the complete McNulty-Weigert list) must be "
                            "entangled across C^2 x C^3, with feasibility "
                            "deficit >= 1/5 for product candidates",
        },
        "non_claims": [
            "mcnulty_weigert_classification_is_literature_input_not_machine_checked",
            "the_lemma_bounds_product_vectors_only_entangled_wall_W_T1_unaffected",
            "k_less_than_a_plus_1_subchains_are_outside_this_statement",
            "A_side_bases_that_do_not_form_a_complete_chain_are_not_covered",
            "float64_sweeps_are_probes_the_theorem_is_the_docstring_proof",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n",
                             encoding="utf-8")
    print(f"\nevidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
