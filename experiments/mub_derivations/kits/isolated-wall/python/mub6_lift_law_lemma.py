#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""THE d=12 → d=24 LIFT LAW — mechanism found: stabilizer-code compression.

Round 6 measured (60-digit Newton) that the d=24 k=4 aligned room
(qutrit_i ⊗ GF(8)-spread_i) and the d=12 k=4 aligned room (GF(4)_i ⊗
qutrit_i) satisfy

    11·(1 − W12) = 23·(1 − W24)        [equal at 1e-50]

with the d=24 democratic profile equal to the d=12 profile HALVED and
multiplicities DOUBLED.  This module finds the mechanism and proves what is
provable.  It is NOT a tensor lift: GF(4) is not a subfield of GF(8)
(8 = 2³ vs 4 = 2²), no single-qubit Pauli is admissible below, and the best
v12 ⊗ e tensor embedding measurably falls short.  The mechanism is a
STABILIZER-CODE COMPRESSION:

LEMMA (code-sector compression).  Work on the 3-qubit side C^8 in the
self-dual GF(8) coordinates of the chain factory (β = (3,5,7), t³ = t+1).
The d=24 room uses the four Pauli classes C_Z (pure Z), C_0 (pure X), C_1,
C_2 of the GF(8) symplectic spread.  Let g = X⊗Y⊗Z.  Then:

  (0) UNIQUENESS.  Among all 63 projective nonidentity 3-qubit Paulis, g is
      the ONLY one such that (a) g lies outside all four used classes (it
      sits in the unused spread class a=6), so conjugation by g pairs each
      used class eigenbasis into 4 free orbit-pairs, AND (b) the four
      compressed classes K_i = (C_i ∩ g^⊥)/⟨g⟩ are pairwise disjoint in the
      quotient symplectic space F₂⁴ = g^⊥/⟨g⟩ (no cross-class collision
      h_i·h_j ∝ g).  Elements of used classes fail (a); 34 of the 35
      unused-class elements fail (b) — verified exhaustively below.

  (1) PAIRING.  Let V = ker(g − 1), dim V = 4 — the code space of the
      [[3,2]] stabilizer code ⟨g⟩.  For each used class C_i with eigenbasis
      {u_l}: g·u_l = φ_l·u_{π(l)} for a fixed-point-free involution π (g
      anticommutes with half of C_i, so it flips a nonzero character
      pattern).  Hence Π_g u_l = (u_l + φ_l u_{π(l)})/2 has norm 1/√2, the
      two members of an orbit-pair project onto the SAME ray, and the four
      normalized projections V_i = {√2·Π_g u_l} form an orthonormal basis
      of V — the joint eigenbasis of the compressed class K_i (the four
      C_i-characters collapse 2-to-1 onto the four K_i-characters).

  (2) INDUCED MU.  The V_i are pairwise mutually unbiased in V ≅ C^4:
      the compressed classes are maximal commuting classes of the logical
      2-qubit Pauli algebra Z(g)/⟨g⟩ acting irreducibly on V, and by (0b)
      they intersect only in the identity — the standard disjoint-class
      criterion.  (Machine-checked at 1e-54.)

  (3) OVERLAP HALVING.  For every v ∈ C³ ⊗ V and every d=24 basis vector
      q_m ⊗ u_l:  ⟨q_m ⊗ u_l, v⟩ = ⟨q_m ⊗ Π_g u_l, v⟩, so

          p24_{m,l}(v) = ½ · |⟨q_m ⊗ w_{[l]}, v⟩|²,

      each value appearing exactly TWICE (once per orbit member).  The d=24
      overlap distribution of any code-sector vector is the halved/doubled
      lift of its distribution against the INDUCED d=12 room
      {qutrit_i ⊗ V_i}.  With Lemma 1 (PRODUCT_CEILING_LAW.md):
      S24(v) = ½·S12(v), and since (d−1)(1−W) = d·S,

          23·(1 − f24(v)) = 12·S12(v) = 11·(1 − f12,ind(v))

      EXACTLY, for every vector of the sector (machine-checked at 1e-60) —
      the lift law at the level of points, not just maxima.

  (4) ROOM IDENTIFICATION.  In the quotient F₂⁴ there exist exactly 24
      elements S of Sp(4,2) mapping {K_Z, K_0, K_1, K_2} onto the four
      GF(4)-chain classes {(ZI,IZ), (XI,IX), (YI,IY), (XY,YZ)} — and the
      IDENTITY pairing K_Z→Z-class, K_0→X-class, K_1→Y-class, K_2→(XY,YZ)
      is among them (exact integer verification below).  Any Clifford lift
      of such an S (the 2-qubit Clifford group surjects onto Sp(4,2)) maps
      class eigenbases to class eigenbases, hence maps the induced chain
      {V_i} to the GF(4) chain INDEX-BY-INDEX; the qutrit factors of the
      two rooms are literally the same chain in the same order.  Therefore
      the induced room ≅ the d=12 k=4 GF(4)×3 room (unitary equivalence,
      tensor-swap included), and the walls coincide: W12,ind = W12.
      (Receipt: the induced room's 60-digit Newton wall reproduces ALL 50
      recorded digits of W12.)

THEOREM (lift law, proven direction).  Restricting the d=24 maximization to
the code sector C³ ⊗ V and applying (3) + (4):

    W24  ≥  1 − (11/23)·(1 − W12),   i.e.   23·(1 − W24) ≤ 11·(1 − W12),

an inequality between the TRUE suprema of the two rooms.  Equivalently the
d=24 room contains an isometric, defect-halving copy of the whole d=12 room.

CONJECTURE (the observed equality).  23·(1 − W24) = 11·(1 − W12) — i.e. the
d=24 wall is ATTAINED inside the code sector.  Evidence: round 6's Newton
values satisfy it at 1e-50; this module's independently-found wall-level
maximizers have ‖(I⊗Π_g)v‖² = 1 to 1e-12 (they LIE in the sector), while
the second stationary level 0.987846… does not; and the lifted d=12 Newton
wall reproduces all 50 recorded digits of W24.  Proving it needs global
optimality control of the d=24 room — out of scope here.

Pipeline: exact integer stage (GF(8)/symplectic bookkeeping, candidate scan,
Sp(4,2) match) → float64 stage (compression, induced MU, lift identity,
walls, sector membership, tensor-lift negative control) → mpmath dps=60
stage (induced chain gates < 1e-54, lift identity < 1e-58, Newton on the
induced room < 1e-52 residual, 50-digit comparisons against the recorded
round-6 walls).  Evidence JSON; frozen seeds; Newton certifies stationary
points, not global optimality.
"""
from __future__ import annotations

import itertools
import json
import math
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from mub6_projector_polytope_invariants import (
    CHAINS, _gf8_chain, _odd_prime_chain, verify_chain,
)
from mub6_projector_polytope_wall_study import Room
from mub6_symmetry_orbit_study import newton_polish

try:
    from mpmath import mp
    HAVE_MPMATH = True
except ImportError:  # pragma: no cover — run under the nix sympy shell
    HAVE_MPMATH = False

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "lift-law-lemma-2026-06-12.json")

RNG = np.random.default_rng(24061226)      # frozen seed — replayable
SWEEP_RNG_SEED = 424242                    # frozen d=24 free-sweep seed

# round-6 recorded values (d12-d24-closed-form-hunt-2026-06-12.json)
W12_RECORDED = "0.97772403220903905410572920961841876430108709798499"
W24_RECORDED = "0.98934627627388824326795744807837419162225904686239"
SCALED_DEFECT_RECORDED = ("0.2450356457005704048369786941973935926880"
                          "4192216506")


# ---------------------------------------------------------------------------
# exact integer stage: GF(8) spread bookkeeping, candidate scan, Sp(4,2)
# ---------------------------------------------------------------------------

def _gf8_mul(x: int, y: int) -> int:
    r = 0
    for bit in range(3):
        if (y >> bit) & 1:
            r ^= x << bit
    for deg in (5, 4, 3):
        if (r >> deg) & 1:
            r ^= 0b1011 << (deg - 3)               # t³ = t + 1
    return r & 7


def _gf8_trace(x: int) -> int:
    x2 = _gf8_mul(x, x)
    x4 = _gf8_mul(x2, x2)
    return (x ^ x2 ^ x4) & 1


def _self_dual() -> tuple[int, ...]:
    for cand in itertools.combinations(range(1, 8), 3):
        if all(_gf8_trace(_gf8_mul(cand[i], cand[j])) == (1 if i == j else 0)
               for i in range(3) for j in range(3)):
            return cand
    raise AssertionError("GF(8) self-dual basis not found")


def _classes(self_dual) -> dict[str, list[tuple]]:
    """The 9 spread classes as 6-bit (p|q) vectors; 'Z' is the pure-Z class
    (standard basis), 'a0' the pure-X class — exactly the chain factory's
    order [Z, a0, a1, a2] for the four used bases."""
    def coords(x: int) -> tuple[int, ...]:
        return tuple(_gf8_trace(_gf8_mul(x, b)) for b in self_dual)

    cl = {"Z": [(0, 0, 0) + q for q in itertools.product((0, 1), repeat=3)
                if q != (0, 0, 0)]}
    for a in range(8):
        cl[f"a{a}"] = [coords(x) + coords(_gf8_mul(a, x))
                       for x in range(1, 8)]
    return cl


def _symp6(u, v) -> int:
    return (sum(a * b for a, b in zip(u[:3], v[3:]))
            + sum(a * b for a, b in zip(u[3:], v[:3]))) % 2


def _add(u, v):
    return tuple(a ^ b for a, b in zip(u, v))


GF4_CLASSES = {
    "Zc": sorted([(0, 1, 0, 0), (0, 0, 0, 1), (0, 1, 0, 1)]),   # ZI IZ ZZ
    "Xc": sorted([(1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 1, 0)]),   # XI IX XX
    "Yc": sorted([(1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)]),   # YI IY YY
    "Mc": sorted([(1, 0, 1, 1), (1, 1, 0, 1), (0, 1, 1, 0)]),   # XY YZ ZX
}
GF4_ORDER = ["Zc", "Xc", "Yc", "Mc"]   # the chain factory's class order
GF4_UNUSED = sorted([(1, 1, 1, 0), (0, 1, 1, 1), (1, 0, 0, 1)])  # YX ZY XZ


def exact_stage() -> dict:
    self_dual = _self_dual()
    cl = _classes(self_dual)
    used = ["Z", "a0", "a1", "a2"]
    unused = [f"a{a}" for a in range(3, 8)]
    allv = {v for c in cl.values() for v in c}
    assert len(allv) == 63, "spread does not partition the Pauli group"

    # ---- candidate scan: pairing (a) + no quotient collision (b) ---------
    good = []
    scan = []
    for name in used + unused:
        for g in sorted(cl[name]):
            if name in used:
                scan.append({"class": name, "g": g,
                             "verdict": "fails (a): g inside a used class — "
                                        "no pairing for that basis"})
                continue
            K = {u: [h for h in cl[u] if _symp6(g, h) == 0] for u in used}
            assert all(len(K[u]) == 3 for u in used)
            collisions = []
            for i, j in itertools.combinations(used, 2):
                if any(_add(hi, hj) == g for hi in K[i] for hj in K[j]):
                    collisions.append(f"{i}-{j}")
            if collisions:
                scan.append({"class": name, "g": g,
                             "verdict": f"fails (b): collisions {collisions}"})
            else:
                good.append((name, g))
                scan.append({"class": name, "g": g, "verdict": "GOOD"})
    assert len(good) == 1, f"expected a unique admissible g, got {good}"
    g_class, g_bits = good[0]
    assert g_bits == (1, 1, 0, 0, 1, 1) and g_class == "a6"
    # Hermitian Weyl operator: p·q = 1 ⟹ W = i·X⊗(XZ)⊗Z = X⊗Y⊗Z

    # ---- quotient bookkeeping + Sp(4,2) class matching --------------------
    g = g_bits
    perp = [v for v in itertools.product((0, 1), repeat=6)
            if any(v) and v != g and _symp6(v, g) == 0]
    rep = lambda v: min(v, _add(v, g))
    quot = sorted({rep(v) for v in perp})
    assert len(quot) == 15
    x1 = quot[0]
    z1 = next(v for v in quot if _symp6(x1, v) == 1)
    rest = [v for v in quot if _symp6(v, x1) == 0 and _symp6(v, z1) == 0
            and v not in (x1, z1)]
    x2 = rest[0]
    z2 = next(v for v in rest if _symp6(x2, v) == 1)
    gram = [[_symp6(a, b) for b in (x1, z1, x2, z2)]
            for a in (x1, z1, x2, z2)]
    assert gram == [[0, 1, 0, 0], [1, 0, 0, 0],
                    [0, 0, 0, 1], [0, 0, 1, 0]], "not a symplectic basis"

    def qcoord(v):
        return (_symp6(v, z1), _symp6(v, x1), _symp6(v, z2), _symp6(v, x2))

    K = {u: sorted(qcoord(h) for h in cl[u] if _symp6(g, h) == 0)
         for u in used}
    leftover = sorted(set(qcoord(v) for v in quot)
                      - {c for u in used for c in K[u]})

    V4 = [v for v in itertools.product((0, 1), repeat=4) if any(v)]
    s4 = lambda u, v: (u[0] * v[1] + u[1] * v[0]
                       + u[2] * v[3] + u[3] * v[2]) % 2
    add4 = lambda u, v: tuple(a ^ b for a, b in zip(u, v))
    sigmas = []
    identity_S = None
    for e1 in V4:
        for f1 in V4:
            if s4(e1, f1) != 1:
                continue
            sub = [v for v in V4 if s4(v, e1) == 0 and s4(v, f1) == 0]
            for e2 in sub:
                for f2 in sub:
                    if s4(e2, f2) != 1:
                        continue

                    def S(v, e1=e1, f1=f1, e2=e2, f2=f2):
                        out = (0, 0, 0, 0)
                        for bit, img in zip(v, (e1, f1, e2, f2)):
                            if bit:
                                out = add4(out, img)
                        return out

                    sigma = []
                    for u in used:
                        img = sorted(S(c) for c in K[u])
                        hit = [nm for nm in GF4_ORDER
                               if GF4_CLASSES[nm] == img]
                        if not hit:
                            sigma = None
                            break
                        sigma.append(hit[0])
                    if sigma is not None:
                        sigmas.append(tuple(sigma))
                        if sigma == GF4_ORDER and identity_S is None:
                            identity_S = (e1, f1, e2, f2)
                            assert sorted(S(c) for c in leftover) \
                                == GF4_UNUSED, "5th class mismatch"
    sigma_counter = Counter(sigmas)
    assert identity_S is not None, "no identity-pairing symplectic map"

    return {
        "self_dual_basis": list(self_dual),
        "used_classes": used,
        "candidate_scan": {
            "total_candidates": 63,
            "used_class_elements_fail_pairing": 28,
            "unused_class_elements_scanned": 35,
            "collision_failures": 34,
            "good": [{"class": g_class, "bits_pq": list(g_bits),
                      "operator": "X (x) Y (x) Z (self-dual frame)"}],
            "uniqueness": True,
        },
        "quotient": {
            "K_classes_in_symplectic_coords": {u: [list(c) for c in K[u]]
                                               for u in used},
            "leftover_5th_class": [list(c) for c in leftover],
        },
        "sp42_match": {
            "matching_elements": len(sigmas),
            "of_total": 720,
            "distinct_sigmas": len(sigma_counter),
            "identity_pairing_exists": True,
            "identity_pairing": dict(zip(used, GF4_ORDER)),
            "identity_witness_images_x1z1x2z2": [list(v) for v in identity_S],
            "leftover_maps_to_unused_gf4_class": True,
            "consequence": "a Clifford lift of the identity-pairing S maps "
                           "the induced chain to the GF(4) chain INDEX-BY-"
                           "INDEX; no qutrit-side permutation is needed — "
                           "the induced room is unitarily equivalent to the "
                           "d=12 k=4 room",
        },
    }


# ---------------------------------------------------------------------------
# float64 stage: compression, lift identity, walls, membership, controls
# ---------------------------------------------------------------------------

def _pauli_xyz() -> np.ndarray:
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    return np.kron(sx, np.kron(sy, sz))


def compress_np(gf8: list[np.ndarray]) -> tuple[np.ndarray, list[np.ndarray]]:
    """Project the four used GF(8) bases onto V = ker(g−1); return (T, ind4):
    T an 8×4 orthonormal basis of V, ind4 the four induced 4×4 bases."""
    P = (np.eye(8) + _pauli_xyz()) / 2
    induced = []
    for B in gf8[:4]:
        C = P @ B
        nrm = np.linalg.norm(C, axis=0)
        assert np.allclose(nrm, 1 / math.sqrt(2)), "pairing norms broken"
        Cn = C / nrm
        G = np.abs(Cn.conj().T @ Cn)
        cols, seen = [], set()
        for l in range(8):
            if l in seen:
                continue
            partners = [m for m in range(8) if m != l and G[l, m] > 0.99]
            assert len(partners) == 1, "orbit pairing is not an involution"
            seen.update((l, partners[0]))
            cols.append(Cn[:, l])
        induced.append(np.stack(cols, axis=1))
    T = induced[0]                      # already orthonormal (pair rays)
    ind4 = [T.conj().T @ M for M in induced]
    on_err = max(float(np.max(np.abs(M.conj().T @ M - np.eye(4))))
                 for M in ind4)
    mu_err = max(float(np.max(np.abs(np.abs(ind4[i].conj().T @ ind4[j]) ** 2
                                     - 0.25)))
                 for i in range(4) for j in range(i + 1, 4))
    assert on_err < 1e-12 and mu_err < 1e-12, "induced chain not a MU chain"
    return T, ind4


def float64_stage() -> dict:
    qutrit = _odd_prime_chain(3)
    gf8 = _gf8_chain()
    chain24 = [np.kron(qutrit[i], gf8[i]) for i in range(4)]
    room24 = Room(24, chain24, "d=24 aligned 3x8 k=4")
    room12 = Room(12, CHAINS[12], "d=12 aligned 4x3 k=4")

    T, ind4 = compress_np(gf8)
    chain_ind = [np.kron(qutrit[i], ind4[i]) for i in range(4)]
    verify_chain(12, chain_ind)
    room_ind = Room(12, chain_ind, "induced (code-sector) d=12 room")
    lift = np.kron(np.eye(3), T)                       # C^12 -> C^24 isometry

    # lift identity on random vectors (all of C^12, not just maximizers)
    id_gap = 0.0
    for _ in range(16):
        v = RNG.standard_normal(12) + 1j * RNG.standard_normal(12)
        v /= np.linalg.norm(v)
        lhs = 23 * (1 - room24.feasibility(lift @ v))
        rhs = 11 * (1 - room_ind.feasibility(v))
        id_gap = max(id_gap, abs(lhs - rhs))
    assert id_gap < 1e-12, "lift identity broken at float64"

    def wall(room: Room, restarts: int, iters: int) -> tuple[float, np.ndarray]:
        best, bv = -1.0, None
        for _ in range(restarts):
            v0 = RNG.standard_normal(room.d) + 1j * RNG.standard_normal(room.d)
            v, val = room.ascend(v0, iters=iters, tol=1e-15)
            if val > best:
                best, bv = val, v
        v, _ = room.ascend(bv, iters=8000, tol=0.0)
        vp, resid = newton_polish(room, v, iters=25)
        f = room.feasibility(vp)
        if resid > 1e-10 or f < best - 1e-9:
            vp, f = v, room.feasibility(v)
        return f, vp

    w_ind, v_ind = wall(room_ind, 64, 700)
    w_12, _ = wall(room12, 64, 700)
    walls_gap = abs(w_ind - w_12)
    assert walls_gap < 1e-12, "induced wall != d12 wall at float64"

    # the lifted induced maximizer inside d=24
    v24L = lift @ v_ind
    f24L = room24.feasibility(v24L)
    prof24 = sorted(float(x) for x in
                    np.abs(chain24[0].conj().T @ v24L) ** 2)
    prof12 = sorted(float(x) for x in
                    np.abs(chain_ind[0].conj().T @ v_ind) ** 2)
    halving = max(abs(prof12[i // 2] - 2 * prof24[i]) for i in range(24))
    assert halving < 1e-12, "profile halving broken at the lifted maximizer"

    # free d=24 sweep: stationary levels + code-sector membership
    sweep_rng = np.random.default_rng(SWEEP_RNG_SEED)
    P24 = np.kron(np.eye(3), (np.eye(8) + _pauli_xyz()) / 2)
    raw = []
    for _ in range(120):
        v0 = sweep_rng.standard_normal(24) + 1j * sweep_rng.standard_normal(24)
        v, val = room24.ascend(v0, iters=400, tol=1e-15)
        raw.append((val, v))
    raw.sort(key=lambda t: -t[0])
    reps = []
    for val, v in raw[:8]:
        v2, _ = room24.ascend(v, iters=8000, tol=0.0)
        vp, resid = newton_polish(room24, v2, iters=25)
        f = room24.feasibility(vp)
        if resid > 1e-10 or f < val - 1e-9:
            vp, f = v2, room24.feasibility(v2)
        memb = float(np.linalg.norm(P24 @ vp) ** 2)
        reps.append({"f": round(f, 15), "sector_membership": round(memb, 12)})
    top = max(r["f"] for r in reps)
    top_reps = [r for r in reps if r["f"] > top - 1e-9]
    top_in_sector = all(abs(r["sector_membership"] - 1) < 1e-9
                        for r in top_reps)

    # tensor-lift negative control: v12 ⊗ e over 3 positions × Bloch grid
    _, v12best = wall(room12, 24, 700)
    v12s = v12best.reshape(4, 3).T.reshape(12)        # to qutrit-major C^3xC^4

    def insert_qubit(v34: np.ndarray, e: np.ndarray, pos: int) -> np.ndarray:
        out = np.zeros(24, dtype=complex)
        for t in range(3):
            for q in range(4):
                b1, b2 = (q >> 1) & 1, q & 1
                for be in range(2):
                    bits = [b1, b2]
                    bits.insert(pos, be)
                    out[t * 8 + bits[0] * 4 + bits[1] * 2 + bits[2]] += \
                        v34[t * 4 + q] * e[be]
        return out

    tensor_best = -1.0
    for pos in range(3):
        for th in np.linspace(0, math.pi, 25):
            for ph in np.linspace(0, 2 * math.pi, 49):
                e = np.array([math.cos(th / 2),
                              np.exp(1j * ph) * math.sin(th / 2)])
                tensor_best = max(tensor_best, room24.feasibility(
                    insert_qubit(v12s, e, pos)))

    return {
        "induced_chain": {
            "pairing_norms_all_1_over_sqrt2": True,
            "induced_bases_pairwise_MU": True,
            "verify_chain_12": "passed",
        },
        "lift_identity": {
            "statement": "23(1-f24((I(x)T)v)) = 11(1-f12_ind(v)) for ALL v",
            "random_vectors": 16,
            "max_abs_gap": id_gap,
        },
        "walls": {
            "induced_room_wall": round(w_ind, 15),
            "d12_room_wall": round(w_12, 15),
            "abs_gap": walls_gap,
            "lifted_maximizer_f24": round(f24L, 15),
            "profile_halving_max_gap": halving,
        },
        "d24_free_sweep": {
            "seed": SWEEP_RNG_SEED,
            "restarts": 120,
            "polished_reps": reps,
            "top_level": top,
            "top_level_reps_in_code_sector": top_in_sector,
            "note": "wall-level maximizers have ||(I(x)Pi_g)v||^2 = 1 "
                    "(IN the sector); the second stationary level "
                    "(~0.9878466) sits outside it — also a NEW observation: "
                    "that level was the dominant basin (11/19 reps) in "
                    "round 6's own polish census",
        },
        "tensor_lift_negative_control": {
            "construction": "swap(v12*) (x) e, qubit e inserted at each of "
                            "3 bit positions, 25x49 Bloch grid",
            "best_f24": round(tensor_best, 12),
            "code_sector_value": round(f24L, 12),
            "falls_short_by": round(f24L - tensor_best, 12),
            "conclusion": "the lift is NOT a tensor embedding — V is an "
                          "entangled (stabilizer-code) subspace; GF(4) is "
                          "not a subfield of GF(8)",
        },
        "_internals": {"T": T, "chain_ind": chain_ind, "v_ind": v_ind},
    }


# ---------------------------------------------------------------------------
# mpmath stage: 60-digit gates, lift identity, Newton, 50-digit comparisons
# ---------------------------------------------------------------------------

def mp_stage(f64: dict) -> dict:
    from mub6_d12_d24_closed_form_hunt import (
        _ip, _mp_gf8_bases, _mp_kron_cols, _mp_pauli_string,
        _mp_qutrit_chain, feasibility_mp, newton_mp, verify_bases_mp,
    )
    mp.dps = 60
    G = _mp_pauli_string("XYZ")
    half = mp.mpf(1) / 2
    gf8_mp = _mp_gf8_bases()
    qutrit_mp = _mp_qutrit_chain()

    def proj(col):
        return [(col[i] + sum(G[i][j] * col[j] for j in range(8))) * half
                for i in range(8)]

    induced = []
    for cols in gf8_mp:
        pcols = [proj(c) for c in cols]
        nrms = [mp.sqrt(sum((z.real ** 2 + z.imag ** 2 for z in pc),
                            mp.mpf(0))) for pc in pcols]
        for n in nrms:
            assert abs(n - 1 / mp.sqrt(2)) < mp.mpf(10) ** -50
        pn = [[z / nrms[l] for z in pcols[l]] for l in range(8)]
        reps, seen = [], set()
        for l in range(8):
            if l in seen:
                continue
            partners = [m for m in range(8)
                        if m != l and abs(_ip(pn[l], pn[m])) > mp.mpf("0.9")]
            assert len(partners) == 1
            seen.update((l, partners[0]))
            reps.append(pn[l])
        induced.append(reps)
    T = induced[0]
    ind4 = [[[_ip(T[k], w) for k in range(4)] for w in basis]
            for basis in induced]
    chain_ind_mp = [_mp_kron_cols(qutrit_mp[i], ind4[i]) for i in range(4)]
    gates = verify_bases_mp(chain_ind_mp, 12)

    # float64 ↔ mp ray-set agreement for the induced chain
    cast = np.array([[complex(z.real, z.imag) for z in col]
                     for cols in chain_ind_mp for col in cols])
    worst = 1.0
    for bi in range(4):
        b64 = f64["_internals"]["chain_ind"][bi]
        for m in range(12):
            ov = np.abs(cast[bi * 12:(bi + 1) * 12].conj() @ b64[:, m]) ** 2
            worst = min(worst, float(ov.max()))
    assert worst > 1 - 1e-9, "mp/float64 induced ray sets differ"

    flat24 = [col for i in range(4)
              for col in _mp_kron_cols(qutrit_mp[i], gf8_mp[i])]
    flat12 = [col for cols in chain_ind_mp for col in cols]

    # lift identity at 60 digits
    import random
    random.seed(5)
    id_gap = mp.mpf(0)
    for _ in range(3):
        v12 = [mp.mpc(mp.mpf(random.gauss(0, 1)), mp.mpf(random.gauss(0, 1)))
               for _ in range(12)]
        nv = mp.sqrt(sum((z.real ** 2 + z.imag ** 2 for z in v12),
                         mp.mpf(0)))
        v12 = [z / nv for z in v12]
        v24 = []
        for t in range(3):
            v24.extend([sum(T[k][i] * v12[t * 4 + k] for k in range(4))
                        for i in range(8)])
        lhs = 23 * (1 - feasibility_mp(flat24, v24, 24))
        rhs = 11 * (1 - feasibility_mp(flat12, v12, 12))
        id_gap = max(id_gap, abs(lhs - rhs))
    assert id_gap < mp.mpf(10) ** -58, "lift identity broken at 60 digits"

    # Newton on the induced room from the float64 induced maximizer
    x, res_hist, _ = newton_mp(flat12, f64["_internals"]["v_ind"], 12)
    v_mp = [mp.mpc(x[k], x[12 + k]) for k in range(12)]
    nv = mp.sqrt(sum((z.real ** 2 + z.imag ** 2 for z in v_mp), mp.mpf(0)))
    v_mp = [z / nv for z in v_mp]
    resid = res_hist[-1]
    assert resid < mp.mpf(10) ** -52, "Newton did not converge"
    w_ind = feasibility_mp(flat12, v_mp, 12)

    w12_rec = mp.mpf(W12_RECORDED)
    w24_rec = mp.mpf(W24_RECORDED)
    lifted = 1 - mp.mpf(11) / 23 * (1 - w_ind)
    gap12 = abs(w_ind - w12_rec)
    gap24 = abs(lifted - w24_rec)
    scaled = 11 * (1 - w_ind)
    gap_scaled = abs(scaled - mp.mpf(SCALED_DEFECT_RECORDED))
    assert gap12 < mp.mpf(10) ** -49, "induced wall != recorded W12"
    assert gap24 < mp.mpf(10) ** -49, "lifted wall != recorded W24"

    return {
        "dps": 60,
        "induced_chain_gates": gates,
        "float64_rayset_min_best_overlap": worst,
        "lift_identity_max_gap_60d": mp.nstr(id_gap, 5),
        "newton": {
            "system": "A_v v = mu v + unit norm + phase gauge on the "
                      "INDUCED room; 26 eqs, 24 unknowns",
            "iterates": len(res_hist),
            "residual_history": [mp.nstr(r, 5) for r in res_hist],
            "final_residual": mp.nstr(resid, 5),
        },
        "induced_wall_50": mp.nstr(w_ind, 50),
        "recorded_W12_50": W12_RECORDED,
        "abs_gap_vs_recorded_W12": mp.nstr(gap12, 5),
        "lifted_wall_50": mp.nstr(lifted, 50),
        "recorded_W24_50": W24_RECORDED,
        "abs_gap_vs_recorded_W24": mp.nstr(gap24, 5),
        "scaled_defect_11x": mp.nstr(scaled, 50),
        "abs_gap_vs_recorded_scaled_defect": mp.nstr(gap_scaled, 5),
    }


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main() -> int:
    if not HAVE_MPMATH:
        print("mpmath is required: run under the nix sympy shell\n"
              "  nix shell --impure --expr '(builtins.getFlake \"nixpkgs\")."
              "legacyPackages.x86_64-linux.python3.withPackages "
              "(ps: [ ps.numpy ps.sympy ])' -c python3 ...")
        return 1

    print("exact integer stage (GF(8) spread / Sp(4,2) bookkeeping) ...")
    exact = exact_stage()
    print(f"  unique admissible Pauli: g = X(x)Y(x)Z "
          f"(class a6, bits {exact['candidate_scan']['good'][0]['bits_pq']}) "
          f"— 1 good / 35 unused-class candidates")
    print(f"  Sp(4,2) matches: {exact['sp42_match']['matching_elements']}/720"
          f" · identity pairing exists: "
          f"{exact['sp42_match']['identity_pairing_exists']}")

    print("\nfloat64 stage ...")
    f64 = float64_stage()
    print(f"  lift identity max gap: {f64['lift_identity']['max_abs_gap']:.2e}")
    print(f"  induced wall {f64['walls']['induced_room_wall']:.15f} vs "
          f"d12 wall {f64['walls']['d12_room_wall']:.15f} "
          f"(gap {f64['walls']['abs_gap']:.1e})")
    print(f"  lifted maximizer f24 = {f64['walls']['lifted_maximizer_f24']:.15f}")
    print(f"  d24 sweep: top level {f64['d24_free_sweep']['top_level']:.15f}, "
          f"wall-level reps in code sector: "
          f"{f64['d24_free_sweep']['top_level_reps_in_code_sector']}")
    print(f"  tensor-lift control: best {f64['tensor_lift_negative_control']['best_f24']:.12f}"
          f" < sector {f64['tensor_lift_negative_control']['code_sector_value']:.12f}")

    print("\nmpmath dps=60 stage ...")
    mp60 = mp_stage(f64)
    print(f"  induced chain gates: {mp60['induced_chain_gates']}")
    print(f"  lift identity gap at 60 digits: {mp60['lift_identity_max_gap_60d']}")
    print(f"  induced wall (50d) = {mp60['induced_wall_50']}")
    print(f"  |induced - recorded W12| = {mp60['abs_gap_vs_recorded_W12']}")
    print(f"  lifted wall (50d)  = {mp60['lifted_wall_50']}")
    print(f"  |lifted - recorded W24|  = {mp60['abs_gap_vs_recorded_W24']}")

    f64.pop("_internals")
    result = {
        "schema": "invariant_systems.mub6_lift_law_lemma.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "seed": 24061226,
        "mechanism": {
            "summary": "stabilizer-code compression: g = X(x)Y(x)Z (self-"
                       "dual GF(8) frame) is the UNIQUE Pauli whose [[3,2]] "
                       "code space V compresses the four used GF(8) spread "
                       "bases into a 4-MU chain of C^4; the induced d=12 "
                       "room {qutrit_i (x) V_i} is unitarily equivalent to "
                       "the d=12 k=4 GF(4)x3 room (identity class pairing "
                       "in Sp(4,2)); every code-sector vector's d=24 "
                       "profile is its induced-room profile halved with "
                       "multiplicities doubled",
            "not_a_tensor_lift": "GF(4) is not a subfield of GF(8); no "
                                 "single-qubit Pauli is admissible; best "
                                 "v12 (x) e embedding measured well short",
        },
        "proven": [
            "uniqueness of g among all 63 projective Paulis (exhaustive "
            "integer scan)",
            "pairing lemma: each used class basis projects onto an "
            "orthonormal 4-basis of V with norms 1/sqrt2 (machine-checked "
            "at 1e-50)",
            "induced bases pairwise MU (machine-checked at 1e-54)",
            "lift identity 23(1-f24((I(x)T)v)) = 11(1-f12_ind(v)) for ALL "
            "sector vectors (algebraic; machine-checked at 1e-58)",
            "induced room == d12 GF(4)x3 room up to a Clifford x qutrit-"
            "identity unitary (exact Sp(4,2) integer witness; Clifford "
            "group surjects onto Sp(4,2))",
            "THE LIFT LAW INEQUALITY between true suprema: "
            "23*(1-W24) <= 11*(1-W12), i.e. W24 >= 1-(11/23)(1-W12)",
        ],
        "conjectured": [
            "equality 23*(1-W24) = 11*(1-W12): the d=24 wall is ATTAINED in "
            "the code sector — supported at 1e-50 by round-6 Newton values, "
            "by sector membership ||(I(x)Pi_g)v||^2 = 1 of independently "
            "found wall-level maximizers, and by the lifted Newton wall "
            "reproducing all 50 recorded digits of W24; needs global "
            "optimality control of the d=24 room to prove",
        ],
        "exact_stage": exact,
        "float64_stage": f64,
        "mp_stage": mp60,
        "round6_inputs": {
            "evidence": "d12-d24-closed-form-hunt-2026-06-12.json + "
                        "round7-profile-lift-algebra-2026-06-11.json",
            "W12_50": W12_RECORDED,
            "W24_50": W24_RECORDED,
            "scaled_defect_50": SCALED_DEFECT_RECORDED,
        },
        "non_claims": [
            "global_optimality_of_either_room_is_not_certified",
            "equality_direction_of_the_lift_law_remains_a_conjecture",
            "newton_certifies_stationary_points_not_walls",
            "the_d24_second_level_0p9878_observation_is_float64_only",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n",
                             encoding="utf-8")
    print(f"\nevidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
