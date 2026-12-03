#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Round 5 cores 1+2: the two I-Ching/Go boards, exactly.

BOARD A — IChingGo-8 (the solved game).  The 64 hexagrams are F₂⁶ via
the trigram split h = (x₁x₂x₃ | z₁z₂z₃) ↦ X^x Z^z on three qubits.  In
a SELF-DUAL basis of GF(8) the symplectic commutation rule becomes the
trace form, and the GF(8) multiplication classes

    C_a = { (coords(x) | coords(a·x)) : x ≠ 0 },  a ∈ GF(8),  + the Z-class

partition the 63 non-identity hexagrams into 9 territories of 7 stones:
each class ∪ {0} is verified here (pure F₂ arithmetic, trivially exact)
to be an isotropic subgroup, pairwise trivially intersecting, covering
everything.  The spectral side — that the 9 joint eigenbases tile
Herm₀(8) exactly — is round 3's `_gf8_chain` + the board scan's
"complete (residual 0)" verdict.  63 = 9 × 7: a perfect endgame.

BOARD B — MUBGo-6 (the broken board).  The d = 6 Weyl phase space is
Z₆², 36 cells.  This module proves, with EXACT arithmetic end to end:

  COMBINATORIAL LAYER (pure integers):
  - exactly 24 points of order 6, 8 of order 3, 3 of order 2;
  - exactly 12 full lines (cyclic isotropic subgroups of order 6),
    factoring by CRT as (Z₂-line, Z₃-line) ∈ 3 × 4;
  - seam incidence: order-6 points lie on exactly 1 line, order-3 on 3,
    order-2 on 4  (12·5 = 24 + 24 + 12);
  - THE CAP: no 4 lines are pairwise almost-disjoint — pigeonhole on the
    3 Z₂-lines — and exactly 24 maximal triples exist (max clique = 3).
    The cap covers the WHOLE Weyl board, not just line bases: maximal
    pairwise-commuting label sets are subgroups, maximal ISOTROPIC
    subgroups of Z₆² are exactly the 12 lines (verified exhaustively
    below: every order-6 abelian group is cyclic, and the candidate
    Z₂×Z₂ and Z₃×Z₃ subgroups fail isotropy).

  SPECTRAL LAYER (exact Q(ζ₂₄) arithmetic, Cyc class of the attainment
  module; the Weyl cocycle gives U⁶ = (−1)^{ab} I, so every eigenvalue
  is an exact power of ζ₂₄ and the six spectral projectors of each line
  are exact group averages P = (1/6) Σ_t λ̄^t U^t):
  - every line has nondegenerate joint spectrum (six exact rank-1
    projectors, Hermitian, idempotent, summing to I);
  - THE DICHOTOMY: for every pair of lines —
      almost-disjoint  ⟹  all 36 cross-traces tr(P Q) = 1/6  (MU);
      sharing a seam subgroup of order m ⟹ every cross-trace ∈ {0, m/6},
      and zeros MUST occur (each row sums to tr P = 1, so exactly 6/m
      entries are m/6 and the rest are 0 — asserted in-code): some
      stones have ZERO liberties against the rival group — "captured";
      zero overlap is maximal bias, not weak unbiasedness.
  So the Weyl/monomial game on the d=6 board seats AT MOST THREE living
  groups, and the known triple is one of the 24 maximal placements.

CORE 2 — THE CRT BRIDGE.  The canonical product triple
{Z₂⊗Z₃, X₂⊗Q₀, Y₂⊗Q₁} *is* a line triple after the Good–Thomas/CRT
relabeling Π: k ↦ (k mod 2, k mod 3): this module finds the three lines
exactly (ray-set equality through exact projector evaluation,
P (Πb) = Πb per column) and verifies they form one of the 24 maximal
triples.  Finally, GL(2, Z₆) (order 288) acts on lines through the
CRT factorization; the orbit decomposition of the 24 triples under
SL(2, Z₆) and GL(2, Z₆) is computed exactly (pure integers).

Everything here is either integer combinatorics or Fraction-exact field
arithmetic; floats appear only in printed decorations.  The Lean
kernel-checked companion of the combinatorial layer is
`lean/Mub6Lemmas/IChingBoardCap.lean` (round 5 core 3).
"""
from __future__ import annotations

import itertools
import json
import math
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

from mub6_d6_wall_attainment_exact import C1, Cyc, build_triple

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "iching-weyl-boards-2026-06-11.json")


# ===========================================================================
# BOARD A — IChingGo-8: the 9 × 7 hexagram partition, pure F₂
# ===========================================================================

def gf8_mul(x: int, y: int) -> int:
    r = 0
    for bit in range(3):
        if (y >> bit) & 1:
            r ^= x << bit
    for deg in (5, 4, 3):
        if (r >> deg) & 1:
            r ^= 0b1011 << (deg - 3)
    return r & 7


def gf8_trace(x: int) -> int:
    x2 = gf8_mul(x, x)
    return (x ^ x2 ^ gf8_mul(x2, x2)) & 1


def board_a() -> dict:
    self_dual = next(c for c in itertools.combinations(range(1, 8), 3)
                     if all(gf8_trace(gf8_mul(c[i], c[j])) == (1 if i == j else 0)
                            for i in range(3) for j in range(3)))

    def coords(x: int) -> int:
        return sum(gf8_trace(gf8_mul(x, b)) << i for i, b in enumerate(self_dual))

    def hexagram(xbits: int, zbits: int) -> int:
        return (xbits << 3) | zbits

    def symplectic(h1: int, h2: int) -> int:
        x1, z1 = h1 >> 3, h1 & 7
        x2, z2 = h2 >> 3, h2 & 7
        return (bin(x1 & z2).count("1") + bin(z1 & x2).count("1")) % 2

    classes = [frozenset(hexagram(0, z) for z in range(1, 8))]          # Z-class
    for a in range(8):
        classes.append(frozenset(hexagram(coords(x), coords(gf8_mul(a, x)))
                                 for x in range(1, 8)))
    # exact partition certificate
    assert len(classes) == 9
    assert all(len(c) == 7 for c in classes)
    union = set().union(*classes)
    assert union == set(range(1, 64)), "classes do not cover the 63 hexagrams"
    for i in range(9):
        for j in range(i + 1, 9):
            assert not (classes[i] & classes[j]), "classes overlap"
    for c in classes:
        full = set(c) | {0}
        for h1 in full:                      # subgroup + isotropic, exactly
            for h2 in full:
                assert (h1 ^ h2) in full, "class not a subgroup"
                assert symplectic(h1, h2) == 0, "class not isotropic"
    return {"self_dual_basis": list(self_dual),
            "partition": "63 nonidentity hexagrams = 9 isotropic subgroup classes x 7",
            "spectral_side": "round-3 _gf8_chain: 9 MUBs tiling Herm0(8) exactly"}


# ===========================================================================
# BOARD B — combinatorial layer, pure integers
# ===========================================================================

def pt_order(p: tuple[int, int]) -> int:
    return 6 // math.gcd(6, math.gcd(p[0], p[1])) if p != (0, 0) else 1


def board_b_combinatorics() -> dict:
    pts = [(x, z) for x in range(6) for z in range(6)]
    by_order = {}
    for p in pts:
        by_order.setdefault(pt_order(p), []).append(p)
    assert sorted(len(v) for k, v in by_order.items() if k > 1) == [3, 8, 24]
    assert len(by_order[6]) == 24 and len(by_order[3]) == 8 and len(by_order[2]) == 3

    lines = sorted({frozenset(((g[0] * t) % 6, (g[1] * t) % 6) for t in range(6))
                    for g in by_order[6]}, key=sorted)
    assert len(lines) == 12

    # CRT factorization: line ↦ (Z2-line, Z3-line), bijective onto 3 × 4
    def crt(L):
        l2 = frozenset((p[0] % 2, p[1] % 2) for p in L)
        l3 = frozenset((p[0] % 3, p[1] % 3) for p in L)
        return l2, l3
    facts = [crt(L) for L in lines]
    assert len({f[0] for f in facts}) == 3 and len({f[1] for f in facts}) == 4
    assert len(set(facts)) == 12

    incidence = {2: 4, 3: 3, 6: 1}
    for p in pts:
        if p == (0, 0):
            continue
        cnt = sum(1 for L in lines if p in L)
        assert cnt == incidence[pt_order(p)], f"incidence fails at {p}"

    def almost_disjoint(i: int, j: int) -> bool:
        return not ((set(lines[i]) & set(lines[j])) - {(0, 0)})

    adj = {(i, j): almost_disjoint(i, j) for i in range(12) for j in range(12) if i < j}
    # adjacency ⟺ both CRT coordinates differ (the pigeonhole structure)
    for (i, j), ok in adj.items():
        both_differ = facts[i][0] != facts[j][0] and facts[i][1] != facts[j][1]
        assert ok == both_differ, "CRT adjacency criterion fails"

    # line-exhaustiveness (the reduction behind the headline): every
    # isotropic subgroup of Z6^2 is contained in one of the 12 lines —
    # exhaustive over all 2-generated subgroups (pure integers)
    def symp(p, q):
        return (p[0] * q[1] - p[1] * q[0]) % 6

    all_subgroups = set()
    for g1 in pts:
        for g2 in pts:
            sub = frozenset(((s * g1[0] + t * g2[0]) % 6, (s * g1[1] + t * g2[1]) % 6)
                            for s in range(6) for t in range(6))
            all_subgroups.add(sub)
    line_set = set(lines)
    for sub in all_subgroups:
        iso = all(symp(p, q) == 0 for p in sub for q in sub)
        if iso:
            assert any(sub <= L for L in line_set), \
                f"isotropic subgroup of order {len(sub)} outside all lines"
    quads = [q for q in itertools.combinations(range(12), 4)
             if all(adj[(a, b)] for a, b in itertools.combinations(q, 2))]
    assert not quads, "a 4-clique exists?!"
    triples = [t for t in itertools.combinations(range(12), 3)
               if all(adj[(a, b)] for a, b in itertools.combinations(t, 2))]
    assert len(triples) == 24

    return {"lines": [sorted(L) for L in lines], "line_sets": lines,
            "adj": adj, "triples": triples, "crt_factors": facts,
            "cap": "max pairwise almost-disjoint lines = 3 (no 4-clique; 24 triples)"}


# ===========================================================================
# BOARD B — spectral layer, exact Q(ζ₂₄)
# ===========================================================================

Z6 = Cyc.zeta(4)        # ζ₆ = e^{iπ/3} = ζ₂₄⁴
ZERO = Cyc()


def weyl(x: int, z: int) -> list[list[Cyc]]:
    """D(x, z) = X^x Z^z over Q(ζ₂₄): D[i][j] = ζ₆^{zj} [i = j + x mod 6]."""
    m = [[ZERO for _ in range(6)] for _ in range(6)]
    for j in range(6):
        m[(j + x) % 6][j] = Cyc.zeta((4 * z * j) % 24)
    return m


def mat_mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(6)), Cyc()) for j in range(6)]
            for i in range(6)]


def mat_eq(a, b) -> bool:
    return all((a[i][j] - b[i][j]).is_zero() for i in range(6) for j in range(6))


IDENT = [[C1 if i == j else ZERO for j in range(6)] for i in range(6)]


def line_projectors(g: tuple[int, int]) -> list[list[list[Cyc]]]:
    """Six exact rank-1 spectral projectors of U = D(g), via group averages.

    U⁶ = (−1)^{g₀g₁} I (Weyl cocycle), so the eigenvalues are ζ₂₄^{4k}
    (even case) or ζ₂₄^{4k+2} (odd case), k = 0..5 — exact ζ₂₄ powers.
    """
    u = weyl(*g)
    powers = [IDENT]
    for _ in range(5):
        powers.append(mat_mul(powers[-1], u))
    u6 = mat_mul(powers[5], u)
    eps = (-1) ** (g[0] * g[1])
    target = IDENT if eps == 1 else [[-IDENT[i][j] for j in range(6)] for i in range(6)]
    assert mat_eq(u6, target), "Weyl cocycle phase wrong"
    shift = 0 if eps == 1 else 2
    sixth = Cyc.rat(Fraction(1, 6))
    projs = []
    for k in range(6):
        lam_pow = (4 * k + shift) % 24
        p = [[ZERO for _ in range(6)] for _ in range(6)]
        for t in range(6):
            coef = Cyc.zeta((-lam_pow * t) % 24) * sixth
            for i in range(6):
                for j in range(6):
                    p[i][j] = p[i][j] + coef * powers[t][i][j]
        projs.append(p)
    # exact spectral certificates: Hermitian, idempotent, rank 1, resolution of I
    total = [[ZERO for _ in range(6)] for _ in range(6)]
    for p in projs:
        assert all((p[i][j].conj() - p[j][i]).is_zero()
                   for i in range(6) for j in range(6)), "P not Hermitian"
        assert mat_eq(mat_mul(p, p), p), "P not idempotent"
        tr = sum((p[i][i] for i in range(6)), Cyc())
        assert tr == C1, "line spectrum degenerate (tr P ≠ 1)"
        for i in range(6):
            for j in range(6):
                total[i][j] = total[i][j] + p[i][j]
    assert mat_eq(total, IDENT), "projectors do not resolve identity"
    return projs


def cross_trace(p, q) -> Cyc:
    return sum((p[i][j] * q[j][i] for i in range(6) for j in range(6)), Cyc())


def board_b_spectral(comb: dict) -> dict:
    lines = comb["line_sets"]
    gens = [min(p for p in L if pt_order(p) == 6) for L in lines]
    projs = [line_projectors(g) for g in gens]

    sixth = Cyc.rat(Fraction(1, 6))
    dichotomy = []
    for i in range(12):
        for j in range(i + 1, 12):
            shared = (set(lines[i]) & set(lines[j])) - {(0, 0)}
            m = len(shared) + 1 if shared else 1     # shared subgroup order
            values = set()
            for p in projs[i]:
                for q in projs[j]:
                    tr = cross_trace(p, q)
                    assert (tr.conj() - tr).is_zero(), "cross trace not real"
                    if shared:
                        target_hit = (tr.is_zero()
                                      or tr == Cyc.rat(Fraction(m, 6)))
                        assert target_hit, f"captured pair ({i},{j}): tr ∉ {{0, {m}/6}}"
                        values.add("0" if tr.is_zero() else f"{m}/6")
                    else:
                        assert tr == sixth, f"disjoint pair ({i},{j}) not MU"
                        values.add("1/6")
            if shared:
                # capture must OCCUR, not merely be allowed (row-sum pigeonhole)
                assert values == {"0", f"{m}/6"}, \
                    f"captured pair ({i},{j}): zeros or {m}/6 missing"
            dichotomy.append({"pair": (i, j), "shared_order": m if shared else 1,
                              "trace_values": sorted(values)})
    n_mu = sum(1 for d in dichotomy if d["shared_order"] == 1)
    n_cap = len(dichotomy) - n_mu
    assert (n_mu, n_cap) == (36, 30)
    return {"pairs_mu": n_mu, "pairs_captured": n_cap,
            "statement": ("disjoint lines ⟺ MU (all 36 cross-traces = 1/6); "
                          "seam-sharing lines ⟺ captured (traces ∈ {0, m/6})"),
            "gens": gens, "projs": projs}


# ===========================================================================
# CORE 2 — the CRT bridge and the symmetry orbits
# ===========================================================================

def crt_bridge(comb: dict, spec: dict) -> dict:
    # Good–Thomas permutation: position k ↔ (k mod 2, k mod 3) ↦ 3(k%2) + (k%3)
    perm = [3 * (k % 2) + (k % 3) for k in range(6)]
    triple = build_triple()
    matches = []
    for bi, cols in enumerate(triple):
        hit = None
        for li in range(12):
            ok = True
            matched = []
            for col in cols:
                pcol = [ZERO] * 6
                for k in range(6):
                    pcol[perm[k]] = col[k]
                nrm = sum((pcol[i].conj() * pcol[i] for i in range(6)), Cyc())
                assert nrm == C1, "permuted column not exactly unit"
                # exact ray membership: some projector fixes Πb (⟨Πb, P Πb⟩ = 1;
                # for unit vectors and rank-1 orthoprojectors this is
                # Cauchy–Schwarz equality, hence ray membership)
                found = []
                for pi, p in enumerate(spec["projs"][li]):
                    val = Cyc()
                    for i in range(6):
                        for j in range(6):
                            val = val + pcol[i].conj() * p[i][j] * pcol[j]
                    if val == C1:
                        found.append(pi)
                if len(found) != 1:
                    ok = False
                    break
                matched.append(found[0])
            if ok:
                # ray-SET equality needs the matching to be a bijection
                assert sorted(matched) == list(range(6)), \
                    "columns collide on a projector"
                hit = li
                break
        assert hit is not None, f"canonical basis {bi} matches no line under Π"
        matches.append(hit)
    trip = tuple(sorted(matches))
    assert trip in set(comb["triples"]), "matched lines are not a maximal triple"

    # symmetry orbits of the 24 triples under SL/GL(2, Z6) — pure integers
    def act(M, p):
        return ((M[0][0] * p[0] + M[0][1] * p[1]) % 6,
                (M[1][0] * p[0] + M[1][1] * p[1]) % 6)

    line_index = {L: i for i, L in enumerate(comb["line_sets"])}
    mats = [((a, b), (c, d))
            for a in range(6) for b in range(6) for c in range(6) for d in range(6)
            if (a * d - b * c) % 6 in (1, 5)]
    sl = [M for M in mats if (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % 6 == 1]
    assert len(sl) == 144 and len(mats) == 288

    def orbits(group):
        triple_set = {t: None for t in comb["triples"]}
        orb_id, n_orbits = {}, 0
        for t in triple_set:
            if t in orb_id:
                continue
            n_orbits += 1
            stack = [t]
            orb_id[t] = n_orbits
            while stack:
                cur = stack.pop()
                for M in group:
                    img = tuple(sorted(
                        line_index[frozenset(act(M, p) for p in comb["line_sets"][li])]
                        for li in cur))
                    assert img in triple_set, "group action left the 24-triple set"
                    if img not in orb_id:
                        orb_id[img] = n_orbits
                        stack.append(img)
        return n_orbits

    return {"good_thomas_perm": perm, "canonical_triple_lines": list(trip),
            "orbits_SL2Z6": orbits(sl), "orbits_GL2Z6": orbits(mats)}


def main() -> int:
    a = board_a()
    print("BOARD A (IChingGo-8): 63 hexagrams = 9 isotropic territories × 7 — EXACT")
    print(f"  self-dual GF(8) basis {a['self_dual_basis']}; spectral side = round-3 tiling")

    comb = board_b_combinatorics()
    print("\nBOARD B (MUBGo-6) — combinatorial layer (pure integers):")
    print("  12 full lines (CRT-bijective with 3 Z₂-lines × 4 Z₃-lines)")
    print("  seam incidence: order-6 → 1 line, order-3 → 3, order-2 → 4")
    print("  THE CAP: no 4 pairwise almost-disjoint lines; exactly 24 maximal triples")

    spec = board_b_spectral(comb)
    print("\nBOARD B — spectral layer (exact Q(ζ₂₄)):")
    print(f"  {spec['pairs_mu']} disjoint pairs ⟹ MU (every cross-trace = 1/6 exactly)")
    print(f"  {spec['pairs_captured']} seam-sharing pairs ⟹ captured (traces ∈ {{0, m/6}})")
    print("  ⟹ THEOREM: the d=6 Weyl board seats at most THREE living groups")

    bridge = crt_bridge(comb, spec)
    print("\nCORE 2 — CRT bridge:")
    print(f"  Good–Thomas Π = {bridge['good_thomas_perm']}: canonical triple = "
          f"lines {bridge['canonical_triple_lines']} (a maximal triple ✓, exact)")
    print(f"  triple orbits: SL(2,Z₆) → {bridge['orbits_SL2Z6']} orbit(s), "
          f"GL(2,Z₆) → {bridge['orbits_GL2Z6']} orbit(s)")

    result = {
        "schema": "invariant_systems.mub6_iching_weyl_boards.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "board_a": a,
        "board_b_combinatorial": {
            "lines_count": 12, "seam_incidence": {"order2": 4, "order3": 3, "order6": 1},
            "cap": comb["cap"], "maximal_triples": 24,
            "crt_adjacency": "almost-disjoint ⟺ both CRT projections differ",
        },
        "board_b_spectral": {
            "pairs_mu": spec["pairs_mu"], "pairs_captured": spec["pairs_captured"],
            "dichotomy": spec["statement"],
            "arithmetic": "exact Q(zeta_24) Fractions; projectors as group averages",
        },
        "crt_bridge": {k: v for k, v in bridge.items()},
        "go_reading": {
            "board_8": "solved game: 9 territories, no contested point",
            "board_6": ("Weyl territory caps at 3 living groups (CRT pigeonhole); "
                        "the 4th group must leave monomial territory — its best "
                        "life anywhere is W = (88+3*sqrt6)/100 (rounds 1-4), at "
                        "exactly 72 placements, locally certified unbeatable"),
        },
        "non_claims": [
            "no_claim_that_non_weyl_bases_cannot_exceed_three_total_that_is_MUB6_itself",
            "lean_companion_owns_the_kernel_checked_combinatorial_layer",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"\nevidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
