#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""The d = 24 aligned product room: largest board dimension yet (Herm0(24), 575-dim).

Chain construction (aligned 3x8 product):
  A = the complete qutrit chain (_odd_prime_chain(3): standard + 3
      quadratic-phase bases — ALL 4 MUBs of C^3, the chain is COMPLETE),
  B = the first 4 bases of the GF(8) symplectic-spread chain (_gf8_chain():
      9 pairwise-MU bases of C^8, so 5 bases remain UNUSED),
  chain_i = A_i (x) B_i for i = 0..3:  d = 24, k = 4 = a+1 with a = 3.

This is exactly the hypothesis of the PRODUCT-CEILING LAW
(docs/PRODUCT_CEILING_LAW.md): k = a+1 aligned product
bases, A-chain complete, B_i pairwise MU. The law predicts the product
ceiling  f_prod = (d - a)/(d - 1) = 21/23 = 0.913043478...  — this module is
OUT-OF-SAMPLE TEST #3 of the law (after d=21: 9/10 and d=22: 20/21), at a
dimension the law has never seen, with a characteristic-2 Galois B-factor
(GF(8)) instead of an odd prime — the first non-prime B-side test.

Three law checks (replicating mub6_product_ceiling_law_verifier.check_room):
  1. ATTAINMENT — the predicted maximizer manifold: any alpha in C^3 tensor
     any column beta of an UNUSED GF(8) basis (chain indices 4..8) must hit
     21/23 to machine precision through the full projector machinery
     (Room.feasibility). The equality condition of the law holds here
     because the GF(8) chain is pairwise MU: every column of an unused
     basis is unbiased to all 4 used B_i. 40 (alpha, beta) combos.
  2. CEILING — randomized product ascent (Room.ascend_product, rank-1 snap
     on the (3,8) manifold) must never exceed 21/23 (+1e-9). 128 restarts.
  3. LEMMA-1 IDENTITY — for 20 random unit v in C^24, the direct formula
     f = 1 - sum_i sum_j (p_j^(i) - 1/24)^2 / (1 - 1/24) must agree with
     Room.feasibility (projector machinery) to machine precision.

Then THE ENTANGLED WALL of the d=24 k=4 room: unconstrained fixed-point
ascent (Room.ascend) with 1024 frozen-seed restarts (>= the 384 budget;
iters stay at the default 300), reporting the plateau structure honestly
(top value, fraction of restarts within 1e-6 of it, second plateau), the
defect 1 - f, the entangled advantage over the 21/23 product ceiling, and
the maximizer's Schmidt spectrum across the (3,8) bipartition. The defect
is placed on the measured composite ladder (d=6, 10, 12, 14, 15).

CONVERGENCE HONESTY AT d = 24: at 300 iters the fixed-point ascent is NOT
fully converged in this room (per-step gains ~1e-9 keep accumulating), so
the raw stage-1 values smear over ~1e-3 and the "fraction within 1e-6 of
the top" understates basin sizes. A deterministic POLISH stage therefore
re-ascends a fixed subset (the top 32 restarts plus every 32nd of the rank
order) with iters = 20000; the smear collapses onto discrete converged
plateaus, which are clustered and reported alongside the raw protocol
stats. Wall height, defect, advantage and Schmidt data come from the
polished maximizer; raw stage-1 numbers are kept for protocol
comparability with the earlier wall-study rooms.

Finally the k = 1..3 prefix doors: each must be OPEN (f = 1.0 attained by
the next aligned product basis chain[k], verified column-by-column through
Room.feasibility), with a brief 16-restart ascent per room as a sampler
cross-check (a sampled miss below a known-open door is recorded honestly —
the d=12 k=3 room taught us the true-max basin can be tiny).

HONESTY: all sampled maxima are LOWER bounds on the true maxima. The law
test is machine-precision attainment plus no-exceed sampling — supporting
evidence for an already twice-refereed theorem, not a new proof. Walls are
evidence for the certificate lanes (interval/SOS/Lean), not theorems.
"""
from __future__ import annotations

import json
import math
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from mub6_projector_polytope_invariants import (
    _gf8_chain, _odd_prime_chain, verify_chain,
)
from mub6_projector_polytope_wall_study import Room, schmidt_spectrum
from mub6_product_ceiling_law_verifier import feasibility_identity_residual

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "d24-aligned-product-room-2026-06-11.json")

RNG = np.random.default_rng(24230611)  # frozen seed — replayable evidence
# NOTE: Room.ascend_product draws its restart vectors from the wall-study
# module's own frozen RNG (seed 15061126); with this module's fixed call
# order the whole run is deterministic end to end.

A_DIM = 3
B_DIM = 8
D = 24
K = 4                                   # = a + 1: the A-chain is complete
PREDICTED = (D - A_DIM) / (D - 1)       # 21/23 — the law's out-of-sample bet

LADDER = {                              # measured wall defects (wall study)
    "d=6 k=3": 0.046515,
    "d=10 k=3": 0.022446,
    "d=12 k=4": 0.022276,
    "d=14 k=3": 0.005940,
    "d=15 k=4": 0.028222,
}

WALL_RESTARTS = 1024                    # budget floor was 384
PRODUCT_RESTARTS = 128                  # budget floor was 64
PREFIX_RESTARTS = 16


def random_unit(d: int) -> np.ndarray:
    v = RNG.standard_normal(d) + 1j * RNG.standard_normal(d)
    return v / np.linalg.norm(v)


def build_chain() -> tuple[list[np.ndarray], list[np.ndarray], list[np.ndarray]]:
    """A = complete qutrit chain, B = GF(8) chain; aligned product, verified."""
    a_chain = _odd_prime_chain(3)       # 4 bases — complete for C^3
    b_chain = _gf8_chain()              # 9 bases — pairwise MU in C^8
    assert len(a_chain) == 4 and len(b_chain) == 9
    chain = [np.kron(a_chain[i], b_chain[i]) for i in range(K)]
    verify_chain(D, chain)              # unitarity + pairwise MU, or crash
    return a_chain, b_chain, chain


def law_test(room: Room, used: list[np.ndarray], b_chain: list[np.ndarray]) -> dict:
    """Out-of-sample law test #3 — the three checks of check_room at d=24."""
    # 1. attainment manifold: any alpha (x) (unused-GF(8)-basis column beta)
    attain_errs = []
    for unused in b_chain[K:]:                       # bases 4..8 — 5 of them
        for col in range(0, B_DIM, 2):               # 4 columns per basis
            beta = unused[:, col]
            for _ in range(2):                       # 2 random alphas each
                alpha = random_unit(A_DIM)
                f = room.feasibility(np.kron(alpha, beta))
                attain_errs.append(abs(f - PREDICTED))
    # 2. sampled product ceiling: rank-1-snap ascent must not exceed 21/23
    product_vals = [room.ascend_product((A_DIM, B_DIM))[1]
                    for _ in range(PRODUCT_RESTARTS)]
    sampled = float(max(product_vals))
    # 3. Lemma-1 identity spot checks (direct formula vs projector machinery)
    identity_errs = [feasibility_identity_residual(room, used, random_unit(D))
                     for _ in range(20)]
    return {
        "predicted_ceiling": round(PREDICTED, 12),
        "predicted_ceiling_exact": "21/23",
        "attainment_combos": len(attain_errs),
        "attainment_max_error": float(max(attain_errs)),
        "product_restarts": PRODUCT_RESTARTS,
        "sampled_product_max": round(sampled, 12),
        "sampled_minus_predicted": float(sampled - PREDICTED),
        "lemma1_identity_checks": len(identity_errs),
        "lemma1_identity_max_error": float(max(identity_errs)),
        "equality_condition_note": ("unit beta unbiased to the 4 used GF(8) "
                                    "bases exists: any column of bases 4..8 "
                                    "(the GF(8) chain is pairwise MU)"),
        "pass": bool(max(attain_errs) < 1e-9
                     and sampled <= PREDICTED + 1e-9
                     and max(identity_errs) < 1e-9),
    }


def entangled_wall(room: Room) -> dict:
    """Unconstrained ascent: the d=24 k=4 wall, with plateau structure.

    Stage 1: WALL_RESTARTS frozen-seed restarts at the protocol's 300 iters.
    Stage 2: deterministic polish (iters=20000) of the top 32 restarts plus
    every 32nd of the rank order — the raw smear collapses onto converged
    plateaus, clustered at tolerance 1e-7 (observed cluster gaps ~1e-3).
    """
    values = np.empty(WALL_RESTARTS)
    vectors: list[np.ndarray] = []
    for i in range(WALL_RESTARTS):
        v0 = RNG.standard_normal(D) + 1j * RNG.standard_normal(D)
        v, val = room.ascend(v0)
        values[i] = val
        vectors.append(v)
        if (i + 1) % 32 == 0:
            print(f"  ascent {i + 1:>4}/{WALL_RESTARTS} · running max "
                  f"{values[:i + 1].max():.9f}", flush=True)
    raw_best = float(values.max())
    raw_plateau = int(np.sum(values > raw_best - 1e-6))
    raw_below = values[values < raw_best - 1e-6]

    order = np.argsort(values)[::-1]
    polish_idx = sorted(set(order[:32]) | set(order[::32]))
    print(f"  polishing {len(polish_idx)} restarts (top 32 + every 32nd "
          f"of rank order) at iters=20000 ...", flush=True)
    best, best_v = -1.0, None
    polished = []
    for n, idx in enumerate(polish_idx):
        v, val = room.ascend(vectors[idx], iters=20000)
        polished.append(val)
        if val > best:
            best, best_v = val, v
        if (n + 1) % 16 == 0:
            print(f"  polish {n + 1:>3}/{len(polish_idx)} · converged max "
                  f"{best:.9f}", flush=True)
    assert best_v is not None
    # cluster the polished values into converged plateaus
    clusters: list[list[float]] = []
    for val in sorted(polished, reverse=True):
        if clusters and clusters[-1][0] - val < 1e-7:
            clusters[-1].append(val)
        else:
            clusters.append([val])
    plateau_table = [{"value": round(c[0], 9), "polished_hits": len(c)}
                     for c in clusters]

    defect = 1.0 - best
    ladder = dict(LADDER)
    ladder["d=24 k=4 (this room)"] = round(defect, 9)
    ranked = sorted(ladder.items(), key=lambda kv: -kv[1])
    position = [name for name, _ in ranked].index("d=24 k=4 (this room)")
    return {
        "restarts": WALL_RESTARTS,
        "iters_per_restart": 300,
        "raw_stage1": {
            "sampled_max_feasibility": round(raw_best, 9),
            "plateau_hits_within_1e6": raw_plateau,
            "plateau_fraction": round(raw_plateau / WALL_RESTARTS, 4),
            "second_plateau": round(float(np.max(raw_below))
                                    if raw_below.size else raw_best, 9),
            "note": ("300-iter values are UNDER-CONVERGED in this room "
                     "(smear ~1e-3); kept for protocol comparability"),
        },
        "polish": {
            "subset": "top 32 by stage-1 value + every 32nd of rank order",
            "count": len(polish_idx),
            "iters": 20000,
            "converged_plateaus": plateau_table,
        },
        "sampled_max_feasibility": round(best, 9),
        "wall_defect_upper_bound": round(defect, 9),
        "second_plateau_converged": (plateau_table[1]["value"]
                                     if len(plateau_table) > 1 else None),
        "product_ceiling": round(PREDICTED, 12),
        "entangled_advantage_over_product_ceiling": round(best - PREDICTED, 9),
        "maximizer_schmidt_3x8": schmidt_spectrum(best_v, (A_DIM, B_DIM)),
        "ladder_defects_sorted_desc": ranked,
        "ladder_placement": (f"{position + 1} of {len(ranked)} walls, "
                             f"descending by defect"),
    }


def prefix_doors(chain: list[np.ndarray]) -> list[dict]:
    """k = 1..3 prefixes: the next aligned product basis must open the door."""
    doors = []
    for k in range(1, K):
        room = Room(D, chain[:k], f"d=24 k={k} prefix")
        next_feas = [room.feasibility(chain[k][:, col]) for col in range(D)]
        attained = float(min(next_feas))             # weakest column governs
        sampled = max(room.ascend(RNG.standard_normal(D)
                                  + 1j * RNG.standard_normal(D))[1]
                      for _ in range(PREFIX_RESTARTS))
        doors.append({
            "k": k,
            "next_basis_min_column_feasibility": round(attained, 12),
            "next_basis_max_error": float(max(abs(f - 1.0) for f in next_feas)),
            "sampled_max_feasibility_16_restarts": round(float(sampled), 9),
            "door": "open" if attained > 1 - 1e-9 else
                    f"NOT OPEN (min column {attained})",
        })
    return doors


def main() -> int:
    print(f"d=24 aligned product room: A = qutrit chain (complete, 4 bases) "
          f"(x) B = GF(8) chain bases 0..3 — k = {K}, a = {A_DIM}")
    a_chain, b_chain, chain = build_chain()
    print("chain verified: 4 unitary bases, pairwise mutually unbiased")

    room = Room(D, chain, "d=24 after k=4 aligned product (a-chain complete)")
    span_dim = room.span.shape[0]
    print(f"span {span_dim}/{K * (D - 1)} expected · residual "
          f"{D * D - 1 - span_dim} of {D * D - 1}")

    print(f"\n[law] OUT-OF-SAMPLE TEST #3 — predicted ceiling 21/23 "
          f"= {PREDICTED:.9f}")
    law = law_test(room, chain, b_chain)
    print(f"  attainment ({law['attainment_combos']} combos) max err "
          f"{law['attainment_max_error']:.2e}")
    print(f"  sampled product max {law['sampled_product_max']} "
          f"(delta {law['sampled_minus_predicted']:+.2e}, "
          f"{law['product_restarts']} restarts)")
    print(f"  lemma-1 identity max err {law['lemma1_identity_max_error']:.2e}")
    print(f"  verdict: {'PASS' if law['pass'] else 'FAIL'}")

    print(f"\n[wall] entangled ascent, {WALL_RESTARTS} restarts "
          f"(frozen seed {24230611})")
    wall = entangled_wall(room)
    raw = wall["raw_stage1"]
    print(f"  raw 300-iter: max {raw['sampled_max_feasibility']} · within "
          f"1e-6 {raw['plateau_hits_within_1e6']}/{wall['restarts']} · 2nd "
          f"{raw['second_plateau']} (under-converged smear)")
    print(f"  converged: max {wall['sampled_max_feasibility']} (defect <= "
          f"{wall['wall_defect_upper_bound']}) · plateaus "
          + ", ".join(f"{p['value']} (x{p['polished_hits']})"
                      for p in wall["polish"]["converged_plateaus"][:5]))
    print(f"  entangled advantage over 21/23: "
          f"{wall['entangled_advantage_over_product_ceiling']}")
    print(f"  maximizer Schmidt (3,8): {wall['maximizer_schmidt_3x8']}")
    print("  ladder (defect desc):")
    for name, dft in wall["ladder_defects_sorted_desc"]:
        print(f"    {name:<24} {dft}")

    print("\n[doors] k = 1..3 prefixes")
    doors = prefix_doors(chain)
    for door in doors:
        print(f"  k={door['k']}: next-basis min column feasibility "
              f"{door['next_basis_min_column_feasibility']} · sampled "
              f"{door['sampled_max_feasibility_16_restarts']} · {door['door']}")

    result = {
        "schema": "invariant_systems.mub6_d24_aligned_product_room.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "room": {
            "d": D, "a": A_DIM, "b": B_DIM, "k": K,
            "a_chain": "complete qutrit chain (_odd_prime_chain(3), 4 bases)",
            "b_chain": "_gf8_chain() bases 0..3 of 9 (5 unused remain)",
            "construction": "chain_i = kron(A_i, B_i), i = 0..3; verify_chain(24, chain) passed",
            "ambient_dim_herm0": D * D - 1,
            "span_dim": int(span_dim),
            "expected_span_dim": K * (D - 1),
            "residual_dim": int(D * D - 1 - span_dim),
        },
        "law": ("PRODUCT_CEILING_LAW.md: f_prod = (d - a)/(d - 1) for k = a+1 "
                "aligned product bases with complete A-chain and pairwise-MU "
                "B_i; out-of-sample test #3 (after d=21: 9/10, d=22: 20/21); "
                "first characteristic-2 (GF(8)) B-side test"),
        "law_test": law,
        "entangled_wall": wall,
        "prefix_doors": doors,
        "seeds": {"module_rng": 24230611,
                  "wall_study_rng_for_ascend_product": 15061126},
        "non_claims": [
            "sampled_maxima_are_lower_bounds_on_true_maxima",
            "law_test_is_machine_precision_attainment_plus_no_exceed_sampling_not_a_new_proof",
            "plateau_clustering_is_evidence_not_a_global_optimality_proof",
            "polish_subset_is_rank_biased_plateau_hit_counts_are_not_basin_mass_estimates",
            "walls_remain_for_the_certificate_lanes_interval_sos_lean",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"\nevidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0 if law["pass"] and all(d["door"] == "open" for d in doors) else 1


if __name__ == "__main__":
    raise SystemExit(main())
