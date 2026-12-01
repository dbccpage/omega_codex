#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""d=16 room scan — the fourth prime-power room on the board (after 4, 8, 9).

Standalone runner: emulates the scan() logic of
mub6_projector_polytope_invariants for d = 16 ONLY (the full main is far too
slow once d=16 joins CHAINS with default sampling). Per prefix k = 1..17:
span + residual dims, next-known-basis feasibility, and a modest sampled
ascent (8 restarts x 200 steps) for k <= 6 — sampling skipped for k > 6
(speed; the next known basis is authoritative and attains 1.0). At k = 17
the residual must vanish EXACTLY: 17*15 = 255 = dim Herm0(16) — complete
tiling. Evidence includes the dual-basis pair (B, B*) and the honest
correction about self-dual bases at n = 4 (they DO exist; the 'n odd or
n = 2 mod 4' iff is the self-dual NORMAL basis criterion)."""
from __future__ import annotations

import json
import time
from datetime import datetime, timezone

from mub6_projector_polytope_invariants import (
    CHAINS, REPO_ROOT, _gf16_dual_basis, configuration_vectors, feasibility,
    max_feasibility, residual_projector, verify_chain)

EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "d16-room-2026-06-12.json")
SAMPLED_K_MAX, RESTARTS, STEPS = 6, 8, 200


def _poly(e: int) -> str:
    terms = [("1", "t", "t^2", "t^3")[i] for i in range(4) if (e >> i) & 1]
    return " + ".join(terms) if terms else "0"


def main() -> int:
    t0 = time.time()
    d = 16
    chain = CHAINS[d]
    assert len(chain) == d + 1 == 17, "expected the complete 17-chain"
    verify_chain(d, chain)
    print(f"[{time.time()-t0:7.1f}s] construction verified: 17 MUBs of C^16",
          flush=True)
    basis_b, basis_dual = _gf16_dual_basis()

    ambient = d * d - 1                          # 255 = dim Herm0(16)
    rooms = []
    for k in range(1, len(chain) + 1):
        config = configuration_vectors(chain[:k])
        p_res, rank = residual_projector(config, ambient)
        residual_dim = ambient - rank
        attained = None
        if k < len(chain):
            attained = round(max(feasibility(chain[k][:, col], p_res)
                                 for col in range(d)), 10)
        sampled = None
        if residual_dim > 0 and k <= SAMPLED_K_MAX:
            sampled = round(max_feasibility(d, p_res, restarts=RESTARTS,
                                            steps=STEPS), 6)
        if residual_dim == 0:
            door = "complete (residual 0 — exact tiling)"
        elif (attained is not None and attained > 1 - 1e-9) or (
                sampled is not None and sampled > 1 - 1e-4):
            door = "open"
        else:
            door = f"wall (defect {round(1 - (sampled or 0.0), 6)})"
        rooms.append({
            "d": d, "k": k,
            "vectors": int(config.shape[0]),
            "span_dim": rank,
            "expected_span_dim": k * (d - 1),
            "residual_dim": residual_dim,
            "next_known_basis_feasibility": attained,
            "sampled_max_feasibility": sampled,
            "sampling": (f"{RESTARTS} restarts x {STEPS} steps"
                         if sampled is not None else
                         f"skipped (k > {SAMPLED_K_MAX} — next-known basis "
                         "authoritative)"),
            "door": door,
        })
        print(f"[{time.time()-t0:7.1f}s] k={k:2d}: span {rank:3d}/{k*(d-1):3d}"
              f" residual {residual_dim:3d} · next-known {attained}"
              f" · sampled {sampled} · {door}", flush=True)

    assert rooms[-1]["span_dim"] == 255 and rooms[-1]["residual_dim"] == 0, \
        "complete tiling failed: 17*15 = 255 = dim Herm0(16) expected"
    assert all(r["span_dim"] == r["expected_span_dim"] for r in rooms)
    assert all(r["next_known_basis_feasibility"] > 1 - 1e-9
               for r in rooms[:-1]), "a door below k=17 is not open"

    payload = {
        "schema": "invariant_systems.mub6_d16_room_scan.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "d": d,
        "construction": {
            "field": "GF(16) = F2[t]/(t^4+t+1), elements as 4-bit ints (bit i = t^i)",
            "spread": "C_a = {(x, a*x) : x in GF(16)*} for a in GF(16), plus the "
                      "pure-Z class {(0, z)} — 17 maximal isotropic classes "
                      "partitioning the 255 nontrivial 4-qubit Paulis",
            "pauli_convention": "W(x,z) = X(coords_B(x)) Z(coords_B*(z)) — the "
                                "dual-basis split makes the binary symplectic form "
                                "equal tr(xz') + tr(zx')",
            "basis_B": list(basis_b),
            "basis_B_poly": [_poly(e) for e in basis_b],
            "basis_B_dual": list(basis_dual),
            "basis_B_dual_poly": [_poly(e) for e in basis_dual],
            "duality_check": "tr(b_i * b*_j) == delta_ij verified exactly over F2",
            "commutation_check": "exact integer symplectic isotropy per class (no floats)",
            "eigenbasis_method": "sequential eigenspace refinement via eigh on W or iW "
                                 "(every Pauli word squares to +-I); the gf8 angle-sort "
                                 "pattern was unsafe here (-1 +- eps*i wraps at +-pi) and "
                                 "was caught by the joint-eigenvector guard",
            "verified": "verify_chain(16): unitarity + pairwise mutual unbiasedness, 17 bases",
        },
        "self_dual_basis_correction": {
            "brief_claimed": "Seroussi-Lempel: self-dual bases of GF(2^n)/F2 exist iff "
                             "n odd or n == 2 mod 4; n=4 excluded",
            "found": "exhaustion finds EXACTLY TWO self-dual unordered 4-sets at n=4: "
                     "{8,11,13,15} and {9,10,12,14} (as 4-bit ints); neither is "
                     "Frobenius-closed, so neither is a NORMAL basis",
            "resolution": "the quoted iff is the Lempel-Weinberger criterion for "
                          "self-dual NORMAL bases; Seroussi-Lempel 1980 gives plain "
                          "self-dual bases of GF(q^m)/GF(q) iff q even or q,m both odd "
                          "— q=2 always works; the dual-basis split used here is the "
                          "GENERAL construction, exercised deliberately",
        },
        "ambient_dim": ambient,
        "rooms": rooms,
        "runtime_seconds": round(time.time() - t0, 1),
        "non_claims": [
            "sampled_max_feasibility_is_a_lower_bound_not_a_certificate",
            "sampling_skipped_for_k_gt_6_those_doors_decided_by_next_known_basis_only",
            "numerical_verification_at_1e-8_tolerance_not_kernel_checked",
            "says_nothing_about_the_d6_or_d10_walls",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(payload, indent=2) + "\n",
                             encoding="utf-8")
    print(f"[{time.time()-t0:7.1f}s] evidence: "
          f"{EVIDENCE_PATH.relative_to(REPO_ROOT)}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
