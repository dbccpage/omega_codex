#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Verifier for the product-ceiling law f_prod = (d − a)/(d − 1).

Three independent checks per room (PRODUCT_CEILING_LAW.md):

1. ATTAINMENT — the predicted maximizer manifold (any α, β from an unused
   B-side basis) hits the ceiling exactly: feasibility computed through the
   full projector machinery equals (d−a)/(d−1) to machine precision, for
   several random α and every unused-basis β.
2. CEILING — randomized product ascent (the wall study's rank-1-snap
   iteration) never exceeds the predicted value (sampled, frozen seed).
3. OUT-OF-SAMPLE — rooms the law has never seen: d = 21 (3×7, k = 4,
   predicted 9/10) and d = 22 (2×11, k = 3, predicted 20/21).

Also re-verifies the feasibility identity (Lemma 1) directly: for random
unit v, 1 − Σ_i Σ_j (p_j − 1/d)² / (1 − 1/d) equals ‖R Q_v‖²/‖Q_v‖².
"""
from __future__ import annotations

import json
import math
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from mub6_projector_polytope_invariants import (
    CHAINS, _odd_prime_chain, _qubit_chain, verify_chain,
)
from mub6_projector_polytope_wall_study import Room

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "product-ceiling-law-verification-2026-06-11.json")

RNG = np.random.default_rng(11062026)


def random_unit(d: int) -> np.ndarray:
    v = RNG.standard_normal(d) + 1j * RNG.standard_normal(d)
    return v / np.linalg.norm(v)


def feasibility_identity_residual(room: Room, bases: list[np.ndarray], v: np.ndarray) -> float:
    """|direct Lemma-1 value − projector-machinery value| for one vector."""
    d = room.d
    total = 0.0
    for basis in bases:
        p = np.abs(basis.conj().T @ v) ** 2
        total += float(np.sum((p - 1.0 / d) ** 2))
    lemma1 = 1.0 - total / (1.0 - 1.0 / d)
    return abs(lemma1 - room.feasibility(v))


def check_room(a: int, a_chain: list[np.ndarray], b: int, b_chain: list[np.ndarray],
               *, label: str) -> dict:
    d = a * b
    k = a + 1
    used = [np.kron(a_chain[i], b_chain[i]) for i in range(k)]
    verify_chain(d, used)
    room = Room(d, used, label)
    predicted = (d - a) / (d - 1)

    # 1. attainment manifold: any α ⊗ (unused-basis β)
    attain_errs = []
    for unused in b_chain[k:]:
        for col in range(0, b, max(1, b // 3)):
            beta = unused[:, col]
            for _ in range(3):
                alpha = random_unit(a)
                f = room.feasibility(np.kron(alpha, beta))
                attain_errs.append(abs(f - predicted))
    # 2. sampled ceiling: product ascent must not exceed the prediction
    sampled = max(room.ascend_product((a, b))[1] for _ in range(160))
    # 3. Lemma-1 identity spot checks
    identity_errs = [feasibility_identity_residual(room, used, random_unit(d))
                     for _ in range(20)]

    return {
        "room": label, "a": a, "b": b, "d": d, "k": k,
        "predicted_ceiling": round(predicted, 12),
        "attainment_max_error": float(max(attain_errs)),
        "sampled_product_max": round(float(sampled), 12),
        "sampled_minus_predicted": float(sampled - predicted),
        "lemma1_identity_max_error": float(max(identity_errs)),
        "pass": bool(max(attain_errs) < 1e-9
                     and sampled <= predicted + 1e-9
                     and max(identity_errs) < 1e-9),
    }


def main() -> int:
    qutrit = _odd_prime_chain(3)
    rooms = [
        check_room(2, _qubit_chain(), 3, qutrit, label="2x3 (d=6)"),
        check_room(2, _qubit_chain(), 5, _odd_prime_chain(5), label="2x5 (d=10)"),
        check_room(2, _qubit_chain(), 7, _odd_prime_chain(7), label="2x7 (d=14)"),
        check_room(3, qutrit, 5, _odd_prime_chain(5), label="3x5 (d=15)"),
        # OUT-OF-SAMPLE: the law has never seen these rooms
        check_room(3, qutrit, 7, _odd_prime_chain(7), label="3x7 (d=21) OUT-OF-SAMPLE"),
        check_room(2, _qubit_chain(), 11, _odd_prime_chain(11), label="2x11 (d=22) OUT-OF-SAMPLE"),
    ]
    result = {
        "schema": "invariant_systems.mub6_product_ceiling_law_verification.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "law": "f_prod = (d - a)/(d - 1) for k = a+1 product bases with a completed A-factor and an extendable B-factor (PRODUCT_CEILING_LAW.md)",
        "rooms": rooms,
        "all_pass": all(r["pass"] for r in rooms),
        "non_claims": [
            "sampled_ceiling_checks_are_evidence_the_attainment_check_is_exact_to_machine_precision",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    for r in rooms:
        mark = "PASS" if r["pass"] else "FAIL"
        print(f"[{mark}] {r['room']}: predicted {r['predicted_ceiling']}"
              f" · attain err {r['attainment_max_error']:.2e}"
              f" · sampled {r['sampled_product_max']}"
              f" (Δ {r['sampled_minus_predicted']:+.2e})"
              f" · lemma1 err {r['lemma1_identity_max_error']:.2e}")
    print(f"\nall_pass: {result['all_pass']}")
    print(f"evidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0 if result["all_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
