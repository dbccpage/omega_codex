#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Wall study: tighten the composite fourth-simplex walls and dissect them.

For unit v the centered projector Q_v = vv* − I/d has constant HS norm
1 − 1/d, so fourth-simplex feasibility maximization reduces to maximizing
g(v) = <Q_v, R(Q_v)> where R is the orthogonal projection of Herm0(d) onto
the residual subspace after the known MUB simplices. The gradient is
2·R(Q_v)·v, giving a fast fixed-point ascent v <- normalize(R(Q_v) v)
(with steepest-ascent polish) — thousands of restarts instead of dozens.

Diagnostics per room:
  - tightened sampled max feasibility + a convergence histogram (how many
    independent restarts reach the top plateau — clustering is evidence,
    not proof, that the plateau is the global max);
  - PRODUCT-CONSTRAINED max (ascent projected to the a⊗b manifold): the
    qubit factor of every composite triple here is the complete {Z,X,Y}
    chain, so any fourth product basis is impossible and the product
    ceiling should sit far below the entangled one;
  - the maximizer's Schmidt spectrum across the natural bipartition —
    compared at d = 6 with the covering lemma's entangled-shift minimizer
    B(pi/8), whose Schmidt vector is (cos(pi/8), sin(pi/8)).

Rooms: the open-case walls d=6 and d=10 (k=3), plus d=14 (k=3, third
composite wall) and d=15 (k=3 AND k=4: a fourth product MUB exists at
k=3 — blind-validation door — while k=4 is fresh territory).

All sampled values are LOWER bounds on the true maxima; walls remain
evidence for the certificate lanes, not theorems.
"""
from __future__ import annotations

import cmath
import json
import math
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from mub6_projector_polytope_invariants import (
    CHAINS, _composite_product_triple, _odd_prime_chain, _qubit_chain,
    configuration_vectors, herm_to_real, verify_chain,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "projector-polytope-wall-study-2026-06-11.json")

RNG = np.random.default_rng(15061126)  # frozen seed — replayable


def real_to_herm(q: np.ndarray, d: int) -> np.ndarray:
    """Inverse of herm_to_real (same ordering and sqrt(2) convention)."""
    m = np.zeros((d, d), dtype=complex)
    m[np.diag_indices(d)] = q[:d]
    n_off = d * (d - 1) // 2
    re = q[d:d + n_off] / math.sqrt(2.0)
    im = q[d + n_off:] / math.sqrt(2.0)
    iu = np.triu_indices(d, k=1)
    m[iu] = re + 1j * im
    m[(iu[1], iu[0])] = re - 1j * im
    return m


class Room:
    def __init__(self, d: int, bases: list[np.ndarray], label: str) -> None:
        verify_chain(d, bases)
        self.d = d
        self.label = label
        config = configuration_vectors(bases)
        _, s, vt = np.linalg.svd(config, full_matrices=False)
        self.span = vt[: int(np.sum(s > 1e-9))]
        self.norm2 = 1.0 - 1.0 / d

    def residual_apply(self, herm: np.ndarray) -> np.ndarray:
        q = herm_to_real(herm)
        rq = q - self.span.T @ (self.span @ q)
        return real_to_herm(rq, self.d)

    def feasibility(self, v: np.ndarray) -> float:
        v = v / np.linalg.norm(v)
        qm = np.outer(v, v.conj()) - np.eye(self.d) / self.d
        rqm = self.residual_apply(qm)
        return float(np.real(np.tensordot(qm.conj(), rqm, axes=2))) / self.norm2

    def ascend(self, v: np.ndarray, iters: int = 300, tol: float = 1e-13) -> tuple[np.ndarray, float]:
        """Fixed-point ascent v <- normalize(R(Q_v) v); gradient = 2 R(Q_v) v."""
        v = v / np.linalg.norm(v)
        last = -1.0
        for _ in range(iters):
            qm = np.outer(v, v.conj()) - np.eye(self.d) / self.d
            m = self.residual_apply(qm)
            w = m @ v
            nw = np.linalg.norm(w)
            if nw < 1e-14:
                break
            v = w / nw
            current = self.feasibility(v)
            if abs(current - last) < tol:
                break
            last = current
        return v, self.feasibility(v)

    def ascend_product(self, shape: tuple[int, int], iters: int = 300) -> tuple[np.ndarray, float]:
        """Projected power ascent on the product manifold a⊗b: each step maps
        v <- R(Q_v) v then snaps to the nearest product state (rank-1 SVD of
        the reshaped vector)."""
        a, b = shape
        v = (RNG.standard_normal(self.d) + 1j * RNG.standard_normal(self.d))
        v /= np.linalg.norm(v)

        def snap(u: np.ndarray) -> np.ndarray:
            mat = u.reshape(a, b)
            uu, ss, vv = np.linalg.svd(mat)
            return np.kron(uu[:, 0], vv[0])

        v = snap(v)
        for _ in range(iters):
            qm = np.outer(v, v.conj()) - np.eye(self.d) / self.d
            w = self.residual_apply(qm) @ v
            if np.linalg.norm(w) < 1e-14:
                break
            v = snap(w / np.linalg.norm(w))
        return v, self.feasibility(v)


def schmidt_spectrum(v: np.ndarray, shape: tuple[int, int]) -> list[float]:
    s = np.linalg.svd(v.reshape(shape), compute_uv=False)
    return [round(float(x), 6) for x in s]


def study_room(d: int, bases: list[np.ndarray], label: str,
               bipartition: tuple[int, int], *, restarts: int = 2048,
               product_restarts: int = 256) -> dict:
    room = Room(d, bases, label)
    best_v: np.ndarray | None = None
    best = -1.0
    values = []
    for _ in range(restarts):
        v0 = RNG.standard_normal(d) + 1j * RNG.standard_normal(d)
        v, val = room.ascend(v0)
        values.append(val)
        if val > best:
            best, best_v = val, v
    values_arr = np.array(values)
    plateau = int(np.sum(values_arr > best - 1e-6))

    product_best = -1.0
    for _ in range(product_restarts):
        _, val = room.ascend_product(bipartition)
        product_best = max(product_best, val)

    assert best_v is not None
    return {
        "d": d, "label": label, "restarts": restarts,
        "sampled_max_feasibility": round(best, 9),
        "wall_defect_upper_bound": round(1.0 - best, 9),
        "plateau_hits": plateau,
        "plateau_fraction": round(plateau / restarts, 4),
        "second_plateau": round(float(np.max(values_arr[values_arr < best - 1e-6]))
                                if np.any(values_arr < best - 1e-6) else best, 9),
        "product_constrained_max": round(product_best, 9),
        "entangled_advantage": round(best - product_best, 9),
        "maximizer_schmidt": schmidt_spectrum(best_v, bipartition),
    }


def main() -> int:
    d5 = _odd_prime_chain(5)
    d7 = _odd_prime_chain(7)
    qutrit = _odd_prime_chain(3)
    d15_chain = [np.kron(qutrit[i], d5[i]) for i in range(4)]
    verify_chain(15, d15_chain)

    rooms = [
        study_room(6, CHAINS[6], "d=6 after the known triple (THE wall)", (2, 3)),
        study_room(10, CHAINS[10], "d=10 after the known triple", (2, 5),
                   restarts=1024),
        study_room(14, _composite_product_triple(_qubit_chain(), d7),
                   "d=14 after the product triple", (2, 7), restarts=1024),
        study_room(15, d15_chain[:3], "d=15 after k=3 (4th product EXISTS)",
                   (3, 5), restarts=512),
        study_room(15, d15_chain[:4], "d=15 after k=4 (fresh territory)",
                   (3, 5), restarts=1024),
    ]
    pi8 = [round(math.cos(math.pi / 8), 6), round(math.sin(math.pi / 8), 6)]
    result = {
        "schema": "invariant_systems.mub6_projector_polytope_wall_study.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "method": ("fixed-point ascent v <- normalize(R(Q_v) v) (gradient "
                   "2 R(Q_v) v), frozen seed; product manifold via rank-1 "
                   "snap; sampled values are LOWER bounds on true maxima"),
        "covering_lemma_reference": {
            "entangled_shift_minimizer_schmidt_at_pi_over_8": pi8,
            "note": "compare with d=6 maximizer_schmidt",
        },
        "rooms": rooms,
        "non_claims": [
            "plateau_clustering_is_evidence_not_a_global_optimality_proof",
            "walls_remain_for_the_certificate_lanes_interval_sos_lean",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    for room in rooms:
        print(f"{room['label']}\n"
              f"  max {room['sampled_max_feasibility']} "
              f"(defect ≤ {room['wall_defect_upper_bound']}) · plateau "
              f"{room['plateau_hits']}/{room['restarts']} "
              f"({room['plateau_fraction']*100:.1f}%) · 2nd plateau {room['second_plateau']}\n"
              f"  product-constrained {room['product_constrained_max']} · "
              f"entangled advantage {room['entangled_advantage']}\n"
              f"  maximizer Schmidt {room['maximizer_schmidt']}")
    print(f"\nB(pi/8) Schmidt reference: {pi8}")
    print(f"evidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
