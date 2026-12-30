"""CHSH with a discarded and a retained error-syndrome record.

Alice holds an n-qubit phase-flip code block (n = 1 or 2), Bob holds one
noiseless qubit, and the pair starts in the encoded maximally entangled state.
Each of Alice's qubits suffers an independent Z error with probability p.

  discard: recover with a fixed rule, forget the syndrome, use one fixed
           logical readout for every trial.
  retain:  keep the syndrome and let Alice's logical readout depend on it.

Source, noise and Bob's two observables are identical in both comparisons and
no trial is dropped. The score is S = E00 + E01 + E10 - E11, as in Section 3.2.

Every score is computed twice: from a closed form, and by enumerating the 2**n
error branches as state vectors with explicit observables. Floating point; this
is a numerical replay of a written derivation, not a Lean result.

    python syndrome_record_chsh.py --write   # regenerate the receipt
    python syndrome_record_chsh.py --check   # refuse if the receipt drifted
"""
from __future__ import annotations

import argparse
import json
from functools import reduce
from itertools import product
from math import sqrt
from pathlib import Path

import numpy as np

RECEIPT = Path(__file__).resolve().parents[1] / "docs" / "syndrome_record_chsh_receipt.json"
TSIRELSON = 2 * sqrt(2)
# Leading coefficient of the deficit 2*sqrt(2) - S as p tends to zero.
LEADING = {"one_qubit": TSIRELSON, "discard": TSIRELSON, "retain": 4 * sqrt(2) - 4}
CHECKPOINT = {"p": 1e-4, "discard": 2.828144296177, "retain": 2.828261427606}
GRID = (0.0, 1e-4, 1e-3, 1e-2, 0.05, 0.1, 0.25, 0.5)

I2 = np.eye(2)
X = np.array([[0.0, 1.0], [1.0, 0.0]])
Z = np.diag([1.0, -1.0])
PLUS, MINUS = np.array([1.0, 1.0]) / sqrt(2), np.array([1.0, -1.0]) / sqrt(2)
KET = (np.array([1.0, 0.0]), np.array([0.0, 1.0]))


def kron(*factors):
    return reduce(np.kron, factors)


def _domain(p):
    if not 0 <= p <= 0.5:
        raise ValueError("phase-flip probability must lie in [0, 1/2]")


def closed_form(p, n, record):
    """Attained score; see Section 6.4 for the derivation."""
    _domain(p)
    if n not in (1, 2) or record not in ("discard", "retain"):
        raise ValueError("n must be 1 or 2 and record must be discard or retain")
    r = 1 - 2 * p
    if n == 1 or record == "discard":
        return 2 * sqrt(1 + r * r)
    even = (1 - p) ** 2 + p * p
    return 2 * sqrt(even * even + r * r) + 2 * (1 - even)


def source(n):
    """(|0_L>|0> + |1_L>|1>)/sqrt2 with |0_L> = |+...+>, |1_L> = |-...->."""
    return (kron(*[PLUS] * n, KET[0]) + kron(*[MINUS] * n, KET[1])) / sqrt(2)


def branches(p, n):
    """Yield (flips, probability, state) for every phase-flip pattern."""
    for flips in product((0, 1), repeat=n):
        weight = p ** sum(flips) * (1 - p) ** (n - sum(flips))
        yield flips, weight, kron(*[Z if f else I2 for f in flips], I2) @ source(n)


def alice_logical(n):
    """Block operators (syndrome projectors, logical bit, logical flip).

    For n = 2 the syndrome is the sign of X1 X2. The fixed recovery applies Z1
    on the odd syndrome, so reading the recovered logical bit X1 is reading X2.
    """
    if n == 1:
        return [np.eye(2)], X, Z
    parity = kron(X, X)
    return [(np.eye(4) + parity) / 2, (np.eye(4) - parity) / 2], kron(I2, X), kron(Z, Z)


def alice_observables(p, n, record):
    """Two +-1 observables for Alice. Bob always measures X and Z."""
    projectors, bit, flip = alice_logical(n)
    if n == 1 or record == "discard":
        weights = [1 - 2 * p] * len(projectors)
    else:
        even = (1 - p) ** 2 + p * p
        weights = [(1 - 2 * p) / even, 0.0]
    first = sum(P @ (flip + w * bit) / sqrt(1 + w * w) for P, w in zip(projectors, weights))
    second = sum(P @ (flip - w * bit) / sqrt(1 + w * w) for P, w in zip(projectors, weights))
    return first, second


def enumerated(p, n, record):
    """Score from the sum over error branches, with per-syndrome bookkeeping."""
    _domain(p)
    projectors, _, _ = alice_logical(n)
    alice, bob = alice_observables(p, n, record), (X, Z)
    for observable in alice:
        if not np.allclose(observable @ observable, np.eye(2 ** n), atol=1e-12):
            raise ValueError("Alice's readout is not a two-outcome observable")
    signs = ((1, 1), (1, -1))
    score, total = 0.0, 0.0
    by_syndrome = [0.0] * len(projectors)
    for _, weight, state in branches(p, n):
        total += weight
        for s, projector in enumerate(projectors):
            by_syndrome[s] += weight * float(state @ np.kron(projector, I2) @ state)
        score += weight * sum(
            signs[x][y] * float(state @ np.kron(alice[x], bob[y]) @ state)
            for x in (0, 1) for y in (0, 1))
    return {"score": score, "probability_total": total, "syndrome_probability": by_syndrome}


def record_for(p):
    rows = {}
    for name, n, record in (("one_qubit", 1, "discard"), ("discard", 2, "discard"),
                            ("retain", 2, "retain")):
        exact, branch = closed_form(p, n, record), enumerated(p, n, record)
        if abs(exact - branch["score"]) > 1e-12 or abs(branch["probability_total"] - 1) > 1e-12:
            raise ArithmeticError(f"closed form and branch enumeration disagree: {name} p={p}")
        rows[name] = {"score": round(exact, 12), "deficit": round(TSIRELSON - exact, 12)}
    gap = TSIRELSON - closed_form(p, 2, "discard")
    rows["relative_deficit_reduction"] = (
        None if p == 0 else round(1 - (TSIRELSON - closed_form(p, 2, "retain")) / gap, 6))
    return {"p": p, **rows}


def receipt():
    return {
        "schema": "ana011.003.syndrome_record_chsh.v1",
        "authority_effect": "None",
        "evidence_kind": "floating-point replay of a written derivation; no Lean result",
        "terms": {
            "source": "encoded maximally entangled pair; two-qubit phase-flip code on Alice's side",
            "noise": "independent Z error with probability p on each of Alice's qubits; Bob noiseless",
            "score": "E00 + E01 + E10 - E11",
            "trials": "every trial is scored; none is conditioned away",
            "bob_observables": ["X", "Z"],
        },
        "reports": {
            "discard": {
                "retained": "recovered logical qubit only",
                "alice_actions": "one fixed pair of logical observables, the same in every trial",
            },
            "retain": {
                "retained": "recovered logical qubit and the sign s of X1 X2",
                "alice_actions": "a pair of logical observables chosen separately for s=+1 and s=-1",
                "choice_used": "s=+1: noise-adjusted pair; s=-1: both settings read the undamaged logical Z1 Z2",
            },
        },
        "leading_deficit_coefficient": {k: round(v, 12) for k, v in LEADING.items()},
        "limiting_relative_reduction": round(sqrt(2) - 1, 12),
        "review_checkpoint": CHECKPOINT,
        "rows": [record_for(p) for p in GRID],
        "linked_from": ["ANA-011/001 Section 5.2", "ANA-011/003 Section 6.4"],
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    text = json.dumps(receipt(), indent=2) + "\n"
    if args.write:
        RECEIPT.write_text(text, encoding="utf-8", newline="\n")
    elif args.check:
        if RECEIPT.read_text(encoding="utf-8") != text:
            print("FAIL: committed receipt differs from this replay")
            return 1
        print("PASS: receipt reproduced")
    else:
        print(text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
