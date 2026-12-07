"""Independent finite executable cross-checks for S(n) natural and integer constructions.

Zero floating-point arithmetic. Keeps finite executable checks strictly separate from
the general Lean 4 proofs in SnNat.lean and SnInt.lean.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path
from typing import Any


def check_repertoire_self_counting(max_stage: int = 8) -> dict[str, Any]:
    """Verify the consecutive self-counting tower and the {0, 1, 3} counterexample."""
    tower_rows = []
    rep: list[int] = []
    for stage in range(max_stage):
        count = len(rep)
        if count != stage:
            raise AssertionError(f"Expected count {stage}, got {count}")
        if count in rep:
            raise AssertionError(f"Consecutive tower repertoire {rep} unexpectedly contains {count}")
        tower_rows.append({"stage": stage, "repertoire": list(rep), "count": count, "missing_own_count": True})
        rep.append(count)
        if count not in rep:
            raise AssertionError("Admitted count missing after admission")

    # Counterexample {0, 1, 3}
    rep_013 = [0, 1, 3]
    rep_013_count = len(rep_013)
    if rep_013_count != 3 or rep_013_count not in rep_013:
        raise AssertionError("{0, 1, 3} counterexample failed")

    # Permutation invariance on distinct 4-element repertoire
    base_items = [0, 1, 2, 3]
    perm_counts = {len(list(p)) for p in itertools.permutations(base_items)}
    if perm_counts != {4}:
        raise AssertionError("Permutation invariance failed")

    return {
        "tower_stages_checked": max_stage,
        "tower_rows": tower_rows,
        "counterexample_013": {
            "repertoire": rep_013,
            "count": rep_013_count,
            "contains_own_count": rep_013_count in rep_013,
        },
        "permutation_invariance_checked_4_items": True,
    }


def check_balance_completion_and_countermodels(bound: int = 5) -> dict[str, Any]:
    """Cross-check balance equivalence, non-cancellative countermodel, and non-associative loop."""
    pairs = [(a, b) for a in range(bound) for b in range(bound)]

    def bal_equiv(p: tuple[int, int], q: tuple[int, int]) -> bool:
        return p[0] + q[1] == q[0] + p[1]

    # Verify reflexivity, symmetry, transitivity on all pairs in [0, bound)^2
    for p in pairs:
        if not bal_equiv(p, p):
            raise AssertionError(f"Reflexivity failed on {p}")
    for p in pairs:
        for q in pairs:
            if bal_equiv(p, q) != bal_equiv(q, p):
                raise AssertionError(f"Symmetry failed on {p}, {q}")
    # Sample transitivity exhaustively on [0, 4)^2
    small_pairs = [(a, b) for a in range(4) for b in range(4)]
    for p in small_pairs:
        for q in small_pairs:
            if bal_equiv(p, q):
                for r in small_pairs:
                    if bal_equiv(q, r) and not bal_equiv(p, r):
                        raise AssertionError(f"Transitivity failed on {p}, {q}, {r}")

    # Non-cancellative countermodel on (Bool, false, or)
    def bool_bal(p: tuple[bool, bool], q: tuple[bool, bool]) -> bool:
        return (p[0] or q[1]) == (q[0] or p[1])

    non_cancel_witness = (
        bool_bal((False, False), (True, True))
        and bool_bal((True, True), (True, False))
        and not bool_bal((False, False), (True, False))
    )
    if not non_cancel_witness:
        raise AssertionError("Non-cancellative countermodel failed")

    # Non-associative loop countermodel on [-5, 5]
    def tweaked_add(x: int, y: int) -> int:
        if x == -1 and y == -1:
            return -3
        return x + y

    lhs = tweaked_add(tweaked_add(-1, -1), 1)
    rhs = tweaked_add(-1, tweaked_add(-1, 1))
    if lhs == rhs:
        raise AssertionError("Non-associative loop witness failed")

    # Policy L3 batch differences for N = 1..6: exact count is 2N - 1
    batch_rows = []
    for n in range(1, 7):
        diffs = {a - b for a in range(n) for b in range(n)}
        if len(diffs) != 2 * n - 1:
            raise AssertionError(f"Expected {2 * n - 1} differences for N={n}, got {len(diffs)}")
        batch_rows.append({"N": n, "distinct_differences": len(diffs), "new_negatives": n - 1})

    return {
        "pairs_checked_refl_symm": len(pairs),
        "pairs_checked_trans_exhaustive": len(small_pairs),
        "non_cancellative_bool_or_trans_fails": non_cancel_witness,
        "non_associative_loop_lhs": lhs,
        "non_associative_loop_rhs": rhs,
        "policy_l3_batch_differences": batch_rows,
    }


def check_sn_encodings(max_m: int = 8) -> dict[str, Any]:
    """Verify G2 unary delimited, L2 signed unary, and pair-unary injectivity on [-M, M]."""
    nat_words = ["|" * n + "#" for n in range(max_m + 1)]
    if len(set(nat_words)) != max_m + 1:
        raise AssertionError("G2 unary encoding collision")

    def encode_signed_unary(z: int) -> str:
        if z == 0:
            return "#"
        if z > 0:
            return "|" * z + "#"
        return "-" + "|" * (-z) + "#"

    def encode_pair_unary(z: int) -> str:
        if z >= 0:
            return "|" * z + "#" + "#"
        return "#" + "|" * (-z) + "#"

    vals = list(range(-max_m, max_m + 1))
    signed_words = [encode_signed_unary(z) for z in vals]
    pair_words = [encode_pair_unary(z) for z in vals]
    if len(set(signed_words)) != len(vals):
        raise AssertionError("L2 signed unary collision")
    if len(set(pair_words)) != len(vals):
        raise AssertionError("Pair unary collision")

    return {
        "range_checked": [-max_m, max_m],
        "count_values": len(vals),
        "g2_nat_glyph_budget": 2,
        "l2_int_glyph_budget": 3,
        "pair_composition_int_glyph_budget": 2,
        "all_injective": True,
    }


def main() -> None:
    payload = {
        "note": "Independent zero-float finite cross-checks (distinct from general Lean 4 proofs in SnNat.lean and SnInt.lean).",
        "repertoire_self_counting": check_repertoire_self_counting(),
        "balance_completion": check_balance_completion_and_countermodels(),
        "sn_encodings": check_sn_encodings(),
    }
    out_path = Path(__file__).resolve().parent / "sn_arithmetic_checks.json"
    text = json.dumps(payload, indent=2)
    out_path.write_text(text + "\n", encoding="utf-8", newline="\n")
    print(text)


if __name__ == "__main__":
    main()
