"""Compressed cosmos. Standard library only.

AuthorityEffect: None. The derivation DAG is untouched.
`primary` returns the values carried forward from `experiments/grok_cosmos`
plus the G39 record split. Thrown-out readings are computed failures.
`S(n)` and `MSS-N` are not defined in this module.
"""

import math


def covering(n, cell_width, eps, length):
    hypotheses = (
        0 <= n
        and cell_width <= 2 * eps
        and length <= n * cell_width
    )
    conclusion = length <= n * (2 * eps)
    return (not hypotheses) or conclusion


def refused_ceiling(n, c0, c1, eps):
    """Thrown-out reading: whether n <= 2 + ceil((c1 - c0) / eps)."""
    cap = 2 + math.ceil((c1 - c0) / eps)
    return n <= cap


def left_compare(x, _y):
    return x


def ineq_compare(x, y):
    return x != y


def counts_as_zero(result):
    return result is False


def left_counts_false_against_true_as_zero():
    return counts_as_zero(left_compare(False, True))


def ineq_counts_false_against_true_as_zero():
    return counts_as_zero(ineq_compare(False, True))


def sheets_agree():
    return (
        left_counts_false_against_true_as_zero()
        == ineq_counts_false_against_true_as_zero()
    )


def chsh(a, b, c, d):
    return a + b + c - d


def g22_sides():
    left = 14 * 14
    right = 8 * (5 * 5)
    return (left, right, left < right)


def g23_sides():
    return (14, 2 * 5)


def same_comparison():
    return g22_sides()[:2] == g23_sides()


def g39_prose_record():
    """Five integers in `G39/prose.md` table: item cost, glyph tally,
    carrier cardinality, demand, homological degree.
    """
    return (2, 4, 6, 1, 0)


def g39_code_record():
    """Five integers stored by `G39/Witness.lean` and `G39/example.py`."""
    return (2, 3, 4, 5, 6)


def g39_records_agree():
    return g39_prose_record() == g39_code_record()


def primary() -> dict:
    left, right, holds = g22_sides()
    return {
        "g14_example": covering(4, 3, 2, 12),
        "refused_ceiling_n100": refused_ceiling(100, 0, 1, 1),
        "g06_left_false_true_is_zero": left_counts_false_against_true_as_zero(),
        "g06_ineq_false_true_is_zero": ineq_counts_false_against_true_as_zero(),
        "g06_sheets_agree": sheets_agree(),
        "g03_false_ne_true": False != True,
        "g21_chsh": chsh(1, 1, 1, -1),
        "g22_left": left,
        "g22_right": right,
        "g22_holds": holds,
        "g23_same_as_g22": same_comparison(),
        "g39_records_agree": g39_records_agree(),
    }


if __name__ == "__main__":
    result = primary()
    order = (
        "g14_example",
        "refused_ceiling_n100",
        "g06_left_false_true_is_zero",
        "g06_ineq_false_true_is_zero",
        "g06_sheets_agree",
        "g03_false_ne_true",
        "g21_chsh",
        "g22_left",
        "g22_right",
        "g22_holds",
        "g23_same_as_g22",
        "g39_records_agree",
    )
    print({key: result[key] for key in order})
