"""Exact controls used in Swarm §§3, 4 and 7. Uses only the standard library."""

from itertools import combinations, product
import json


BITS = (0, 1)
TRIPLES = tuple(product(BITS, repeat=3))
EQUALITY = {(0, 0), (1, 1)}
INEQUALITY = {(0, 1), (1, 0)}


def first_collision(cases, report, readout):
    """Return concrete cases and differing readouts, or None on this table."""
    for left, right in combinations(cases, 2):
        if report(left) == report(right) and readout(left) != readout(right):
            return {
                "left": left,
                "right": right,
                "report": report(left),
                "readouts": [readout(left), readout(right)],
            }
    return None


def triangle_join(ac_rows):
    return [
        (a, b, c)
        for a, b, c in TRIPLES
        if (a, b) in EQUALITY and (b, c) in EQUALITY and (a, c) in ac_rows
    ]


def run_card(program, target):
    """Return the new card and the charge in abstract instructions."""
    if set(program + target) - {"T", "D"}:
        raise ValueError("Cards consist of T and D instructions")
    for cost, command in enumerate(program, start=1):
        if command == "D":
            return target.replace("T", "", 1), cost
    return target, len(program)


def require(condition, label):
    if not condition:
        raise RuntimeError(f"Control failed: {label}")


def run():
    # The two residual vectors have equal scalar reports.
    residuals = ((0, 0), (1, -1))
    consistent = lambda residual: residual == (0, 0)
    collision = first_collision(residuals, sum, consistent)
    require(collision is not None, "scalar report must erase a distinction")
    require(
        first_collision(residuals, tuple, consistent) is None,
        "vector report must retain the distinction in this comparison",
    )

    require(
        all(sum(residual) == 0 for residual in residuals if consistent(residual)),
        "vector-zero implies sum-zero on the fixture",
    )
    reverse_case = (1, -1)
    reverse_sum_zero = sum(reverse_case) == 0
    reverse_vector_zero = consistent(reverse_case)
    require(
        reverse_sum_zero and not reverse_vector_zero,
        "sum-zero receipt cannot establish vector-zero on the counterexample",
    )

    for rows in (EQUALITY, INEQUALITY):
        for coordinate in (0, 1):
            require({r[coordinate] for r in rows} == set(BITS), "overlap coverage")
    negative = triangle_join(INEQUALITY)
    positive = triangle_join(EQUALITY)
    require(negative == [], "inconsistent triangle must have no global section")
    require(positive == [(0, 0, 0), (1, 1, 1)], "consistent triangle has exactly two sections")

    chain = ["TTD"]
    for _ in range(3):
        successor, _ = run_card(chain[-1], chain[-1])
        chain.append(successor)
    require(chain == ["TTD", "TD", "D", "D"], "recursive update reaches a fixed point")
    targets = [
        "".join(card)
        for length in range(6)
        for card in product(("T", "D"), repeat=length)
    ]
    for card in targets:
        outcomes = [run_card(program, card) for program in chain]
        require([cost for _, cost in outcomes] == [3, 2, 1, 1], "instruction charge")
        readout, _ = run_card("D", card)
        require(all(outcome == readout for outcome, _ in outcomes), "preserved readout")

    return {
        "authority_effect": "None",
        "report_collision": collision,
        "transfer_direction": {
            "vector_zero_to_sum_zero_rows": len(residuals),
            "reverse_counterexample": {
                "residual": reverse_case,
                "sum_zero": reverse_sum_zero,
                "vector_zero": reverse_vector_zero,
            },
        },
        "triangle": {
            "assignments_per_control": len(TRIPLES),
            "negative": negative,
            "positive": positive,
        },
        "recursive_update": {
            "chain": chain,
            "abstract_costs": [3, 2, 1, 1],
            "target_cards_through_length_five": len(targets),
        },
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
