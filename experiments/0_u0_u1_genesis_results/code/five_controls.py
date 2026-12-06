"""Exact arithmetic for the five genesis controls.

The functions below are the shipped checks. They use rational arithmetic.
They do not evaluate the zeta function.
"""

from __future__ import annotations

from fractions import Fraction


def mirror_poly(s: Fraction) -> Fraction:
    return (4 * s - 1) * (4 * s - 3)


def shift_poly(s: Fraction) -> Fraction:
    return s * (s - 4)


def pair_mean(points: tuple[Fraction, Fraction]) -> Fraction:
    return (points[0] + points[1]) / 2


def squared_displacements(
    points: tuple[Fraction, Fraction], center: Fraction
) -> tuple[Fraction, Fraction, Fraction]:
    left = (points[0] - center) ** 2
    right = (points[1] - center) ** 2
    return left, right, left + right


def additive_writings() -> tuple[tuple[int, ...], tuple[int, ...], int, int]:
    first = (2, 2, 2)
    second = (3, 3)
    return first, second, sum(first), sum(second)


def monoid_members(limit: int) -> set[int]:
    found: set[int] = set()
    for x in range(limit + 1):
        for y in range(limit + 1):
            value = 2 * x + 3 * y
            if value <= limit:
                found.add(value)
    return found


def nontrivial_splits(n: int, members: set[int]) -> list[tuple[int, int]]:
    return [(a, n - a) for a in range(1, n) if a in members and (n - a) in members]


def obstructs(report: tuple[int, int], need: tuple[int, int]) -> bool:
    return report[0] == report[1] and need[0] != need[1]


def evaluate() -> dict[str, object]:
    quarter = Fraction(1, 4)
    half = Fraction(1, 2)
    three = Fraction(3, 4)
    pair = (quarter, three)
    center = half
    left, right, total = squared_displacements(pair, half)
    writing_a, writing_b, sum_a, sum_b = additive_writings()
    members = monoid_members(6)
    splits_two = nontrivial_splits(2, members)
    splits_three = nontrivial_splits(3, members)
    splits_six = nontrivial_splits(6, members)
    probe = Fraction(5, 1)
    report = (0, 0)
    need_differ = (0, 1)
    need_agree = (0, 0)
    return {
        "F_quarter": mirror_poly(quarter),
        "F_three_quarters": mirror_poly(three),
        "F_half": mirror_poly(half),
        "F_probe": mirror_poly(probe),
        "F_probe_reflected": mirror_poly(1 - probe),
        "G_zero": shift_poly(Fraction(0, 1)),
        "G_four": shift_poly(Fraction(4, 1)),
        "G_two": shift_poly(Fraction(2, 1)),
        "G_half": shift_poly(half),
        "G_probe": shift_poly(probe),
        "G_probe_reflected": shift_poly(4 - probe),
        "center": center,
        "pair_mean": pair_mean(pair),
        "disp_left": left,
        "disp_right": right,
        "disp_total": total,
        "writing_a": writing_a,
        "writing_b": writing_b,
        "sum_a": sum_a,
        "sum_b": sum_b,
        "splits_two": splits_two,
        "splits_three": splits_three,
        "splits_six": splits_six,
        "share_sum": Fraction(3, 1) + Fraction(1, 1),
        "equal_share": Fraction(4, 1) / 2,
        "head_share": Fraction(3, 1),
        "excess_sum": Fraction(5, 1) + Fraction(1, 1),
        "budget": Fraction(4, 1),
        "report": report,
        "need_differ": need_differ,
        "need_agree": need_agree,
        "obstructs_differ": obstructs(report, need_differ),
        "obstructs_agree": obstructs(report, need_agree),
        "named_root_count": 240,
        "named_shift": 3,
    }


def main() -> None:
    values = evaluate()
    for key in (
        "F_quarter",
        "F_three_quarters",
        "F_half",
        "F_probe",
        "F_probe_reflected",
        "G_zero",
        "G_four",
        "G_two",
        "G_half",
        "G_probe",
        "G_probe_reflected",
        "pair_mean",
        "disp_left",
        "disp_right",
        "disp_total",
        "writing_a",
        "writing_b",
        "sum_a",
        "sum_b",
        "splits_two",
        "splits_three",
        "splits_six",
        "share_sum",
        "equal_share",
        "head_share",
        "excess_sum",
        "budget",
        "obstructs_differ",
        "obstructs_agree",
        "named_root_count",
        "named_shift",
    ):
        print(f"{key}={values[key]}")


if __name__ == "__main__":
    main()
