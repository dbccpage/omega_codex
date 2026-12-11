"""Finite checks that match the cosmos compression.

AuthorityEffect: None.
The functions recompute small exact values. They do not authorize a next step.
"""

from __future__ import annotations


def toy_authorizers_fail() -> bool:
    """Both total maps from a one-point report miss one of the two packets."""
    packets = (False, True)
    report = {False: (), True: ()}
    failures = 0
    for authorize in (False, True):
        if any(authorize != bit for bit in packets):
            failures += 1
        if report[False] != report[True]:
            raise AssertionError("unit report split")
    return failures == 2


def demand_next(previous: set[str], discharged: set[str], born: set[str]) -> int:
    if not discharged <= previous:
        raise ValueError("discharged_not_subset")
    remaining = previous - discharged
    if born & remaining:
        raise ValueError("birth_meets_remaining")
    nxt = remaining | born
    count = len(previous) - len(discharged) + len(born)
    if count != len(nxt):
        raise ValueError("count_mismatch")
    return count


def class_counts() -> tuple[int, int, int, int, int]:
    """Length-1, length-2, unary external N=3, F5 edgeless fused, F5 two-edge fused."""
    return (2**1, 2**2, 3, 2, 4)


History = list[tuple[int, bool | None]]


def last_reply(history: History) -> bool | None:
    if not history:
        return None
    return history[0][1]


def source(mode: int | None, bit: bool, history: History, address: int) -> bool | None:
    del history
    if mode == address:
        return bit
    return None


def step(history: History, address: int, reply: bool | None) -> History:
    return [(address, reply), *history]


def run_inspect(mode: int | None, bit: bool, bound: int, fuel: int) -> bool | None:
    history: History = []
    while True:
        seen = last_reply(history)
        if seen is not None:
            action: tuple[str, int | None] = ("stop", False)
        elif len(history) < bound:
            action = ("ask", len(history))
        else:
            action = ("stop", True)
        if fuel == 0:
            return action[1] if action[0] == "stop" else None
        if action[0] == "stop":
            return action[1]
        address = action[1]
        assert address is not None
        reply = source(mode, bit, history, address)
        history = step(history, address, reply)
        fuel -= 1


def run_ask_next(mode: int | None, bit: bool, fuel: int) -> bool | None:
    history: History = []
    while True:
        seen = last_reply(history)
        if seen is not None:
            action: tuple[str, int | None] = ("stop", seen)
        else:
            action = ("ask", len(history))
        if fuel == 0:
            return action[1] if action[0] == "stop" else None
        if action[0] == "stop":
            return action[1]
        address = action[1]
        assert address is not None
        reply = source(mode, bit, history, address)
        history = step(history, address, reply)
        fuel -= 1


def fuel_tuple() -> tuple[bool | None, bool | None, bool | None, bool | None]:
    return (
        run_inspect(None, True, 6, 6),
        run_inspect(6, True, 6, 6),
        run_inspect(6, True, 7, 7),
        run_ask_next(6, True, 7),
    )


def audio_counts() -> tuple[int, int, int, int, int, int]:
    """Euler sums, one-edge and two-edge costs, and the N=3 pair budget."""
    euler_graph = 4 - 6
    euler_boundary = 4 - 6 + 4
    euler_filled = 4 - 6 + 4 - 1
    cost_one = 2 + 1
    cost_two = 2 + 2
    pair_budget = 3 * (3 - 1) // 2
    return (euler_graph, euler_boundary, euler_filled, cost_one, cost_two, pair_budget)


def omega_codex_numbers() -> tuple[int, int, int, int, int]:
    """Bit-clause square-sum and signed sum, the quartic pair, and rounds(2, 3)."""
    square_sum = (1 + 1) ** 2 + (1 - (-1)) ** 2
    signed = 1 + 1 + 1 - (-1)
    agree = (1 + 1) ** 2 + (1 - 1) ** 2
    quad = 3 * 3 + 4 * 4
    quart = 3**4 + 4**4
    rounds = 2 * 3 - 1
    if agree != 4:
        raise SystemExit("agree table")
    if not (0 % 4 == 4 % 4 and 0 % 3 != 4 % 3):
        raise SystemExit("descent pair")
    if 337 * (10**4) == 9608 * (5**4):
        raise SystemExit("quartic scale")
    if 337 * 4 != 1348 or 9608 != 2402 * 4:
        raise SystemExit("quartic halves")
    if 6 * 6 == 2 * 34:
        raise SystemExit("midpoint gap")
    return (square_sum, signed, quad, quart, rounds)


def sample_budget() -> bool:
    """One decreasing budget: remaining(t) = 6 - t, for three counted steps."""
    def remaining(t: int) -> int:
        return 6 - t

    k = 3
    decreases = all(remaining(t + 1) < remaining(t) for t in range(k))
    return decreases and k + remaining(k) == remaining(0)


def main() -> None:
    if not toy_authorizers_fail():
        raise SystemExit("toy authorizers")
    if demand_next({"a", "b", "c"}, {"b"}, {"d"}) != 3:
        raise SystemExit("demand count")
    if class_counts() != (2, 4, 3, 2, 4):
        raise SystemExit("class counts")
    if not (2 < 3 and 4 >= 3 and 1 < 2 and 2 < 4):
        raise SystemExit("inequalities")
    got = fuel_tuple()
    if got != (True, True, False, True):
        raise SystemExit(f"fuel tuple {got}")
    if audio_counts() != (-2, 2, 1, 3, 4, 3):
        raise SystemExit("audio counts")
    if not sample_budget():
        raise SystemExit("sample budget")
    if omega_codex_numbers() != (8, 4, 25, 337, 5):
        raise SystemExit("omega codex numbers")
    print("cosmos checks passed")


if __name__ == "__main__":
    main()
