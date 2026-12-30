"""Two boundaries of a reduced description, on the carriers of this note.

1. An inverse on the attained reports need not extend to an allowed decoder.
2. A one-step kernel depends on a preparation of the upper states, and having
   one does not make the reported process Markov.

The transformations are T_1, T_2 and T_3 of section 4. Weights are Fractions.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from fractions import Fraction
from itertools import product

State = tuple[int, int]
CARRIER: tuple[State, ...] = tuple(product((0, 1), repeat=2))


def hidden_toggle(s: State) -> State:
    return (s[0], 1 - s[1])


def hidden_leak(s: State) -> State:
    return (s[0] ^ s[1], s[1])


def visible_toggle(s: State) -> State:
    return (1 - s[0], s[1])


# --- 1. Decoders ------------------------------------------------------------

CODES = (0, 1, 2)
ADJACENT = frozenset({(0, 1), (1, 0), (1, 2), (2, 1)})
ENCODE = {"left": 0, "right": 2}


def respects_adjacency(decoder: Mapping[int, str]) -> bool:
    """Allowed maps send adjacent codes to equal states; the two states are not adjacent."""
    return all(decoder[a] == decoder[b] for a, b in ADJACENT if a in decoder and b in decoder)


def inverse_on_attained() -> dict[int, str]:
    return {code: state for state, code in ENCODE.items()}


def allowed_total_decoders(allowed: Callable[[Mapping[int, str]], bool]) -> list[dict[int, str]]:
    """Total maps on every code that invert the encoding and are allowed."""
    found = []
    for values in product(ENCODE, repeat=len(CODES)):
        decoder = dict(zip(CODES, values))
        if all(decoder[code] == state for state, code in ENCODE.items()) and allowed(decoder):
            found.append(decoder)
    return found


# --- 2. Kernels and Markov closure -------------------------------------------

def preparation(hidden_one: Fraction, reported_one: Fraction = Fraction(1, 2)) -> dict[State, Fraction]:
    """Independent reported and hidden bits with the given weights on 1."""
    h, r = Fraction(hidden_one), Fraction(reported_one)
    if not (0 <= h <= 1 and 0 < r < 1):
        raise ValueError("weights must be probabilities and both reports must occur")
    return {(a, b): (r if a else 1 - r) * (h if b else 1 - h) for a, b in CARRIER}


def report_paths(step: Callable[[State], State], weights: Mapping[State, Fraction], steps: int) -> dict[tuple[int, ...], Fraction]:
    """Law of the reports at times 0..steps."""
    law: dict[tuple[int, ...], Fraction] = {}
    for state, weight in weights.items():
        path, current = [state[0]], state
        for _ in range(steps):
            current = step(current)
            path.append(current[0])
        law[tuple(path)] = law.get(tuple(path), Fraction(0)) + weight
    return {k: v for k, v in law.items() if v}


def kernel(paths: Mapping[tuple[int, ...], Fraction], time: int) -> dict[tuple[int, int], Fraction]:
    """Conditional law of the report at time+1 given the report at time."""
    mass, joint = {}, {}
    for path, weight in paths.items():
        mass[path[time]] = mass.get(path[time], Fraction(0)) + weight
        key = (path[time], path[time + 1])
        joint[key] = joint.get(key, Fraction(0)) + weight
    return {(x, y): joint.get((x, y), Fraction(0)) / mass[x] for x in mass for y in (0, 1)}


def compose(first: Mapping[tuple[int, int], Fraction], second: Mapping[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
    return {(x, z): sum((first[x, y] * second[y, z] for y in (0, 1)), Fraction(0)) for x in (0, 1) for z in (0, 1)}


def two_step(paths: Mapping[tuple[int, ...], Fraction]) -> dict[tuple[int, int], Fraction]:
    """Conditional law of the last report given the first, middle summed out."""
    ends: dict[tuple[int, ...], Fraction] = {}
    for p, w in paths.items():
        ends[p[0], p[2]] = ends.get((p[0], p[2]), Fraction(0)) + w
    return kernel(ends, 0)


def is_markov(paths: Mapping[tuple[int, ...], Fraction]) -> bool:
    """Given the middle report, do the first and last reports become independent?"""
    def weight(select: Callable[[tuple[int, ...]], bool]) -> Fraction:
        return sum((w for p, w in paths.items() if select(p)), Fraction(0))
    return all(
        weight(lambda p: p == (x, y, z)) * weight(lambda p: p[1] == y)
        == weight(lambda p: p[:2] == (x, y)) * weight(lambda p: p[1:] == (y, z))
        for x, y, z in product((0, 1), repeat=3))
