"""Tied multipliers on a square, compared with declared restriction maps.

Exact replay of the square in Benander, "Local Interference Tables That Do Not
Glue" (December 2026 draft), Theorem 8 and Example 10. Two sources v1, v2 each
carry the list (1, i). Each sends one edge to w1 and one to w2:

    at w1:  (1, i) from v1  and  e^(2 pi i alpha) (1, i) from v2
    at w2:  (1, i) from v1  and  e^(2 pi i beta)  (1, i) from v2

A realization picks a phase at every vertex and one multiplier per edge so that
each edge's sublist is its multiplier times the source list. Edges in one tie
class share a multiplier. Phases are Fractions of a full turn, so every check is
integer or rational arithmetic.

The comparison at the end feeds the same edge data to the restriction-map code
of this package. It does not propose a common theorem.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from itertools import product

from covering_edge_poset import FinitePoset
from exactsym import Matrix
from restriction_system import RestrictionMap, RestrictionSystem, build_path_a_completion

EDGES: tuple[tuple[str, str], ...] = (("v1", "w1"), ("v2", "w1"), ("v1", "w2"), ("v2", "w2"))
# The generator of the cycle lattice: v1 -> w1 <- v2 -> w2 <- v1.
CYCLE: tuple[int, ...] = (1, -1, -1, 1)
INDEPENDENT: tuple[tuple[int, ...], ...] = ((0,), (1,), (2,), (3,))
TIED_INTO_TARGETS: tuple[tuple[int, ...], ...] = ((0, 1), (2, 3))

Gaussian = tuple[int, int]
SOURCE: tuple[Gaussian, Gaussian] = ((1, 0), (0, 1))


def edge_phases(alpha: Fraction, beta: Fraction) -> tuple[Fraction, ...]:
    """Phase of each edge's sublist relative to its source list, in turns."""
    return (Fraction(0), Fraction(alpha), Fraction(0), Fraction(beta))


def multiply(a: Gaussian, b: Gaussian) -> Gaussian:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def quarter_turns(phase: Fraction) -> Gaussian:
    """The unit Gaussian integer for a multiple of a quarter turn."""
    steps = Fraction(phase) * 4
    if steps.denominator != 1:
        raise ValueError("explicit lists are written only for quarter turns")
    return ((1, 0), (0, 1), (-1, 0), (0, -1))[int(steps) % 4]


def target_list(first: Fraction, second: Fraction) -> tuple[Gaussian, ...]:
    """The four route values at a target, v1's routes first."""
    return tuple(multiply(quarter_turns(p), z) for p in (first, second) for z in SOURCE)


def interference_table(values: Sequence[Gaussian]) -> dict[tuple[int, ...], int]:
    """Weights of every single route and every pair of routes."""
    def weight(z: Gaussian) -> int:
        return z[0] ** 2 + z[1] ** 2
    table = {(j,): weight(z) for j, z in enumerate(values)}
    for j in range(len(values)):
        for k in range(j + 1, len(values)):
            table[(j, k)] = weight((values[j][0] + values[k][0], values[j][1] + values[k][1]))
    return table


def edge_parity(sublist: Sequence[Gaussian]) -> str:
    """'same' if proportional to (1, i), 'conjugate' if to (1, -i), else 'neither'."""
    (a, b), parity = sublist, "neither"
    if multiply(a, SOURCE[1]) == multiply(b, SOURCE[0]):
        parity = "same"
    elif multiply(a, (0, -1)) == b:
        parity = "conjugate"
    return parity


def local_checks_pass(alpha: Fraction, beta: Fraction) -> bool:
    """Every edge is proportional to its source and no edge forces a conjugation."""
    lists = [target_list(Fraction(0), p) for p in (alpha, beta)]
    parities = [edge_parity(values[k:k + 2]) for values in lists for k in (0, 2)]
    return parities == ["same"] * 4


def cycle_condition(phases: Sequence[Fraction], ties: Sequence[Sequence[int]]) -> tuple[bool, bool]:
    """(does the cycle constrain anything, is a realization possible).

    An integer multiple of the cycle constrains the data only if its entries sum
    to zero on every tie class. The generator does so, or no nonzero multiple does.
    """
    if sorted(e for block in ties for e in block) != list(range(len(EDGES))):
        raise ValueError("ties must partition the edges")
    constrains = all(sum(CYCLE[e] for e in block) == 0 for block in ties)
    turns = sum((c * p for c, p in zip(CYCLE, phases)), Fraction(0))
    return constrains, not constrains or turns.denominator == 1


def search(phases: Sequence[Fraction], ties: Sequence[Sequence[int]], grid: int) -> dict | None:
    """Independent search over vertex phases on a grid; v1 is fixed to zero."""
    if any((p * grid).denominator != 1 for p in phases):
        raise ValueError("the grid must contain the declared phases")
    points = [Fraction(k, grid) for k in range(grid)]
    for v2, w1, w2 in product(points, repeat=3):
        vertex = {"v1": Fraction(0), "v2": v2, "w1": w1, "w2": w2}
        edge = [(vertex[w] + p - vertex[v]) % 1 for (v, w), p in zip(EDGES, phases)]
        if all(len({edge[e] for e in block}) == 1 for block in ties):
            return {"vertex": vertex, "multiplier": edge}
    return None


def declared_restrictions(phases: Sequence[Fraction]) -> RestrictionSystem:
    """The same edge data read as declared rank-one maps F(v) -> F(w).

    Available when every phase is a half turn, so each map is +1 or -1.
    """
    signs = []
    for p in phases:
        value = quarter_turns(p)
        if value[1] != 0:
            raise ValueError("real restriction maps need half-turn phases")
        signs.append(value[0])
    poset = FinitePoset(("v1", "v2", "w1", "w2"), [(w, v) for v, w in EDGES])
    maps = [RestrictionMap(source=v, target=w, matrix=Matrix([[s]])) for (v, w), s in zip(EDGES, signs)]
    return build_path_a_completion(poset, {n: 1 for n in poset.elements}, maps)


def longest_chain(system: RestrictionSystem) -> int:
    """Nodes in the longest saturated chain; composition is tested only from three."""
    return max(len(chain) for pair in system.poset.comparable_pairs()
               for chain in system.poset.saturated_chains(pair.lower, pair.upper))
