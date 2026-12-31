"""Exact fermion-sign checks by enumeration. Standard library only.

A state is a tuple: position of each labelled particle. One move takes a particle
along an edge to an empty site. The sign of a closed history is the parity of the
permutation it applies to the labels.
"""
import itertools


def parity(perm):
    seen, sign = set(), 1
    for i in range(len(perm)):
        length = 0
        while i not in seen:
            seen.add(i)
            i, length = perm[i], length + 1
        if length and length % 2 == 0:
            sign = -sign
    return sign


def closed_signs(sites, edges, start, max_moves):
    """{number of moves: set of signs} over all closed sequential histories."""
    both = {(a, b) for a, b in edges} | {(b, a) for a, b in edges}
    frontier, found = {tuple(start)}, {}
    for moves in range(1, max_moves + 1):
        frontier = {s[:i] + (b,) + s[i + 1:] for s in frontier for i, x in enumerate(s)
                    for a, b in both if a == x and b not in s}
        signs = {parity([start.index(x) for x in s]) for s in frontier if set(s) == set(start)}
        if signs:
            found[moves] = signs
    return found


def run(edges, start, steps):
    """Labelled end positions after `steps`, or None if a step is not allowed."""
    both = {(a, b) for a, b in edges} | {(b, a) for a, b in edges}
    pos = list(start)
    for step in steps:
        sources, targets = [m[0] for m in step], [m[1] for m in step]
        if len(set(sources)) != len(sources) or len(set(targets)) != len(targets):
            return None
        if any((a, b) not in both or a not in pos or b in pos for a, b in step):
            return None
        move = dict(step)
        pos = [move.get(x, x) for x in pos]
    return pos


def check_example(ex):
    """'ok' if both histories are legal, end on the same occupations with opposite signs."""
    edges, start = [tuple(e) for e in ex["edges"]], list(ex["start"])
    a, b = run(edges, start, ex["a"]), run(edges, start, ex["b"])
    if a is None or b is None:
        return "illegal move"
    if set(a) != set(b):
        return "end occupations differ"
    if parity([a.index(x) for x in b]) != -1:
        return "same sign"
    count = lambda h: sum(len(s) for s in h)
    return "ok" if count(ex["a"]) == count(ex["b"]) else "ok, unequal move count"


if __name__ == "__main__":
    graphs = {"line3": (3, [(0, 1), (1, 2)]), "triangle": (3, [(0, 1), (1, 2), (2, 0)]),
              "square": (4, [(0, 1), (1, 2), (2, 3), (3, 0)])}
    for name, (n, edges) in graphs.items():
        found = closed_signs(n, edges, (0, 1), 8)
        print(name, "moves with both signs:", [m for m, s in found.items() if len(s) == 2],
              "signs seen:", sorted(set().union(*found.values())))
    for n_f in (2, 3, 4):
        ring = [(i, (i + 1) % 6) for i in range(6)]
        found = closed_signs(6, ring, tuple(range(n_f)), 6 * n_f)
        print("ring of 6, N =", n_f, "signs seen:", sorted(set().union(*found.values())))
