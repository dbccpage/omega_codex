#!/usr/bin/env python3
"""Independent exact check for VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC.

AuthorityEffect: None. Imports no repository code; integers and fractions only.

Barbour and Smolin (arXiv:hep-th/9203041, Sec. 4) take a connected graph on N points. The m-th
neighbourhood of a point i is the graph induced on the points within m steps of i, with i marked.
The relative indifference K_ij is the smallest m at which the marked neighbourhoods of i and j are
not isomorphic, and R_i = max_{j != i} K_ij. The variety is V' = sum_i 1/R_i (their eq. 5).
A graph is Leibnizian when every K_ij is finite.

This script enumerates every labelled graph on N <= 6 points and checks, for each connected one:
(1) Leibnizian iff the automorphism group is trivial;
(2) the number of unlabelled connected Leibnizian graphs is 0 for 2 <= N <= 5 and 8 for N = 6;
(3) the largest variety V' among them, as an exact fraction;
(4) for N = 6, how many unlabelled graphs take each value of V'. A Leibnizian graph has a trivial
    automorphism group, so each unlabelled graph has exactly N! labelled copies and the count per value
    is the labelled count divided by N!. Expected: V' = 4 for 1 graph, 5 for 6 graphs, 6 for 1 graph, so
    the maximum V' = 6 is attained by exactly one graph up to isomorphism. The values are asserted, not
    printed, so the printed report stays fixed.
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction


def adjacency(n: int, mask: int) -> list[set[int]]:
    adj: list[set[int]] = [set() for _ in range(n)]
    for bit, (a, b) in enumerate(itertools.combinations(range(n), 2)):
        if mask >> bit & 1:
            adj[a].add(b)
            adj[b].add(a)
    return adj


def distances(adj: list[set[int]], s: int) -> dict[int, int]:
    dist = {s: 0}
    frontier = [s]
    while frontier:
        nxt = []
        for u in frontier:
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    nxt.append(v)
        frontier = nxt
    return dist


def rooted_iso(adj: list[set[int]], vi: list[int], i: int, vj: list[int], j: int) -> bool:
    """Is the graph induced on vi, marked at i, isomorphic to the one on vj, marked at j?"""
    if len(vi) != len(vj):
        return False
    ri = [v for v in vi if v != i]
    for perm in itertools.permutations([v for v in vj if v != j]):
        f = dict(zip(ri, perm))
        f[i] = j
        if all((f[b] in adj[f[a]]) == (b in adj[a]) for a, b in itertools.combinations(vi, 2)):
            return True
    return False


def indifference(adj, dist, i: int, j: int, n: int) -> int | None:
    for m in range(n):
        vi = sorted(v for v, d in dist[i].items() if d <= m)
        vj = sorted(v for v, d in dist[j].items() if d <= m)
        if not rooted_iso(adj, vi, i, vj, j):
            return m
    return None  # isomorphic at every radius: i and j are indiscernible


def automorphism_count(adj, n: int) -> int:
    return sum(
        all((p[b] in adj[p[a]]) == (b in adj[a]) for a, b in itertools.combinations(range(n), 2))
        for p in itertools.permutations(range(n))
    )


def main() -> int:
    ok = True
    expected_unlabelled = {2: 0, 3: 0, 4: 0, 5: 0, 6: 8}
    factorial = {2: 2, 3: 6, 4: 24, 5: 120, 6: 720}
    for n in range(2, 7):
        leibnizian = 0
        best: Fraction | None = None
        per_value: dict[Fraction, int] = {}
        for mask in range(1 << (n * (n - 1) // 2)):
            adj = adjacency(n, mask)
            dist = [distances(adj, s) for s in range(n)]
            if len(dist[0]) != n:
                continue  # not connected
            ks = {(i, j): indifference(adj, dist, i, j, n) for i, j in itertools.permutations(range(n), 2)}
            is_leib = all(k is not None for k in ks.values())
            trivial_aut = automorphism_count(adj, n) == 1
            if is_leib != trivial_aut:
                print(f"N={n} mask={mask}: Leibnizian={is_leib} trivial automorphisms={trivial_aut}")
                ok = False
            if is_leib:
                leibnizian += 1
                variety = sum(Fraction(1, max(ks[(i, j)] for j in range(n) if j != i)) for i in range(n))
                best = variety if best is None or variety > best else best
                per_value[variety] = per_value.get(variety, 0) + 1
        unlabelled, rem = divmod(leibnizian, factorial[n])
        print(f"N={n}: labelled Leibnizian={leibnizian} unlabelled={unlabelled} max V'={best}")
        ok &= rem == 0 and unlabelled == expected_unlabelled[n]
        if n == 6:
            classes = {v: divmod(c, factorial[n]) for v, c in per_value.items()}
            ok &= classes == {Fraction(4): (1, 0), Fraction(5): (6, 0), Fraction(6): (1, 0)}
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
