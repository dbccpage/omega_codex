"""Finite review witnesses for Omega Codex #526. Run with Python 3.10 or later."""
from itertools import combinations, product


# Row order and port order of ag23TenPatch in LocalReplacementObstructions.lean.
PATCH = [(3, 4, 5), (6, 7, 8), (1, 4, 7), (2, 5, 8), (0, 4, 8),
         (1, 5, 6), (2, 3, 7), (0, 5, 7), (1, 3, 8), (2, 4, 6)]
BITS = (0, 1)
CHAIN_ORDER = (0, 4, 2, 5, 3, 6, 7, 8, 1)


def bit(state, port):
    return (state >> port) & 1


def defect(state, rows):
    return sum(bit(state, a) == bit(state, b) == bit(state, c) for a, b, c in rows)


def check_ternary():
    solutions = [state for state in range(512) if defect(state, PATCH) == 0]
    assert solutions == [79, 432]
    # Each selected port agrees with the boundary bit or its complement.
    same = (1, 2, 3, 6)
    opposite = (4, 5, 7, 8)
    base = [tuple(v + 9 * i for v in row) for i in range(3) for row in PATCH]
    representatives = [(0, a, b) for a, b in product(BITS, repeat=2)]

    for forbidden_mask in range(16):
        rows = base.copy()
        allowed = set(product(BITS, repeat=3))
        for i, representative in enumerate(representatives):
            if bit(forbidden_mask, i):
                # One fresh port per block per forbidden antipodal pair.
                rows.append(tuple(9 * j + (opposite if sign else same)[i]
                                  for j, sign in enumerate(representative)))
                allowed.remove(representative)
                allowed.remove(tuple(1 - sign for sign in representative))
        assert all(len(set(row)) == 3 for row in rows)
        assert all(len(set(left) & set(right)) <= 1 for left, right in combinations(rows, 2))

        # The three blocks have disjoint vertices and exactly two solutions each.
        # The Cartesian product therefore covers all survivors before the extra rows.
        counts = {}
        for x, y, z in product(solutions, repeat=3):
            state = x | (y << 9) | (z << 18)
            if defect(state, rows) == 0:
                boundary = tuple(bit(state, j) for j in (0, 9, 18))
                counts[boundary] = counts.get(boundary, 0) + 1
        assert counts == {boundary: 1 for boundary in allowed}
    print("All 16 ternary relations pass strict linearity and exact multiplicity one.")


def check_chain(copies):
    blocks = [list(range(9))]
    for i in range(1, copies):
        blocks.append([blocks[-1][1], *range(8 * i + 1, 8 * i + 9)])
    rows = [tuple(block[v] for v in row) for block in blocks for row in PATCH]
    start = 0
    for block in blocks:
        for j, vertex in enumerate(block):
            start |= bit(79, j) << vertex
    steps = [blocks[0][0]] + [block[j] for block in blocks for j in CHAIN_ORDER[1:]]
    state = start
    peak = defect(state, rows)
    for vertex in steps:
        state ^= 1 << vertex
        peak = max(peak, defect(state, rows))
    assert state ^ start == (1 << (8 * copies + 1)) - 1
    assert defect(state, rows) == 0 and peak == 2
    print(f"Chain of {copies} patches and {8 * copies + 1} ports has a route with peak {peak}.")


if __name__ == "__main__":
    check_ternary()
    for copies in (1, 2, 3, 10, 25):
        check_chain(copies)
    minimum = min(defect(s, PATCH) + defect(s ^ 1, PATCH) for s in range(512))
    assert minimum == 2
    print("Minimum sum of defects across a single hub flip on one patch is 2.")
