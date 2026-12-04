"""Recompute both rows of the addendum's Fourier overlap table in exact radicals."""

from itertools import combinations, product

from sympy import I, Rational, conjugate, expand, simplify, sqrt


def main():
    root = sqrt(3)
    z = (1 - root) / 2 + I * sqrt(root / 2)
    eta = (-1 + I * root) / 2
    b = (1, I * z, -z, -I, -conjugate(z), I * conjugate(z))
    assert all(simplify(v * conjugate(v)) == 1 for v in b)

    cross = [0, root / 6, 1 - root / 2, 2 * root / 3 - 1, 1 - root / 2, root / 6]
    table = []
    for m in range(3):
        row = []
        for r in range(6):
            terms = [eta ** ((m * t) % 3) * conjugate(b[t]) * b[(t - r) % 6] for t in range(6)]
            coefficient = expand(sum(terms) / 6)
            row.append(simplify(expand(coefficient * conjugate(coefficient))))
        assert row == ([1, 0, 0, 0, 0, 0] if m == 0 else cross)
        table.append(row)

    threshold = Rational(1, 6)
    bad_shifts = {r for r, overlap in enumerate(cross) if overlap <= threshold}
    assert {0, 2, 4} <= bad_shifts
    for shifts in product(range(6), repeat=3):
        assert any(
            table[j - i][(shifts[j] - shifts[i]) % 6] <= threshold
            for i, j in combinations(range(3), 2)
        )
    print("18 exact overlaps checked. All 216 selections contain a pair at or below 1/6.")


if __name__ == "__main__":
    main()
