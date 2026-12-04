"""Verify Carroll's two Fourier certificates exactly in Q(12^(1/4), i)."""

from collections import Counter
from functools import cache
from itertools import combinations, product

from sympy import I, QQ, Rational, root, sqrt


def main():
    if not __debug__:
        raise SystemExit("run with Python assertions enabled")
    field = QQ.algebraic_field(root(12, 4), I)
    u = field.from_sympy(root(12, 4))
    imag = field.from_sympy(I)
    s3 = u**2 / 2
    d = (1 - s3 + imag * u) / 2
    tau = (s3 + imag) / 2
    omega = tau**2
    b = (field.one, imag*d, -d, -imag, -field.one/d, imag/d)
    # All entries are unit phases. Dephasing gives a unique tuple per ray.
    def ray(entries):
        return tuple(x / entries[0] for x in entries)

    v = {(t, k): ray([b[(j-t) % 6] * omega**((k*j) % 6) for j in range(6)])
         for t, k in product(range(6), repeat=2)}
    g = {(s, k): ray([tau**((s*j*j + 2*k*j) % 12) for j in range(6)])
         for s, k in product((1, -1), range(6))}
    rays = set(v.values()) | set(g.values())
    assert len(rays) == 48
    fourier = [ray([omega**((j*k) % 6) for j in range(6)]) for k in range(6)]

    @cache
    def inverse(x):
        return field.one / x

    @cache
    def overlap(x, y):
        summands = [inverse(a) * b for a, b in zip(x, y)]
        return sum(summands) * sum(map(inverse, summands)) / 36

    # Inversion in the overlap formula represents conjugation only on unit phases.
    generator_conjugate = field.from_sympy(field.ext.as_expr().conjugate())
    for entry in {z for x in (*rays, *fourier) for z in x}:
        conjugate = field.zero
        for coefficient in entry.to_list():
            conjugate = conjugate * generator_conjugate + field.convert(coefficient)
        assert entry * conjugate == field.one

    threshold = field.one / 6
    assert all(overlap(x, f) == threshold for x in rays for f in fourier)
    rows = [{v[t, k] for k in range(6)} for t in range(6)]
    columns = [{v[t, k] for t in range(6)} for k in range(6)]
    signs = [{g[s, k] for k in range(6)} for s in (1, -1)]
    parities = [{g[s, k] for s in (1, -1) for k in range(p, 6, 2)} for p in (0, 1)]
    bases = rows + columns + signs + parities
    assert len(set(map(frozenset, bases))) == 16
    for basis in bases:
        assert len(basis) == 6
        assert all(overlap(x, y) == field.zero for x, y in combinations(basis, 2))
    # Grassl supplies exhaustion of the 48 eligible rays. Enumerate every
    # orthogonal six-subset among them independently of the proposed 16 bases.
    points = list(dict.fromkeys([*v.values(), *g.values()]))
    adjacency = [0]*len(points)
    for (i, x), (j, y) in combinations(enumerate(points), 2):
        if overlap(x, y) == field.zero:
            adjacency[i] |= 1 << j
            adjacency[j] |= 1 << i

    def orthogonal_sixes(pool, chosen=()):
        need = 6 - len(chosen)
        if not need:
            yield frozenset(points[i] for i in chosen)
            return
        while pool.bit_count() >= need:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length() - 1
            yield from orthogonal_sixes(pool & adjacency[i], chosen+(i,))

    assert set(orthogonal_sixes((1 << 48)-1)) == set(map(frozenset, bases))
    W = {g[1, 0], g[-1, 1]} | {v[t, (t+1) % 6] for t in range(6)}
    assert len(W) == 8 and all(len(W & basis) == 1 for basis in bases)
    assert len(set.union(*rows, *signs)) == 8 * 6

    values = [0, Rational(1, 3), sqrt(3)/6, (2-sqrt(3))/6,
              (2-sqrt(3))/2, (7-4*sqrt(3))/3]
    expected = Counter(dict(zip(map(field.convert, values), (2, 1, 10, 6, 6, 3))))
    assert Counter(overlap(x, y) for x, y in combinations(W, 2)) == expected
    gap = min(abs(value - Rational(1, 6)) for value in values)
    assert gap == (3*sqrt(3) - 5) / 6 and Rational(4, 128) < gap

    cap = (2-s3)/2
    for labels in product(range(6), repeat=3):
        chosen = [v[t, k] for t, k in zip((0, 2, 4), labels)]
        pair_values = [overlap(x, y) for x, y in combinations(chosen, 2)]
        same_parity = [(a, b) for a, b in combinations(range(3), 2) if labels[a] % 2 == labels[b] % 2]
        assert same_parity
        assert all(overlap(chosen[a], chosen[b]) in (field.zero, cap) for a, b in same_parity)
        if labels == (0, 2, 4):
            assert all(value == cap for value in pair_values)
    print("48 rays, 16 bases, 8 disjoint bases, 28 witness overlaps, 216 parity selections verified.")


if __name__ == "__main__":
    main()
