"""Exact finite parts of the queue derivations. Requires SymPy."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd

if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Run without -O or PYTHONOPTIMIZE.")

from sympy import Matrix, Rational, eye, symbols


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def rational_frames():
    residues = [v for v in product(range(4), repeat=3) if any(x % 2 for x in v)]

    def sign(v):
        odd = [x for x in v if x % 2]
        if len(odd) != 2:
            return 0
        return -1 if odd[0] == odd[1] else 1

    count = 0
    for triple in combinations_with_replacement(residues, 3):
        if all(dot(u, v) % 4 == 0 for u, v in combinations(triple, 2)):
            assert sum(map(sign, triple)) == 0
            count += 1
    assert len(residues) == 56 and count == 256

    rays = [v for v in product(range(-2, 3), repeat=3)
            if gcd(*v) == 1 and next(x for x in v if x) > 0]
    pairs = [(i, j) for i, j in combinations(range(len(rays)), 2) if dot(rays[i], rays[j]) == 0]
    edges = set(pairs)
    triads = [(i, j, k) for i, j, k in combinations(range(len(rays)), 3)
              if all(edge in edges for edge in ((i, j), (j, k), (i, k)))]

    def satisfiable(include_pairs, include_triads):
        constraints = [(p, 0, 1) for p in pairs if include_pairs]
        constraints.extend((t, 1, 1) for t in triads if include_triads)

        def search(values):
            while True:
                forced = {}
                for indices, low, high in constraints:
                    unset = [i for i in indices if i not in values]
                    ones = sum(values.get(i, 0) for i in indices)
                    if ones > high or ones + len(unset) < low:
                        return False
                    if unset and (ones == high or ones + len(unset) == low):
                        value = int(ones < low)
                        for i in unset:
                            if i in forced and forced[i] != value:
                                return False
                            forced[i] = value
                if not forced:
                    break
                values.update(forced)
            if len(values) == len(rays):
                return True
            i = next(i for i in range(len(rays)) if i not in values)
            return any(search({**values, i: x}) for x in (0, 1))

        return search({})

    assert (len(rays), len(pairs), len(triads)) == (49, 138, 26)
    assert not satisfiable(True, True)
    assert satisfiable(True, False) and satisfiable(False, True)
    print("Rational frames: 256 residue triples; 49 rays, 138 pairs, 26 triads; both deletion controls pass.")


def cabello():
    # Ordered ray list in finite_quantum_mechanics.md, finite frame polytope.
    rays = [(1,1,1,1),(1,1,1,-1),(1,1,0,0),(1,1,-1,-1),(1,0,1,0),(1,0,0,1),
            (1,0,0,-1),(1,0,-1,0),(1,-1,1,1),(1,-1,0,0),(1,-1,-1,1),(1,-1,-1,-1),
            (0,1,0,1),(0,1,0,0),(0,1,-1,0),(0,0,1,0),(0,0,1,-1),(0,0,0,1)]
    bases = [b for b in combinations(range(18), 4)
             if all(dot(rays[i], rays[j]) == 0 for i, j in combinations(b, 2))]
    incidence = Matrix([[int(i in b) for i in range(18)] for b in bases])
    assert incidence.shape == (9, 18) and incidence.rank() == 9
    assert all(sum(incidence[:, i]) == 2 for i in range(18))

    # Extreme supports are isolated edges or odd cycles. Enumerate the
    # allowable doubled weights and discard even-cycle supports by rank.
    local = [w for w in product(range(3), repeat=4) if sum(w) == 2]

    def enumerate_weights(level, values):
        if level == len(bases):
            yield [values[i] for i in range(18)]
            return
        for weights in local:
            patch = dict(zip(bases[level], weights))
            if all(i not in values or values[i] == x for i, x in patch.items()):
                yield from enumerate_weights(level + 1, {**values, **patch})

    coords = list(combinations_with_replacement(range(4), 2))
    projection = Matrix([[Rational((1 if i == j else 2) * v[i] * v[j], dot(v, v))
                          for i, j in coords] for v in rays])
    rows = projection.T.rref()[1]
    inverse = projection[list(rows), :].inv()
    t = symbols("t")
    counts = Counter()
    ones = Counter()
    for values in enumerate_weights(0, {}):
        support = [i for i, v in enumerate(values) if v]
        if incidence[:, support].rank() != len(support):
            continue
        f = Matrix(values) / 2
        coeffs = inverse * f[list(rows), :]
        assert projection * coeffs == f
        h = eye(4)
        for (i, j), value in zip(coords, coeffs):
            h[i, j] = h[j, i] = value
        counts[h.charpoly(t).as_expr()] += 1
        ones[values.count(2)] += 1
    expected = {t**2*(t-Rational(3,2))*(t+Rational(1,2)): 24,
                t**2*(t**2-t-Rational(1,4)): 72,
                (t-1)**2*(t+Rational(1,2))**2: 2,
                (t**2-t/2-Rational(1,8))**2: 48}
    assert counts == {p.expand(): n for p, n in expected.items()}
    assert ones == {0: 50, 1: 36, 2: 36, 3: 24}
    print("Cabello: characteristic-polynomial multiplicities 24,72,2,48; unit-edge counts", dict(sorted(ones.items())))


if __name__ == "__main__":
    rational_frames()
    cabello()
