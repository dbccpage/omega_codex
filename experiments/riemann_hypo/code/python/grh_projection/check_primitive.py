"""Replay finite rational falsifiers. This does not verify the arithmetic GRH bridge."""
from fractions import Fraction as Q


def rejected_nemotron_lemma():
    main, remainder, upper, lower = Q(0), Q(1), Q(-2), Q(0)
    assert upper <= main - remainder
    assert main <= lower
    assert upper <= lower
    assert remainder > 0


def primitive_cycles():
    counts = {8: {}, 16: {}}
    for alphabet, table in counts.items():
        for degree in range(1, 14):
            numerator = alphabet**degree - sum(
                d * count for d, count in table.items() if degree % d == 0
            )
            assert numerator % degree == 0
            table[degree] = numerator // degree
    for degree in range(1, 14):
        assert counts[16][degree] >= counts[8][degree]
        size = 16**degree
        weighted_sum = sum(
            (16**j - 8**j) * (Q(1, 16**j) - Q(1, size))
            for j in range(1, degree + 1)
        )
        formula = Q(degree) - Q(31, 15) + Q(15, 7 * 2**degree) - Q(8, 105 * size)
        assert weighted_sum == formula
    assert (Q(1) - Q(8, 2)) / (Q(1) - Q(16, 2)) == Q(3, 7)


def recovery_and_coverage():
    epsilon = Q(1, 32)
    def lift(a, b):
        return a + b, epsilon * b
    def recover(x, y):
        return x - y / epsilon, y / epsilon
    def dot(v, w):
        return sum(a * b for a, b in zip(v, w))
    v, w = lift(1, 0), lift(0, 1)
    assert (recover(*v), recover(*w)) == ((1, 0), (0, 1))
    assert dot(v, v) * dot(w, w) - dot(v, w)**2 == epsilon**2
    assert max(z[1]**2 / dot(z, z) for z in (v, w)) == Q(1, 1025) < Q(1, 4)


def sharp_covolume_comparison():
    for dimension in range(1, 8):
        for rank in range(dimension + 1):
            multiplicity = Q(3)
            a, b, index, extra, negative_bound = map(Q, (1, 2, 3, 4, 5))
            conclusion = a + b + Q(dimension - rank, dimension) * negative_bound
            conclusion += (index + extra) / dimension
            height = conclusion - b - negative_bound
            remainder = conclusion / multiplicity
            witness = dimension * (height - a) - index
            h = height - multiplicity * remainder + b
            assert h == -negative_bound
            assert witness == rank * h + extra


def normalization():
    for k in range(1, 10):
        ell, multiplicity = 2**k, 2**(100*k)
        thick, phi, order = 3, 2, 7
        places = phi * thick * ell
        budget = places * order * ell**3
        error = Q(ell**2 * budget, multiplicity * order * thick)
        assert error == Q(phi * ell**6, multiplicity)
        assert error + Q(1, multiplicity**2) <= Q(ell**8, multiplicity)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact arithmetic checks.")
    rejected_nemotron_lemma()
    primitive_cycles()
    recovery_and_coverage()
    sharp_covolume_comparison()
    normalization()
    print('Five finite exact-arithmetic checks passed. The arithmetic bridge remains unproved.')
