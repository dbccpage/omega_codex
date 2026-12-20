"""Exact finite controls for the conditional Clifford–Cartan reconstruction."""

from fractions import Fraction
from itertools import combinations, product

from exact_carriers import GaussianRational


g = GaussianRational.of
zero, one, imaginary = g(0), g(1), g(0, 1)


def identity(size):
    return tuple(tuple(g(int(row == col)) for col in range(size)) for row in range(size))


def add(left, right):
    return tuple(tuple(a + b for a, b in zip(row, other)) for row, other in zip(left, right))


def scale(scalar, matrix):
    return tuple(tuple(scalar * entry for entry in row) for row in matrix)


def subtract(left, right):
    return add(left, scale(-one, right))


def multiply(left, right):
    return tuple(
        tuple(sum((a * b for a, b in zip(row, col)), zero) for col in zip(*right))
        for row in left
    )


def dagger(matrix):
    return tuple(tuple(entry.conj() for entry in col) for col in zip(*matrix))


def congruence(transform, matrix):
    return multiply(multiply(transform, matrix), dagger(transform))


def adjugate(matrix):
    (a, b), (c, d) = matrix
    return ((d, -b), (-c, a))


def determinant(matrix):
    (a, b), (c, d) = matrix
    return a * d - b * c


def trace_pair(left, right):
    matrix = multiply(left, right)
    return g(Fraction(1, 2)) * (matrix[0][0] + matrix[1][1])


def tensor(left, right):
    return tuple(
        tuple(a * b for a in row for b in other)
        for row in left for other in right
    )


def commutator(left, right):
    return subtract(multiply(left, right), multiply(right, left))


def anticommutator(left, right):
    return add(multiply(left, right), multiply(right, left))


I = identity(2)
X = ((zero, one), (one, zero))
Y = ((zero, -imaginary), (imaginary, zero))
Z = ((one, zero), (zero, -one))
paulis = X, Y, Z


def special_unitary(a, b):
    return ((a, -b.conj()), (b, a.conj()))


def check_mixers():
    half = g(Fraction(1, 2), Fraction(1, 2))
    mixer = special_unitary(half, half)
    squared = multiply(mixer, mixer)
    assert multiply(dagger(mixer), mixer) == I
    assert determinant(mixer) == one
    assert add(squared, I) == mixer
    assert multiply(squared, mixer) == scale(-one, I)
    assert [congruence(mixer, axis) for axis in (Z, X, scale(-one, Y))] == [
        X, scale(-one, Y), Z
    ]

    cyclic = set()
    power = I
    for _ in range(6):
        cyclic.add(power)
        power = multiply(power, mixer)
    assert len(cyclic) == 6 and power == I

    quaternion = {scale(sign, axis) for sign in (one, -one)
                  for axis in (I, *(scale(imaginary, p) for p in paulis))}
    tetrahedral = {multiply(q, power) for q in quaternion for power in (I, mixer, squared)}
    assert len(tetrahedral) == 24
    assert {multiply(left, right) for left in tetrahedral for right in tetrahedral} == tetrahedral
    for q in quaternion:
        assert congruence(mixer, q) in quaternion

    # A rational parametrization supplies 81 exact pairs on the two norm circles.
    circle = [
        half * g(Fraction(1 - t*t, 1 + t*t), Fraction(2*t, 1 + t*t))
        for t in range(-4, 5)
    ]
    for a, b in product(circle, repeat=2):
        unitary = special_unitary(a, b)
        first = congruence(unitary, Z)
        second = congruence(unitary, first)
        oriented_third = scale(-imaginary, multiply(Z, first))
        coefficient = -4 * a.re * a.im
        assert determinant(unitary) == one and coefficient != 0
        assert second == add(scale(g(1 - 4 * a.re**2), Z),
                             scale(g(coefficient), oriented_third))
        assert multiply(oriented_third, oriented_third) == I
        for left, right in combinations((Z, first, oriented_third), 2):
            assert anticommutator(left, right) == scale(zero, I)
        assert multiply(multiply(Z, first), oriented_third) == scale(imaginary, I)
    return len(circle)**2


def check_bell():
    a0, a1 = tensor(Z, I), tensor(X, I)
    b0, b1 = tensor(I, Z), tensor(I, X)
    ca, cb = commutator(a0, a1), commutator(b0, b1)
    chsh = add(multiply(a0, add(b0, b1)), multiply(a1, subtract(b0, b1)))
    remainder = subtract(scale(g(8), identity(4)), multiply(chsh, chsh))
    difference, total = subtract(ca, cb), add(ca, cb)
    assert anticommutator(a0, a1) == anticommutator(b0, b1) == scale(zero, identity(4))
    assert scale(g(2), remainder) == multiply(dagger(difference), difference)
    assert remainder[0][3] == g(4)
    assert scale(g(Fraction(1, 2)), multiply(dagger(total), total))[0][3] == g(-4)

    assignments = list(product((-1, 1), repeat=4))
    scores = [a*b + a*d + c*b - c*d for a, c, b, d in assignments]
    weights = [Fraction(1 + score, 16) for score in scores]
    assert set(scores) == {-2, 2}
    assert sum(weights) == 1 and weights.count(Fraction(-1, 16)) == 8
    for alice, bob, parity in ((0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, -1)):
        for outcome_a, outcome_b in product((-1, 1), repeat=2):
            marginal = sum(w for row, w in zip(assignments, weights)
                           if (row[alice], row[bob]) == (outcome_a, outcome_b))
            assert marginal == (Fraction(1, 2) if outcome_a * outcome_b == parity else 0)


def spin_bivector(left, right):
    return scale(g(Fraction(-1, 2)),
                 subtract(multiply(left, adjugate(right)), multiply(right, adjugate(left))))


def check_geometry_and_transport():
    basis = I, X, Y, Z
    electric = tuple(spin_bivector(I, axis) for axis in paulis)
    magnetic = tuple(spin_bivector(paulis[j], paulis[k]) for j, k in ((1, 2), (2, 0), (0, 1)))
    assert electric == paulis
    assert magnetic == tuple(scale(imaginary, axis) for axis in paulis)
    for index, (e, m) in enumerate(zip(electric, magnetic)):
        assert scale(-imaginary, e) == scale(-one, m)
        assert scale(-imaginary, m) == e
        for other, axis in enumerate(electric):
            assert trace_pair(e, axis) == g(int(index == other))
            assert trace_pair(e, magnetic[other]) == g(0, int(index == other))

    a = ((one, g(1, 1)), (zero, one))
    assert determinant(a) == one
    for left, right in combinations(basis, 2):
        bivector = spin_bivector(left, right)
        assert spin_bivector(congruence(a, left), congruence(a, right)) == (
            multiply(multiply(a, bivector), adjugate(a))
        )

    # These normalized proper maps have denominator classes 2 and 3.
    # 2 is a Gaussian norm but not a rational square. The exclusion of 3
    # from the Gaussian norm group is proved by descent in the monograph.
    for d in (2, 3):
        a = ((g(d), zero), (zero, one))
        image = scale(g(Fraction(1, d)), congruence(a, I))
        assert image == ((g(d), zero), (zero, g(Fraction(1, d))))
        assert determinant(image) == one
        if d == 2:
            unnormalized = scale(g(Fraction(1, 2), Fraction(1, 2)), a)
            assert congruence(unnormalized, I) == image
            assert determinant(unnormalized).norm_sq() == 1

    p = ((g(2), one), (one, g(2)))
    inverse = scale(g(Fraction(1, 3)), adjugate(p))
    assert multiply(p, inverse) == I and determinant(p) == g(3)
    gram = tuple(tuple(trace_pair(left, multiply(multiply(p, right), inverse))
                       for right in paulis) for left in paulis)
    assert gram == dagger(gram)
    assert multiply(gram, tuple(zip(*gram))) == identity(3)

    # Transport between distinct presentations, followed by a central return.
    t = ((one, g(1, 1)), (zero, one))
    t_inverse = adjugate(t)
    target_pairing = congruence(dagger(t_inverse), p)
    return_edge = scale(-one, t_inverse)
    assert congruence(dagger(t), target_pairing) == p
    assert congruence(dagger(return_edge), p) == target_pairing
    loop = multiply(return_edge, t)
    assert loop == scale(-one, I)
    assert all(congruence(loop, vector) == vector for vector in basis)
    assert add(I, loop) == scale(zero, I)


if __name__ == "__main__":
    checked_mixers = check_mixers()
    check_bell()
    check_geometry_and_transport()
    print(f"Exact controls passed: {checked_mixers} mixer pairs, C6 and 24-element group, "
          "CHSH and PR marginals, spin–Hodge basis, rational images, Cartan Gram, and transport.")
