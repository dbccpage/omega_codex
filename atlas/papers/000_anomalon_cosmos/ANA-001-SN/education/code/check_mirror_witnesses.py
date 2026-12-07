"""Exact finite checks for the six mirror and witness-transport prompts."""
from fractions import Fraction
from itertools import product

UNITS = (1, 5, 7, 11)
SWAP = (1, 0, 3, 2)
REPORTS = (1, 1, 3, 3)


def descends(values):
    return all(
        REPORTS[i] != REPORTS[j] or values[i] == values[j]
        for i in range(4)
        for j in range(4)
    )


def has_uniform_law(values, coefficient):
    return all(values[SWAP[i]] == coefficient * values[i] for i in range(4))


def is_character(values):
    return values[0] == 1 and all(
        values[UNITS.index(x * y % 12)] == values[i] * values[j]
        for i, x in enumerate(UNITS)
        for j, y in enumerate(UNITS)
    )


def check_sign_tables():
    tables = list(product((1, -1), repeat=4))
    local_agreement = [values for values in tables if values[0] == values[1]]
    assert len(local_agreement) == 8
    assert sum(descends(values) for values in local_agreement) == 4
    for values in tables:
        for coefficient in (1, -1):
            if has_uniform_law(values, coefficient):
                assert (values[0] == values[1]) == (values[2] == values[3])
                assert descends(values) == (coefficient == 1)
    characters = [values for values in tables if is_character(values)]
    assert characters == [
        (1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1),
    ]
    assert all(descends(values) == (values[1] == 1) for values in characters)
    hybrid = (1, 1, 1, -1)
    assert hybrid[0] == hybrid[1]
    assert not any(has_uniform_law(hybrid, c) for c in (1, -1))


def check_implication_directions():
    verdicts = list(product((False, True), repeat=2))
    forward = [(p, q) for p, q in verdicts if not p or q]
    reverse = [(p, q) for p, q in verdicts if not q or p]
    assert (False, False) in forward and (False, True) in forward
    assert (True, True) in reverse and (True, False) in reverse
    assert all(q for p, q in forward if p)
    assert all(not q for p, q in reverse if not p)


def check_reflection_and_observations():
    seeds = (Fraction(1, 4), Fraction(3, 4))
    mean = sum(seeds) / 2
    variance = sum((value - mean)**2 for value in seeds) / 2
    assert variance == Fraction(1, 16)
    assert all((value + (1 - value)) / 2 == Fraction(1, 2) for value in seeds)
    assert len({(person, side) for person in (0, 1) for side in (0, 1)}) == 4


def check_unimodular_shear():
    for shear in (0, 1, 2, 10, 10**6):
        basis = ((1, shear), (0, 1))
        inverse = ((1, -shear), (0, 1))
        identity = tuple(
            tuple(sum(basis[i][k] * inverse[k][j] for k in range(2)) for j in range(2))
            for i in range(2)
        )
        assert identity == ((1, 0), (0, 1))
        second_norm_squared = shear * shear + 1
        gram_determinant = second_norm_squared - shear * shear
        assert gram_determinant == 1
        if shear >= 2:
            assert second_norm_squared > 2


if __name__ == '__main__':
    check_sign_tables()
    check_implication_directions()
    check_reflection_and_observations()
    check_unimodular_shear()
    print('16 sign tables, 4 characters, implication directions, reflection and unimodular-basis checks passed.')
