#!/usr/bin/env python3
"""Independent exact replay of the two-ship comparison model."""

from fractions import Fraction
from itertools import product


ONE = (1, 0, 0, 0)
I = (0, 1, 0, 0)
J = (0, 0, 1, 0)
K = (0, 0, 0, 1)


def neg(q):
    return tuple(-coordinate for coordinate in q)


def multiply(p, q):
    """Hamilton product on signed coordinate vectors."""
    a, b, c, d = p
    e, f, g, h = q
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def inverse(q):
    a, b, c, d = q
    return (a, -b, -c, -d)


def rotation(q):
    return tuple(map(abs, q))


def sign(q):
    return sum(q) < 0


def contrast(a, b, left, right):
    return multiply(inverse(multiply(left, a)), multiply(right, b))[0]


def probability(value):
    return Fraction(1 + value, 2)


def profiles(histories_a, histories_b, controls, read):
    table = {
        (a, b): tuple(read(a, b, control) for control in controls)
        for a, b in product(histories_a, histories_b)
    }
    rows = {a: tuple(table[a, b] for b in histories_b) for a in histories_a}
    columns = {b: tuple(table[a, b] for a in histories_a) for b in histories_b}
    return table, rows, columns


def counts(table, rows, columns):
    return tuple(len(set(mapping.values())) for mapping in (table, rows, columns))


def verify_q8():
    axes = (ONE, I, J, K)
    group = axes + tuple(map(neg, axes))
    assert len(set(group)) == 8
    assert multiply(I, J) == K and multiply(J, I) == neg(K)
    for a, b, c in product(group, repeat=3):
        assert multiply(multiply(a, b), c) == multiply(a, multiply(b, c))
    for a in group:
        assert multiply(ONE, a) == multiply(a, ONE) == a
        assert multiply(inverse(a), a) == multiply(a, inverse(a)) == ONE

    subgroups = {
        "{1}": (ONE,),
        "<i>": (ONE, I, neg(ONE), neg(I)),
        "<j>": (ONE, J, neg(ONE), neg(J)),
        "Q8": group,
    }
    for subgroup in subgroups.values():
        assert ONE in subgroup
        assert all(inverse(a) in subgroup for a in subgroup)
        assert all(multiply(a, b) in subgroup for a, b in product(subgroup, repeat=2))

    print("Q8: 8 histories per ship, 64 joint history pairs")
    print("H_A / H_B | effective controls | joint | A | B")
    cases = (("{1}", "{1}", 3), ("<i>", "{1}", 5), ("<i>", "<j>", 8), ("Q8", "Q8", 8))
    for left, right, expected in cases:
        controls = tuple(product(subgroups[left], subgroups[right]))
        effective = {multiply(inverse(l), r) for l, r in controls}
        table, rows, columns = profiles(group, group, controls, lambda a, b, c: contrast(a, b, *c))
        assert len(table) == 64 and counts(table, rows, columns) == (expected, 8, 8)
        observed = {u for t in effective for u in (inverse(t), neg(inverse(t)))}
        assert expected == len(observed) + (len(observed) < len(group))
        for (a, b), profile in table.items():
            relative = multiply(b, inverse(a))
            assert profile == tuple(multiply(multiply(inverse(l), r), relative)[0] for l, r in controls)
        print(f"{left} / {right} | {len(effective)} | {expected} | 8 | 8")

    assert rotation(ONE) == rotation(neg(ONE))
    assert (probability(contrast(ONE, ONE, ONE, ONE)),
            probability(contrast(neg(ONE), ONE, ONE, ONE))) == (1, 0)
    print("sign collision: rotation(+1) = rotation(-1), P0(+1,+1) = 1, P0(-1,+1) = 0")

    def correction(x, y):
        return sign(multiply(x, y))

    def axis_multiply(x, y):
        return rotation(multiply(x, y))

    for a, b in product(group, repeat=2):
        assert rotation(multiply(a, b)) == axis_multiply(rotation(a), rotation(b))
        assert sign(multiply(a, b)) == (sign(a) ^ sign(b) ^ correction(rotation(a), rotation(b)))
    for x, y, z in product(axes, repeat=3):
        assert (correction(x, y) ^ correction(axis_multiply(x, y), z)
                == correction(y, z) ^ correction(x, axis_multiply(y, z)))
    homomorphic_sections = 0
    for lifts in product((False, True), repeat=len(axes)):
        section = {axis: neg(axis) if lift else axis for axis, lift in zip(axes, lifts)}
        homomorphic_sections += all(
            section[axis_multiply(x, y)] == multiply(section[x], section[y])
            for x, y in product(axes, repeat=2)
        )
    assert homomorphic_sections == 0
    print("sign composition: 64 products, 64 cocycle triples, 0/16 homomorphic sections")

    pair = (ONE, I)
    other = (J, neg(K))
    assert multiply(inverse(pair[0]), pair[1]) == multiply(inverse(other[0]), other[1]) == I
    assert (contrast(*pair, ONE, I), contrast(*other, ONE, I)) == (-1, 1)
    print("noncommuting control: (1,i) and (j,-k) have A^-1 B = i, contrasts -1 and +1 at (1,i)")

    controls = ((ONE, ONE),)
    read = lambda a, b, c: contrast(a, b, *c)
    assert counts(*profiles(group, (ONE,), controls, read)) == (3, 3, 1)
    assert counts(*profiles((I, neg(I)), (ONE,), controls, read)) == (1, 1, 1)
    assert counts(*profiles((I, neg(I)), (ONE,), ((I, ONE),), read)) == (2, 2, 1)
    assert counts(*profiles(group, group, (), read)) == (1, 1, 1)
    print("restricted partners: (J,A,B) = (3,3,1); hidden sign 1 -> 2 profiles when i is tested")

    for a, b, control in product(group, group, product(group, repeat=2)):
        a_rep = neg(rotation(a)) if sign(a) else rotation(a)
        b_rep = neg(rotation(b)) if sign(b) else rotation(b)
        assert read(a_rep, b_rep, control) == read(a, b, control)
    assert len({sign(a) for a in group}) == 2
    for a, b in product(group, repeat=2):
        value = contrast(a, b, ONE, ONE)
        phases = {probability(value), probability(-value)}
        flipped = contrast(neg(a), b, ONE, ONE)
        assert phases == {probability(flipped), probability(-flipped)}
        assert (probability(value) + probability(-value)) / 2 == Fraction(1, 2)
    print("shared rotations: 2 sign messages each; untracked ± phase merges sign sets; phase averaging gives P0=1/2")


def check_group(group, identity, mul, inv, read, expected):
    controls = ((identity, identity), (group[-1], identity))
    table, rows, columns = profiles(
        group, group, controls,
        lambda a, b, c: read(mul(inv(a), mul(mul(inv(c[0]), c[1]), b))),
    )
    left_stabilizer = {s for s in group if all(read(mul(s, x)) == read(x) for x in group)}
    right_stabilizer = {s for s in group if all(read(mul(x, s)) == read(x) for x in group)}
    for x, y in product(group, repeat=2):
        assert (rows[x] == rows[y]) == (mul(inv(x), y) in left_stabilizer)
        assert (columns[x] == columns[y]) == (mul(inv(x), y) in right_stabilizer)
    assert counts(table, rows, columns) == expected
    assert len(set(rows.values())) * len(left_stabilizer) == len(group)
    assert len(set(columns.values())) * len(right_stabilizer) == len(group)


def verify_countermodels():
    check_group((0,), 0, lambda a, b: 0, lambda a: 0, lambda a: 1, (1, 1, 1))
    check_group(tuple(range(4)), 0, lambda a, b: (a + b) % 4, lambda a: -a % 4,
                lambda a: a % 2, (2, 2, 2))
    check_group(tuple(range(8)), 0, lambda a, b: a ^ b, lambda a: a,
                lambda a: a == 0, (3, 8, 8))

    def dihedral_mul(a, b):
        r, reflection = a
        s, reflected = b
        return ((r + (-s if reflection else s)) % 4, reflection ^ reflected)

    def dihedral_inv(a):
        r, reflection = a
        return ((r if reflection else -r) % 4, reflection)

    # A translate of a nonnormal reflection subgroup has different left/right stabilizers.
    dihedral = tuple(product(range(4), range(2)))
    x = (1, 0)
    supported = {dihedral_mul(x, h) for h in ((0, 0), (0, 1))}
    check_group(dihedral, (0, 0), dihedral_mul, dihedral_inv, supported.__contains__, (3, 4, 4))
    left = {s for s in dihedral if {dihedral_mul(s, t) for t in supported} == supported}
    right = {s for s in dihedral if {dihedral_mul(t, s) for t in supported} == supported}
    assert left != right
    print("controls passed: trivial; C4 nonfaithful sign character; C2^3 equality; D8 unequal stabilizers")


if __name__ == "__main__":
    verify_q8()
    verify_countermodels()
