"""Exact first-quadrant cover of the gauge-fixed five-torus for T0."""
from fractions import Fraction
from itertools import product

# This grid represents every bisection of a free coordinate through depth 60,
# the dyadic radical brackets and all denominators in the two tensor bases.
S = 300 * 2**60


def root(n):
    a, b = S, n*S
    for _ in range(50):
        m = (a+b)//2
        if m*m <= n*S*S:
            a = m
        else:
            b = m
    return a, b


def negate(x):
    return -x[1], -x[0]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def multiply(x, y):
    values = [a*b for a in x for b in y]
    return min(values), max(values)


def square(x):
    a, b = x
    return (0 if a <= 0 <= b else min(a*a, b*b), max(a*a, b*b))


def columns():
    # cos(k*pi/6)/sqrt(6) in the real radical basis.
    six, two = root(6), root(2)
    c0, c1, c2 = tuple(v//6 for v in six), tuple(v//4 for v in two), tuple(v//12 for v in six)
    cosine = [c0, c1, c2, (0, 0), negate(c2), negate(c1),
              negate(c0), negate(c1), negate(c2), (0, 0), c2, c1]
    result = []
    for slope, bit, frequency in product(range(2), range(2), range(3)):
        column = []
        for a, r in product(range(2), range(3)):
            k = -(3*slope*a + 6*bit*a + 4*(slope*r*r + frequency*r))
            column.append((cosine[k % 12], cosine[(k-3) % 12]))
        result.append(column)
    return result, c0


def report():
    basis, pivot = columns()
    stack = [([pivot, (0, 0)] + [(0, 41*S//100)]*10, 0)]
    examined = off = certified = deepest = 0
    minimum = None
    while stack:
        box, depth = stack.pop()
        examined += 1
        deepest = max(deepest, depth)
        radii = [add(square(x), square(y)) for x, y in zip(box[::2], box[1::2])]
        if any(not lo <= S*S//6 <= hi for lo, hi in radii):
            off += 1
            continue
        # The six standard-basis residual intervals already contain zero.
        total = 0
        for col in basis:
            re = im = (0, 0)
            for (a, b), x, y in zip(col, box[::2], box[1::2]):
                re = add(re, add(multiply(a, x), negate(multiply(b, y))))
                im = add(im, add(multiply(a, y), multiply(b, x)))
            lo, hi = add(square(re), square(im))
            total += square((lo-S**4//6, hi-S**4//6))[0]
        if total:
            certified += 1
            minimum = total if minimum is None else min(minimum, total)
            continue
        if depth == 60:
            raise ValueError("unresolved torus box")
        i = max(range(2, 12), key=lambda k: box[k][1]-box[k][0])
        a, b = box[i]
        if (a+b) % 2:
            raise ValueError("inexact bisection")
        mid = (a+b)//2
        for pair in [(a, mid), (mid, b)]:
            stack.append((box[:i]+[pair]+box[i+1:], depth+1))
    return dict(authority_effect="None", nodes_examined=examined, coverage=dict(
        region_label="canonical T0 first-quadrant vector cell", certified=certified, off_torus=off,
        uncertified=0, complete=True, min_gap=str(Fraction(6*minimum, 5*S**8)), max_depth_used=deepest))
