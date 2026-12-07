"""Compute product-triple Gram probabilities in the twelfth cyclotomic field."""
from fractions import Fraction
from itertools import product


def basis(n, slope):
    return [[(0 if x == c else None) if slope is None else
             (3*slope + 6*c)*x if n == 2 else 4*(slope*x*x + c*x)
             for x in range(n)] for c in range(n)]


def tensor(u, v):
    return [None if x is None or y is None else (x+y) % 12 for x, y in product(u, v)]


def probability(u, v):
    # |sum zeta_12^e|² as an integer polynomial modulo x^4-x²+1.
    support = [b-a for a, b in zip(u, v) if a is not None and b is not None]
    norm = [0]*12
    for a, b in product(support, repeat=2):
        norm[(a-b) % 12] += 1
    for k in range(11, 3, -1):
        norm[k-2] += norm[k]
        norm[k-4] -= norm[k]
    if any(norm[1:4]):
        raise ValueError("nonrational squared overlap")
    return Fraction(norm[0], (len(u)-u.count(None))*(len(v)-v.count(None)))


def verify_bases(bases):
    d = len(bases[0])
    for n, left in enumerate(bases):
        for m, right in enumerate(bases):
            for i, u in enumerate(left):
                for j, v in enumerate(right):
                    if probability(u, v) != (int(i == j) if n == m else Fraction(1, d)):
                        raise ValueError("product factor Gram identity failed")


def report():
    qb = [basis(2, s) for s in (None, 0, 1)]
    qt = [basis(3, s) for s in (None, 0, 1, 2)]
    for local in (qb, qt):
        verify_bases(local)
    counts = []
    for conditioned in (False, True):
        columns = [[tensor(u, v) for j, u in enumerate(qubits)
                    for v in qt[s + int(conditioned and s == 2 and j == 1)]]
                   for s, qubits in enumerate(qb)]
        verify_bases(columns)
        seeds = [(qb[2][0], qt[3]), (qb[2][1], qt[2])] if conditioned else [(qb[0][0], qt[3])]
        rays = [tensor(u, v) for u, local in seeds for v in local]
        for ray in rays:
            residual = sum((probability(ray, col) - Fraction(1, 6))**2 for group in columns for col in group)
            if 1 - Fraction(6, 5)*residual != Fraction(4, 5):
                raise ValueError("product equality ray misses the ceiling")
        counts.append(len(rays))
    return dict(ceiling="4/5", aligned_rays_checked=counts[0], conditioned_rays_checked=counts[1])
