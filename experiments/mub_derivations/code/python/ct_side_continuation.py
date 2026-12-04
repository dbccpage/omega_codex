# SPDX-License-Identifier: Apache-2.0
"""Uniform contraction of each pair of side rows on a four-dimensional seed ball."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import isqrt
from ct_center_sides import cis, EPS, RADIUS, inverse

TUBE = Q(1, 64)
GRID = 2**40


@lru_cache(maxsize=1)
def signature_identity():
    """Expand 8i det J = conjugate(Psi) - Psi in six Laurent variables."""
    def parity(p):
        return (-1)**sum(x > y for k, x in enumerate(p) for y in p[k+1:])

    # With at most six unit factors on either side, base 16 separates exponents.
    units = [16**j for j in range(6)]
    determinant = Counter()
    for p in permutations(range(6)):
        key, coefficient = 0, parity(p)
        for row, col in enumerate(p):
            group, j = row//2, col % 3
            if (group == 0 and col >= 3) or (group == 1 and col < 3):
                break
            power = (units[j], units[j+3], units[j]-units[j+3])[group]
            key += power if row % 2 == 0 else -power
            if group == 2 and col >= 3:
                coefficient *= -1
        else:
            determinant[key] += coefficient
    perm_terms = [(units[p[1]]+units[3+p[2]], parity(p)) for p in permutations(range(3))]
    difference = Counter()
    for (a, _), (b, s), (c, t) in product(perm_terms, repeat=3):
        key = a+b+c-sum(units)
        difference[-key] += s*t
        difference[key] -= s*t
    return determinant == difference and sum(bool(v) for v in difference.values()) == 48


def norm(values):
    squared = sum(x*x for x in values)
    return Q(isqrt(int(squared*GRID**2))+1, GRID)


def terms(theta, frame, phases, tangents, transpose):
    def position(i, j):
        return 6*j+i if transpose else 6*i+j

    def phase(i, j):
        j0, i0, ij = position(0, j), position(i, 0), position(i, j)
        if 1 <= j <= 2:
            k = 2*(j-1)+(i-1) if transpose else 2*(i-1)+(j-1)
            return theta[k], frame[k]
        d = [tangents[4*ij+k]-tangents[4*i0+k]-tangents[4*j0+k]+tangents[k] for k in range(4)]
        return phases[ij]-phases[i0]-phases[j0]+phases[0], d

    for h, (a, b) in enumerate(((1, 0), (0, 1), (1, -1))):
        for j in range(6):
            u, du = phase(1, j)
            v, dv = phase(2, j)
            re, im = cis(a*u+b*v)
            slope = [a*x+b*y for x, y in zip(du, dv)]
            mask = [0]*6
            if j >= 3:
                mask[j-3], mask[j] = a, b
            yield h, re, im, slope, mask


def contracts(system, r):
    jac = [[Q(0)]*6 for _ in range(6)]
    for h, re, im, _, m in system:
        for k, mk in enumerate(m):
            jac[2*h][k] -= im*mk
            jac[2*h+1][k] += re*mk
    preconditioner = inverse(jac)
    if preconditioner is None:
        return False
    for i, row in enumerate(preconditioner):
        row = [Q(round(x*GRID), GRID) for x in row]
        value = error = curvature = Q(0)
        grad, hess = [Q(0)]*4, [Q(0)]*16
        derivative = [Q(-int(i == k)) for k in range(6)]
        derivative_grad = [[Q(0)]*4 for _ in range(6)]
        derivative_error = Q(0)
        for h, re, im, d, m in system:
            x, y = row[2*h:2*h+2]
            c, first = x*re+y*im, -x*im+y*re
            magnitude = norm((x, y))
            uncertainty = EPS*(abs(x)+abs(y))
            delta = r*norm(d)
            value += c
            error += uncertainty*(1+delta+delta**2/2)+magnitude*delta**3/6
            for a in range(4):
                grad[a] += first*d[a]
                for b in range(4):
                    hess[4*a+b] -= c*d[a]*d[b]
            count = sum(map(abs, m))
            for k, mk in enumerate(m):
                if mk:
                    derivative[k] += first*mk
                    for a in range(4):
                        derivative_grad[k][a] -= c*mk*d[a]
            derivative_error += count*(uncertainty*(1+delta)+magnitude*delta**2/2)
            curvature += magnitude*count**2
        residual = abs(value)+r*norm(grad)+r*r*norm(hess)/2+error
        slope = sum(map(abs, derivative))+r*sum(norm(g) for g in derivative_grad)+derivative_error
        if residual+(slope+curvature*TUBE)*TUBE >= TUBE:
            return False
    return True


def verify(theta, frame, phases, tangents, radius):
    return signature_identity() and len(tangents) == 144 and all(
        contracts(list(terms(theta, frame, phases, tangents, transpose)), radius)
        for transpose in (False, True))

def shared_anchor(parent, child, tangents, w):
    """Contain the original center root in the child's labelled affine tube."""
    difference = [q-p+sum(a*b for a,b in zip(w, tangents[4*j:4*j+4]))
                  for j,(p,q) in enumerate(zip(parent, child))]
    for i in (1, 2):
        for j in (3, 4, 5):
            for row, col in ((i, j), (j, i)):
                delta = difference[6*row+col]-difference[6*row]-difference[col]+difference[0]
                if abs(delta)+RADIUS >= TUBE:
                    return False
    return True
