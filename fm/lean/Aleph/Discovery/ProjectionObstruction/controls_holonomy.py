#!/usr/bin/env python3
"""Piece 8 controls: 080/090/120 finite residue.

Exact int/Fraction only. Classes: E exhaustive finite, W named
witness / positive detection, S supplied-value sanity (none).
"""
from collections import Counter
from fractions import Fraction as F
import itertools

C = Counter()

def check(cls, cond, msg=""):
    C[cls] += 1
    if not cond:
        raise AssertionError(f"{cls} failed: {msg}")

# --- 080 C2 diagonal projector over Fraction grid ---
def proj(u, w, z):
    a, b, c, d = z
    t = a + b + c + d
    return ((a+b)*w + u*(a+c) - t*u*w,
            (a+b)*(1-w) + u*(b+d) - t*u*(1-w),
            (c+d)*w + (1-u)*(a+c) - t*(1-u)*w,
            (c+d)*(1-w) + (1-u)*(b+d) - t*(1-u)*(1-w))

vals = [F(-1), F(-1, 2), F(0), F(1, 2), F(1)]
for u in [F(0), F(1, 5), F(1, 2), F(4, 5), F(1)]:
    for w in [F(0), F(3, 10), F(1, 2), F(7, 10), F(1)]:
        for z in itertools.product(vals, repeat=4):
            p = proj(u, w, z)
            check('E', p[0]+p[1] == z[0]+z[1] and p[2]+p[3] == z[2]+z[3])
            check('E', p[0]+p[2] == z[0]+z[2] and p[1]+p[3] == z[1]+z[3])
            check('E', proj(u, w, p) == p)
            kernel = (p == (0, 0, 0, 0))
            marg0 = (z[0]+z[1] == 0 and z[2]+z[3] == 0
                     and z[0]+z[2] == 0 and z[1]+z[3] == 0)
            check('E', kernel == marg0)

# C3 exact example + improvement + pairing (positive detection)
p = proj(F(4, 5), F(7, 10), (F(1), F(0), F(0), F(-1)))
R = (1-p[0], -p[1], -p[2], -1-p[3])
check('W', R == (F(-1, 2), F(1, 2), F(1, 2), F(-1, 2)))
X = (F(7, 10), F(3, 10), F(-7, 10), F(-3, 10))
shifted = tuple(R[i] + F(1, 10)*X[i] for i in range(4))
check('W', sum(abs(x) for x in shifted) == F(48, 25) < 2)
check('W', sum(abs(x) for x in R) == 2)
T = tuple(p[i] - F(1, 10)*X[i] for i in range(4))
check('W', T == (F(143,100), F(-53,100), F(-43,100), F(-47,100))
      and proj(F(4,5), F(7,10), T) == T and sum(T) == 0
      and tuple(z-t for z,t in zip((1,0,0,-1), T)) == shifted)
sgn = (-1, 1, 1, -1)
check('W', sum(sgn[i]*R[i] for i in range(4)) == 2)
check('W', sum(sgn[i]*X[i] for i in range(4)) == F(-4, 5))

# C4 spike: sampled trapezoid zero, actual positive
def endpoints(r):
    return r[0], r[2]

def coarse(r):
    return (r[0]+r[2])/2

def fine(r):
    return (r[0]+2*r[1]+r[2])/4

spike = (F(0), F(2), F(0))
zero = (F(0), F(0), F(0))
check('W', endpoints(spike) == endpoints(zero)
      and coarse(spike) == 0 and fine(spike) == 1 and fine(zero) == 0
      and coarse(spike) < fine(spike))
error = tuple(F(x-y) for x,y in zip((1,0,0,0),(0,1,0,0)))
check('W', sum(error) == 0
      and sum(o*e for o,e in zip((1,1,1,1), error)) == 0
      and sum(abs(e) for e in error) == 2)
# Identity pairing on constructed traceless residuals: the
# fourth coordinate is forced by trace zero, not assumed away.
for a in vals:
    for b in vals:
        for c in vals:
            r = (a, b, c, -a-b-c)
            check('E', sum(o*x for o, x in zip((1,1,1,1), r)) == 0)
            if any(x != 0 for x in r):
                check('E', sum(abs(x) for x in r) > 0)
# C6 halving exhaustive small ints
for nu in range(0, 9):
    for k in range(0, 5):
        for t in range(0, 9):
            if 2*k*t <= nu:
                d = nu*t - k*t*t
                check('E', nu*t <= 2*d)
# matching fixtures
check('W', (2*2-1)*3 >= 5 and (2*5-1)*1 >= 5)

# --- 090 triangle cochain exhaustive ---
def d0(x, y, z):
    return (y-x, z-y, z-x)

def circ(e):
    return e[0] + e[1] - e[2]

R3 = range(-3, 4)
for x, y, z in itertools.product(R3, repeat=3):
    check('E', circ(d0(x, y, z)) == 0)
for e in itertools.product(R3, repeat=3):
    # circulation zero iff coboundary (brute potentials)
    cob = any(d0(x, y, z) == e
              for x in range(-6, 7) for y in range(-6, 7)
              for z in range(-6, 7))
    check('E', (circ(e) == 0) == cob)
    # stickiness value = |circ|: brute gauge search + attainment
    best = min(sum(abs(e[i]-d0(x, y, z)[i]) for i in range(3))
               for x in R3 for y in range(-6, 7) for z in range(-6, 7))
    check('E', best == abs(circ(e)))
    # dual witness pairing
    check('E', e[0] + e[1] - e[2] == circ(e))
check('W', circ((1, 0, 0)) == 1)          # positive detection
check('W', circ((2, 3, 6)) == -1 and 2*3-6 == 0)  # vs curvature
check('W', circ((1, 1, 2)) == 0 and 1*1-2 == -1)
check('W', circ((1, 0, 0)) == circ((2, 0, 1)))

# hexagon cosine identity exhaustive
for x in range(-6, 7):
    for y in range(-6, 7):
        check('E', x*x + y*y - (y-x)*(y-x) == 2*x*y)
# Lorentz boost + telescoping exhaustive
for t in range(-6, 7):
    for x in range(-6, 7):
        check('E', (5*t-3*x)**2 - (5*x-3*t)**2 == 16*(t*t-x*x))
for a, b, c, d in itertools.product(range(-3, 4), repeat=4):
    check('E', (b-a)+(c-b)+(d-c) == d-a)

# --- 120 diag(1,-1) over Fraction grid ---
def B(p, q):
    return p[0]*q[0] - p[1]*q[1]

grid = [F(i, 2) for i in range(-4, 5)]
for v in itertools.product(grid, repeat=2):
    check('E', (B(v, (1, 1)) == 0) == (v[1] == v[0]))
    check('E', (B(v, (1, 0)) == 0) == (v[0] == 0))
    check('E', (B(v, v) == 0) == (v[1] == v[0] or v[1] == -v[0]))
    decompositions = [(a,b) for a,b in itertools.product(grid, repeat=2)
                      if (a+F(0), F(0)+b) == v]
    check('E', decompositions == [v])
for a in grid:
    check('E', (B((a,0), (1,0)) == 0) == ((a,0) == (0,0)))
check('W', B((1, 1), (1, 1)) == 0 and B((1, 1), (1, -1)) == 2)
check('W', B((2, 1), (2, 1)) == 3 and B((1, 2), (1, 2)) == -3)
check('W', not any((1, 0) == (a+b, a+b)
                   for a in grid for b in grid))

print("controls by class:", dict(C))
print("TOTAL", sum(C.values()), "controls, all passed")
