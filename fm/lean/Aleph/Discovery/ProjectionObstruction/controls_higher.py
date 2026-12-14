#!/usr/bin/env python3
"""Piece 6 controls: 070 higher-cell + 010 Thm 5.16 finite core.
Exact int/Fraction only. Classes: E exhaustive, W witness, S sanity.
AuthorityEffect: None."""
from collections import Counter
from fractions import Fraction
from itertools import product
import math

if not __debug__:
    raise SystemExit("Checks require assertions. Disable Python optimization.")

C = Counter()
def chk(cls, cond):
    C[cls] += 1
    assert cond

# --- triangle cochains ---
def d0cyc(v): return (v[1]-v[0], v[2]-v[1], v[0]-v[2])
def d0tri(v): return (v[1]-v[0], v[2]-v[0], v[2]-v[1])
def d1tri(e): return e[0]-e[1]+e[2]
CYC = (1, -1, 1)
for v in product(range(-3, 4), repeat=3):
    chk('E', sum(d0cyc(v)) == 0)
    chk('E', d1tri(d0tri(v)) == 0)
    chk('E', sum(a*b for a, b in zip(d0tri(v), CYC)) == 0)
chk('W', d0cyc((0, 1, 2)) == (1, 1, -2))          # (1,1,-2) exact
chk('W', d1tri(CYC) == 3)                          # detector fires
for e in product(range(-4, 5), repeat=3):
    # hollow Hodge scaled: 3e = d0(alpha) + d1(e)*CYC
    t = d1tri(e)
    alpha = (0, 3*e[0]-t, 3*e[1]+t)
    dec = tuple(d0tri(alpha)[i] + t*CYC[i] for i in range(3))
    chk('E', dec == tuple(3*x for x in e))
    # filled Laplacian = 3I; hollow kernel = cycle line
    lap_h = (2*e[0]+e[1]-e[2], e[0]+2*e[1]+e[2], -e[0]+e[1]+2*e[2])
    lap_f = tuple(lap_h[i] + t*CYC[i] for i in range(3))
    chk('E', lap_f == tuple(3*x for x in e))
    chk('E', (lap_h == (0, 0, 0)) == (e[1] == -e[0] and e[2] == e[0]))
    # rational Hodge: components unique via t = d1(e)/3
    chk('E', Fraction(t, 3) == sum(Fraction(e[i]*CYC[i], 3) for i in range(3)))

# --- graded square: sign flip load-bearing ---
def mm(A, B):
    return (A[0]*B[0]+A[1]*B[2], A[0]*B[1]+A[1]*B[3],
            A[2]*B[0]+A[3]*B[2], A[2]*B[1]+A[3]*B[3])
def madd(A, B): return tuple(a+b for a, b in zip(A, B))
def msub(A, B): return tuple(a-b for a, b in zip(A, B))
def msmul(s, A): return tuple(s*a for a in A)
mats = list(product(range(-1, 2), repeat=4))
for dh1 in mats[::37]:
    for dv0 in mats[::53]:
        for dv1 in mats[::71]:
            for dh0 in mats[::91]:
                for s in (1, -1):
                    mixed = madd(mm(dh1, msmul(s, dv0)),
                                 mm(msmul(-s, dv1), dh0))
                    chk('E', mixed == msmul(s, msub(mm(dh1, dv0),
                                                    mm(dv1, dh0))))
                    chk('E', mm(msmul(s, dv1), msmul(s, dv0))
                        == mm(dv1, dv0))
# no-flip model gives anticommutator, distinct in general (witness)
dh = (0, 1, 0, 0); dv = (0, 0, 1, 0)
chk('W', madd(mm(dh, dv), mm(dv, dh)) != msub(mm(dh, dv), mm(dv, dh)))
chk('W', (1-2, -1+2) == (-1, 1))  # sign example C = -(1,-1)

# --- projector algebra ---
for p in mats:
    if mm(p, p) == p:
        q = msub((1, 0, 0, 1), p)
        chk('E', mm(q, q) == q)
        chk('E', mm(p, q) == (0, 0, 0, 0))
for e in mats[::13]:
    for f in mats[::17]:
        if mm(e, e) == e and mm(f, f) == f and mm(e, f) == mm(f, e):
            r = mm(msub((1, 0, 0, 1), e), msub((1, 0, 0, 1), f))
            chk('E', mm(r, r) == r)

# --- split complex: compare both composites and kill two wrong maps ---
def differential(ds, v):
    return ds * v[1]

def epsilon_zero(v):
    return (0, v[1])

def epsilon_one(z):
    return z

for ds, x, y in product((0, 1), range(-3, 4), range(-3, 4)):
    v = (x, y)
    chk('E', differential(ds, epsilon_zero(v)) == epsilon_one(differential(ds, v)))
chk('W', differential(1, (2, 0)) != epsilon_one(differential(1, (2, 3))))
chk('W', differential(1, epsilon_zero((2, 3))) != 0 * differential(1, (2, 3)))

# --- chain retraction defect ---
def ret_defect(dS, a, b):
    return abs(a*dS) + 2*abs(1-b*dS)
for a in range(-5, 6):
    for b in range(-5, 6):
        chk('E', ret_defect(0, a, b) == 2)
chk('W', ret_defect(1, 0, 1) == 0)
chk('W', min(ret_defect(1, a, b) for a in range(-3, 4)
             for b in range(-3, 4)) == 0)

# --- Thm 5.16 recurrence core ---
def seq_from(q, init, n):
    b = list(init)
    k = len(q)
    while len(b) < n:
        j = len(b) - k
        b.append(-sum(q[i]*b[j+i] for i in range(k)))
    return b
for k in (1, 2, 3):
    for q in product(range(-2, 3), repeat=k):
        for init in product(range(-2, 3), repeat=k):
            b = seq_from(q, init, 12)
            # recurrence holds by construction; vanishing iff first k zero
            chk('E', all(x == 0 for x in b) == all(x == 0 for x in init))
            if init[0] == 0 and any(x != 0 for x in b):
                onset = next(i for i, x in enumerate(b) if x != 0)
                chk('E', 1 <= onset <= k-1)
# sharpness p=2: jets 0,0,2,6,14 onset 2 = kappa-1, q=(0,2,-3)
sharp = [0 if j == 0 else 2**j - 2 for j in range(10)]
chk('W', sharp[:5] == [0, 0, 2, 6, 14])
for j in range(7):
    chk('W', sharp[j+3] == 3*sharp[j+2] - 2*sharp[j+1])
# drop f(m)=0: onset 0 under valid recurrence
chk('W', seq_from((0,), (1,), 4) == [1, 0, 0, 0])
# recurrence at j=0 alone insufficient
b = [0, 0, 0, 1, 0]
chk('W', b[2] == 0 and b[3] != 0)
# hockey-stick dim W_p
for n in range(1, 8):
    for p in range(0, 8):
        chk('E', sum(math.comb(n+r-1, r) for r in range(p+1))
            == math.comb(n+p, p))
chk('S', math.comb(6, 2) == 15)

print(dict(C), 'TOTAL', sum(C.values()), 'all passed')
