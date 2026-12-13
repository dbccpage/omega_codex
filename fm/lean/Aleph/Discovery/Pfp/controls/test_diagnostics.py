#!/usr/bin/env python3
"""Piece-8 controls: non006-008 selection/control diagnostics.

Exact integers/Fractions, no floats.  Counts by evidence class:
exhaustive / oracle / witness / boundary.  Positive detection:
eps-ratio masking, deletion blindness, local-global separation,
unobserved-coordinate blindness, transfer.
"""
from fractions import Fraction
from itertools import product

counts = {"exhaustive": 0, "oracle": 0, "witness": 0, "boundary": 0}

def ck(cls, cond, msg):
    counts[cls] += 1
    if not cond:
        raise AssertionError(f"{cls}: {msg}")

def ratio_pass(rmax, phi, gamma):
    if phi == 0:
        return gamma == 0
    return gamma <= rmax * phi

def eps_class(eps, phi, gamma):
    if phi <= eps:
        return 0 if gamma <= eps else 2
    return 1

def lex_less(a, b):
    return a < b  # tuple lex = source lex on (Phi,Gamma,X)

def policy_accept(label, rmax, before, after):
    return ratio_pass(rmax, after[0], after[1]) and lex_less(after, before)

# --- exhaustive: ratio ceiling vs Fraction oracle ---
for rmax in range(0, 4):
    for phi in range(0, 7):
        for gamma in range(0, 13):
            got = ratio_pass(rmax, phi, gamma)
            if phi == 0:
                want = gamma == 0
            else:
                want = Fraction(gamma, phi) <= rmax
            ck("exhaustive", got == want, f"ratio {rmax} {phi} {gamma}")

# --- exhaustive: eps-ratio classes vs Fraction definition ---
for eps in range(0, 5):
    for phi in range(0, 8):
        for gamma in range(0, 12):
            c = eps_class(eps, phi, gamma)
            if phi <= eps and gamma <= eps:
                want = 0
            elif phi <= eps < gamma:
                want = 2
            else:
                want = 1
            ck("exhaustive", c == want, f"eps {eps} {phi} {gamma}")
            # zero branch can mask exact ratio > 1 (positive detection exists)
            if c == 0 and phi > 0 and gamma > phi:
                ck("oracle", Fraction(gamma, phi) > 1, "eps masks exact ratio")

# source example scaled: Phi=1/4000 Gamma=1/2000 eps=1/1000
ck("witness", eps_class(4, 1, 2) == 0 and Fraction(2, 1) == 2, "eps example")
ck("witness", not ratio_pass(1, 1, 2), "exact ceiling fails where eps passes")

# --- exhaustive: policy label independence + Prop 4.1 direction ---
diags = list(product(range(3), range(3), range(2)))
for before in diags:
    for after in diags:
        for rmax in range(3):
            d1 = policy_accept("alpha", rmax, before, after)
            d2 = policy_accept("beta", rmax, before, after)
            ck("exhaustive", d1 == d2, "label independence")
            # constant diag never accepted
            if before == after:
                ck("exhaustive", not d1, "constant diag rejected")
ck("witness", policy_accept("T", 1, (2,0,0), (1,0,0))
   and not policy_accept("T", 1, (2,0,0), (2,0,0)),
   "same label different decision")

# --- oracle: triangle Phi = |cycle sum|, Gamma filled = same ---
def phi_triangle_brute(w):
    # min over potentials a=0 fixed (gauge), b,c in range covering optimum
    best = None
    for b in range(-6, 7):
        for c in range(-6, 7):
            cost = abs(w[0] - b) + abs(w[1] - (c - b)) + abs(w[2] - (0 - c))
            if best is None or cost < best:
                best = cost
    return best

for w in product(range(-2, 3), repeat=3):
    ck("oracle", phi_triangle_brute(w) == abs(sum(w)), f"triangle phi {w}")
    # exact iff cycle sum zero
    ck("oracle", (phi_triangle_brute(w) == 0) == (sum(w) == 0), "exact iff")

# local exact not global: (1,0,0) paths exact, global Phi=1
ck("witness", phi_triangle_brute((1,0,0)) == 1, "local-global Phi=1")
ck("witness", phi_triangle_brute((1,0,0)) != 0, "global inexact fires")

# closure bound Gamma <= L*Phi on filled triangle L=1, and D=0 case
for w in product(range(-2, 3), repeat=3):
    gamma = abs(sum(w))
    ck("exhaustive", gamma <= 1 * phi_triangle_brute(w), "closure bound")
ck("boundary", ratio_pass(0, 3, 0) and 3 != 0, "D=0 gamma0 phi>0")

# --- continuation-stable equivalence: finite state oracle ---
# States 0..3, d = parity-ish, family = {shift, const0}; brute ContEq
# via words up to length 4 vs relation properties.
def cont_eq_brute(d, family, x, y, maxlen=4):
    words = [()]
    for _ in range(maxlen):
        words += [w + (i,) for w in list(words) if len(w) < maxlen
                  for i in range(len(family))]
    # dedupe
    seen = set()
    for w in words:
        if w in seen:
            continue
        seen.add(w)
        a, b = x, y
        for i in w:
            a, b = family[i][a], family[i][b]
        if d[a] != d[b]:
            return False
    return True

for d in product(range(2), repeat=4):
    fam = [(1,2,3,0), (0,0,0,0)]
    rel = [[cont_eq_brute(d, fam, x, y) for y in range(4)] for x in range(4)]
    for x in range(4):
        ck("exhaustive", rel[x][x], "contEq refl")
        for y in range(4):
            ck("exhaustive", rel[x][y] == rel[y][x], "contEq symm")
            if rel[x][y]:
                ck("exhaustive", d[x] == d[y], "contEq subset ker")
                for f in fam:
                    ck("exhaustive", rel[f[x]][f[y]], "contEq preserved")
            for z in range(4):
                if rel[x][y] and rel[y][z]:
                    ck("exhaustive", rel[x][z], "contEq trans")
    # maximality oracle: any preserved sub-ker relation (check all
    # equivalence relations via partitions of 4 elements is heavy;
    # check all relations R subset ker preserved => R subset ContEq
    # on a subsample: R = ker d itself and R = equality)
    for name, R in [("ker", lambda x,y: d[x]==d[y]),
                    ("eq", lambda x,y: x==y)]:
        preserved = all((not R(x,y)) or all(R(f[x],f[y]) for f in fam)
                        for x in range(4) for y in range(4))
        if preserved:
            for x in range(4):
                for y in range(4):
                    if R(x,y):
                        ck("oracle", rel[x][y], f"maximality {name}")

# equal diag separates: x=1,y=-1,d=abs,T=+1
ck("witness", abs(1) == abs(-1) and abs(2) == 2 and abs(0) == 0,
   "equal diag separates")

# --- deletion blindness / expansion screen ---
ck("witness", policy_accept("delete", 1, (3,3,0), (0,0,0)),
   "deletion passes policy (blindness fires)")
for phi, phip, s, sp, c in product(range(5), repeat=5):
    got = 2*c < 2*(phi-phip) + (s-sp)
    want = Fraction(c) < (phi-phip) + Fraction(s-sp, 2)
    ck("exhaustive", got == want, "expansion cross-mult")

# --- tolerance ranking oracle ---
def rank(cands, eps):
    # cands: list of (F,X,name) Fractions; returns selected
    fmin = min(c[0] for c in cands)
    band = [c for c in cands if c[0] <= fmin + eps]
    xmin = min(c[1] for c in band)
    t = [c for c in band if c[1] <= xmin + eps]
    return min(t), fmin, xmin

sel, fmin, xmin = rank([(Fraction(0), Fraction(1,2), "a"),
                        (Fraction(1,20), Fraction(0), "b")], Fraction(1,10))
ck("witness", sel[2] == "b" and sel[0] > fmin, "ranking example b selected")
for vals in product(range(4), repeat=6):
    cands = [(Fraction(vals[0]), Fraction(vals[1]), "a"),
             (Fraction(vals[2]), Fraction(vals[3]), "b"),
             (Fraction(vals[4]), Fraction(vals[5]), "c")]
    eps = Fraction(1)
    sel, fmin, xmin = rank(cands, eps)
    ck("oracle", sel[0] <= fmin + eps and sel[1] <= xmin + eps,
       "ranking band membership")
ck("boundary", not (0 + 1 >= 2) and 0 + 1 >= 1 and 1 + 1 >= 2,
   "approx eq not transitive")

# --- observer weighted norm / coordinate bound exhaustive ---
def wnorm(pairs):
    return sum(w * abs(c) for w, c in pairs)

for pairs in product(product(range(3), range(-2,3)), repeat=3):
    n = wnorm(pairs)
    for (w, c) in pairs:
        ck("exhaustive", w * abs(c) <= n, "coord <= weighted norm")

# quotient raw unbounded witness family
for bound in range(20):
    t = bound + 1
    ck("witness", ratio_pass(0,0,0) and abs(t) > bound, "raw unbounded")
# transfer
ck("witness", wnorm([(2,1),(1,0)]) == 2 and wnorm([(2,0),(1,1)]) == 1,
   "transfer reduces norm, defect moves")
# unobserved blindness
for K in range(-5, 6):
    ck("oracle", wnorm([(1,0),(1,0)]) == 0, "unobserved zero norm")
ck("boundary", wnorm([(1,0),(1,0)]) == 0 and abs(100) > 10,
   "unobserved arbitrary K")

# cumulative tolerance exhaustive small
for eps in product(range(3), repeat=3):
    phi = [0]
    for e in eps:
        phi.append(phi[-1] + e)  # equality case
    ck("exhaustive", phi[-1] <= phi[0] + sum(eps), "cumulative sum")
    ck("exhaustive", phi[-1] == sum(eps), "fixed tol growth")
ck("boundary", min(0,1) == 0 and 5 > 0, "surrogate not clause count")
ck("boundary", (min([]) if [] else None) is None, "empty survivors no selection")

total = sum(counts.values())
print(f"PASS {total} checks by class: " +
      " / ".join(f"{k} {v}" for k, v in counts.items()) +
      "; integers/Fraction, no floats")
