# CHECKER
import sys
import itertools
import math

results = []

def emit(cid, ok):
    value = bool(ok)
    print("CHECK " + cid + ": " + ("PASS" if value else "FAIL"))
    results.append(value)

def compose(f, g):
    # f after g
    return tuple(f[g[i]] for i in range(len(g)))

def commutes(f, g):
    return compose(f, g) == compose(g, f)

def all_total_maps(n):
    return list(itertools.product(range(n), repeat=n))

def all_perms(n):
    return [tuple(p) for p in itertools.permutations(range(n))]

def q_signature(start, generators, scalar_values):
    return (
        start,
        tuple(sorted(generators)),
        sum(scalar_values),
        ()
    )

# C-RW032-1: equal declared Q signatures for AB and BA
sig_ab = q_signature(0, ["A", "B"], [1, 1])
sig_ba = q_signature(0, ["B", "A"], [1, 1])
emit("C-RW032-1", sig_ab == sig_ba)

# C-RW032-2: two-state noninvertible witness
A2 = (0, 0)       # constant 0
B2 = (1, 0)       # swap 0 and 1
end_ab = compose(B2, A2)[0]   # apply A then B
end_ba = compose(A2, B2)[0]   # apply B then A
emit("C-RW032-2",
     (A2 != B2) and (not commutes(A2, B2)) and (end_ab == 1) and (end_ba == 0))

# C-RW032-3: minimal total-map carrier size is 2
exists_bad_0_or_1 = False
for n in (0, 1):
    maps = all_total_maps(n)
    for f, g in itertools.product(maps, repeat=2):
        if not commutes(f, g):
            exists_bad_0_or_1 = True

maps2 = all_total_maps(2)
exists_bad_2 = any(not commutes(f, g)
                   for f, g in itertools.product(maps2, repeat=2))
emit("C-RW032-3", (not exists_bad_0_or_1) and exists_bad_2)

# C-RW032-4: reversible minimum is 3
rev_bad_below_3 = False
for n in (0, 1, 2):
    perms = all_perms(n)
    for f, g in itertools.product(perms, repeat=2):
        if not commutes(f, g):
            rev_bad_below_3 = True

A3 = (1, 0, 2)   # swap 0 and 1
B3 = (0, 2, 1)   # swap 1 and 2
rev_end_ab = compose(B3, A3)[0]
rev_end_ba = compose(A3, B3)[0]
rev_sig_ab = q_signature(0, ["A", "B"], [1, 1])
rev_sig_ba = q_signature(0, ["B", "A"], [1, 1])
emit("C-RW032-4",
     (not rev_bad_below_3) and
     (not commutes(A3, B3)) and
     (rev_end_ab == 2) and
     (rev_end_ba == 1) and
     (rev_sig_ab == rev_sig_ba))

# C-RW032-5: refutes necessity of group/invertible maps
noninvertible_A2 = len(set(A2)) < len(A2)
emit("C-RW032-5",
     noninvertible_A2 and (not commutes(A2, B2)))

# C-RW032-7: bounded scalar residue and elementary gcd-minor sweep
def gcd_list(values):
    g = 0
    for v in values:
        g = math.gcd(g, abs(v))
    return g

sweep_ok = True
for m in range(2, 13):
    for va in range(-4, 5):
        for vb in range(-4, 5):
            if (va + vb) % m != (vb + va) % m:
                sweep_ok = False
            if gcd_list([m, va, vb]) != gcd_list([m, vb, va]):
                sweep_ok = False
            if tuple(sorted([m, va, vb])) != tuple(sorted([m, vb, va])):
                sweep_ok = False
emit("C-RW032-7", sweep_ok)

# C-RW032-10: negative control.
# A noncommuting pair on a one-point carrier must not exist.
maps1 = all_total_maps(1)
exists_bad_1 = any(not commutes(f, g)
                   for f, g in itertools.product(maps1, repeat=2))
emit("C-RW032-10", not exists_bad_1)

if not all(results):
    sys.exit(1)
sys.exit(0)
