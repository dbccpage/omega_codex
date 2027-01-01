# CHECKER
import sys
import itertools
from fractions import Fraction

failures = []

def report(cid, ok):
    if ok:
        print("CHECK " + cid + ": PASS")
    else:
        print("CHECK " + cid + ": FAIL")
        failures.append(cid)

def compose_perm(p, q):
    # apply p first, then q
    return tuple(q[p[i]] for i in range(len(p)))

def perm_product(gens, n):
    r = tuple(range(n))
    for g in gens:
        r = compose_perm(r, g)
    return r

# RW-039.C-3: scalar-only separator
p = (1, 0, 2)
q = (0, 2, 1)
seq_ab = [p, q]
seq_ba = [q, p]
scalar_ab = sum([1, 1])
scalar_ba = sum([1, 1])
multiset_equal = sorted([1, 1]) == sorted([1, 1])
perm_ab = perm_product(seq_ab, 3)
perm_ba = perm_product(seq_ba, 3)
token_0_ab = perm_ab[0]
token_0_ba = perm_ba[0]
report(
    "RW-039.C-3",
    scalar_ab == 2 and scalar_ba == 2 and multiset_equal
    and perm_ab != perm_ba and token_0_ab != token_0_ba
)

# RW-039.C-4: concrete tagged product carries scalar, duration and permutation
edge_a = (Fraction(1), Fraction(2), p)
edge_b = (Fraction(1), Fraction(3), q)

def project_path(path, nstates):
    scalar_total = sum((e[0] for e in path), Fraction(0))
    duration_total = sum((e[1] for e in path), Fraction(0))
    perm = tuple(range(nstates))
    for e in path:
        perm = compose_perm(perm, e[2])
    return (scalar_total, duration_total, perm)

prod_s = project_path([edge_a, edge_b], 3)
prod_t = project_path([edge_b, edge_a], 3)
edge_c = (Fraction(-1), Fraction(1), (0, 1, 2))
joined = [edge_a, edge_b] + [edge_c]
joined_proj = project_path(joined, 3)
expected_scalar = prod_s[0] + edge_c[0]
expected_duration = prod_s[1] + edge_c[1]
expected_perm = compose_perm(prod_s[2], edge_c[2])
report(
    "RW-039.C-4",
    prod_s[0] == prod_t[0] == Fraction(2)
    and prod_s[2] != prod_t[2]
    and joined_proj == (expected_scalar, expected_duration, expected_perm)
    and prod_s[1] == Fraction(5)
)

# RW-039.C-5: duration route minimum
INF = Fraction(10 ** 6)
dist = [
    [Fraction(0), Fraction(2), Fraction(10)],
    [INF, Fraction(0), Fraction(3)],
    [INF, INF, Fraction(0)],
]
for k in range(3):
    for i in range(3):
        for j in range(3):
            cand = dist[i][k] + dist[k][j]
            if cand < dist[i][j]:
                dist[i][j] = cand
report(
    "RW-039.C-5",
    dist[0][2] == Fraction(5)
    and Fraction(2) + Fraction(3) == Fraction(5)
    and Fraction(5) < Fraction(10)
)

# RW-039.C-6 and NEG-1: contextual arithmetic and signed Fourier weights
c00 = Fraction(20, 29)
c01 = Fraction(20, 29)
c10 = Fraction(21, 29)
c11 = Fraction(-21, 29)
chsh = c00 + c01 + c10 - c11

weighted = []
for a0, a1, b0, b1 in itertools.product((1, -1), repeat=4):
    w = Fraction(1, 16) * (
        Fraction(1)
        + c00 * a0 * b0
        + c01 * a0 * b1
        + c10 * a1 * b0
        + c11 * a1 * b1
    )
    weighted.append((w, a0, a1, b0, b1))

sum_w = sum((item[0] for item in weighted), Fraction(0))
mom00 = sum((item[0] * item[1] * item[3] for item in weighted), Fraction(0))
mom01 = sum((item[0] * item[1] * item[4] for item in weighted), Fraction(0))
mom10 = sum((item[0] * item[2] * item[3] for item in weighted), Fraction(0))
mom11 = sum((item[0] * item[2] * item[4] for item in weighted), Fraction(0))
minimum_weight = min(item[0] for item in weighted)
assignment_bound_ok = all(
    (a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1) <= 2
    for a0, a1, b0, b1 in itertools.product((1, -1), repeat=4)
)

report(
    "RW-039.C-6",
    chsh == Fraction(82, 29)
    and chsh > Fraction(2)
    and sum_w == Fraction(1)
    and mom00 == c00
    and mom01 == c01
    and mom10 == c10
    and mom11 == c11
    and minimum_weight < 0
    and assignment_bound_ok
)

def is_nonnegative_global_distribution(entries):
    return all(item[0] >= 0 for item in entries)

# Negative control: this predicate must reject the signed weights.
report(
    "RW-039.NEG-1",
    not is_nonnegative_global_distribution(weighted)
    and Fraction(82, 29) > Fraction(2)
)

# Total action-preserving maps and non-invertibility
swap = (1, 0)
trivial_one = (0,)
trivial_two = (0, 1)

def preserves_action(h, source_action, target_action):
    for x in range(len(source_action)):
        if h[source_action[x]] != target_action[h[x]]:
            return False
    return True

h_const = (0, 0)  # two states to one state
preserves_const = preserves_action(h_const, swap, trivial_one)

inverse_exists = False
for image in (0, 1):
    g = (image,)  # one state to two states
    left_inverse_ok = all(g[h_const[x]] == x for x in range(2))
    right_inverse_ok = (h_const[g[0]] == 0)
    if left_inverse_ok and right_inverse_ok:
        inverse_exists = True

identity_two = (0, 1)
trivial_map_count = 0
for f0, f1 in itertools.product((0, 1), repeat=2):
    f = (f0, f1)
    if preserves_action(f, identity_two, identity_two):
        trivial_map_count += 1

report(
    "RW-039.C-8",
    preserves_const and (not inverse_exists) and trivial_map_count == 4
)

# Same witness rejects universal invertibility / groupoid claim
report(
    "RW-039.C-11",
    preserves_const and not inverse_exists
)

# RW-039.C-10: unrestricted nonempty partial maps can compose to empty support
partial_p = {0: 1, 1: 1}
partial_q = {0: 0}
partial_comp = {}
for x in partial_p:
    y = partial_p[x]
    if y in partial_q:
        partial_comp[x] = partial_q[y]
report(
    "RW-039.C-10",
    len(partial_p) > 0
    and len(partial_q) > 0
    and len(partial_comp) == 0
)

if failures:
    sys.exit(1)
