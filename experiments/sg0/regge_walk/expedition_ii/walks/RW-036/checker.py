# CHECKER
from fractions import Fraction as F
from itertools import product
import sys


def shortest(n, edges):
    d = [[None for _ in range(n)] for _ in range(n)]
    for i in range(n):
        d[i][i] = F(0)
    for u, v, w in edges:
        ww = F(w)
        if d[u][v] is None or ww < d[u][v]:
            d[u][v] = ww
    for k in range(n):
        for i in range(n):
            if d[i][k] is None:
                continue
            for j in range(n):
                if d[k][j] is None:
                    continue
                cand = d[i][k] + d[k][j]
                if d[i][j] is None or cand < d[i][j]:
                    d[i][j] = cand
    return d


def quasi_pseudo_ok(d):
    n = len(d)
    for i in range(n):
        if d[i][i] != F(0):
            return False
        for j in range(n):
            if d[i][j] is not None and d[i][j] < F(0):
                return False
    for i in range(n):
        for j in range(n):
            for k in range(n):
                rhs_finite = d[i][k] is not None and d[k][j] is not None
                if d[i][j] is None:
                    if rhs_finite:
                        return False
                else:
                    if rhs_finite and d[i][j] > d[i][k] + d[k][j]:
                        return False
    return True


def symmetric_ok(d):
    n = len(d)
    for i in range(n):
        for j in range(n):
            if d[i][j] != d[j][i]:
                return False
    return True


def strict_metric_ok(d):
    if not quasi_pseudo_ok(d):
        return False
    if not symmetric_ok(d):
        return False
    n = len(d)
    for i in range(n):
        for j in range(n):
            if i != j:
                if d[i][j] is None or d[i][j] <= F(0):
                    return False
    return True


results = []


def record(cid, ok):
    results.append((cid, bool(ok)))


# C-1: concrete route minimum beats a longer direct record
d1 = shortest(3, [(0, 1, 2), (1, 2, 3), (0, 2, 10)])
record(
    "RW-036.C-1",
    d1[0][1] == F(2)
    and d1[1][2] == F(3)
    and d1[0][2] == F(5)
    and quasi_pseudo_ok(d1)
)

# C-2: bounded exhaustive check of quasi-pseudometric closure
all_ok = True
count = 0
for vals in product([None, 0, 1, 2], repeat=2):
    es = []
    if vals[0] is not None:
        es.append((0, 1, vals[0]))
    if vals[1] is not None:
        es.append((1, 0, vals[1]))
    mm = shortest(2, es)
    count += 1
    if not quasi_pseudo_ok(mm):
        all_ok = False

pairs3 = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
for vals in product([None, 0, 1], repeat=6):
    es = []
    for idx in range(6):
        if vals[idx] is not None:
            u, v = pairs3[idx]
            es.append((u, v, vals[idx]))
    mm = shortest(3, es)
    count += 1
    if not quasi_pseudo_ok(mm):
        all_ok = False
record("RW-036.C-2", all_ok and count == 745)

# C-3: same one-way observation admits asymmetric and symmetric realizations
d_asym = [[F(0), F(2)], [F(3), F(0)]]
d_sym = [[F(0), F(2)], [F(2), F(0)]]
record(
    "RW-036.C-3",
    quasi_pseudo_ok(d_asym)
    and quasi_pseudo_ok(d_sym)
    and d_asym[0][1] == F(2)
    and d_sym[0][1] == F(2)
    and d_asym[0][1] != d_asym[1][0]
    and d_sym[0][1] == d_sym[1][0]
)

# C-4: same A-B and A-C observations admit zero B-C and positive B-C
d_zero = [
    [F(0), F(2), F(2)],
    [F(2), F(0), F(0)],
    [F(2), F(0), F(0)],
]
d_one = [
    [F(0), F(2), F(2)],
    [F(2), F(0), F(1)],
    [F(2), F(1), F(0)],
]
record(
    "RW-036.C-4",
    quasi_pseudo_ok(d_zero)
    and quasi_pseudo_ok(d_one)
    and not strict_metric_ok(d_zero)
    and strict_metric_ok(d_one)
    and d_zero[0][1] == F(2)
    and d_zero[0][2] == F(2)
    and d_one[0][1] == F(2)
    and d_one[0][2] == F(2)
)

# C-5: zero cycle gives route distance zero between distinct marks
d5 = shortest(2, [(0, 1, 0), (1, 0, 0)])
record(
    "RW-036.C-5",
    quasi_pseudo_ok(d5)
    and d5[0][1] == F(0)
    and d5[1][0] == F(0)
    and not strict_metric_ok(d5)
)

# C-6: comparison of direct path and composite path
d6 = shortest(3, [(0, 1, 3), (0, 2, 1), (2, 1, 1)])
direct = F(3)
composite = F(1) + F(1)
diff = direct - composite
record(
    "RW-036.C-6",
    d6[0][1] == composite
    and diff == F(1)
    and diff > F(0)
    and quasi_pseudo_ok(d6)
)

# C-7: subdivision preserves old-vertex route minima
old = shortest(3, [(0, 1, 2), (1, 2, 4), (0, 2, 7)])
new = shortest(4, [(0, 3, 1), (3, 1, 1), (1, 2, 4), (0, 2, 7)])
same = True
for i in [0, 1, 2]:
    for j in [0, 1, 2]:
        if old[i][j] != new[i][j]:
            same = False
record(
    "RW-036.C-7",
    same and quasi_pseudo_ok(old) and quasi_pseudo_ok(new)
)

# C-8: identical Q data with identity/swap state maps have same duration route minima
q_graph_a = [(0, 1, 0), (0, 1, 0)]
state_maps_a = ["id", "id"]
q_graph_b = [(0, 1, 0), (0, 1, 0)]
state_maps_b = ["id", "swap"]
da = shortest(2, q_graph_a)
db = shortest(2, q_graph_b)
record(
    "RW-036.C-8",
    state_maps_a != state_maps_b
    and da == db
    and quasi_pseudo_ok(da)
    and quasi_pseudo_ok(db)
)

# C-9: positive closed-sequence residual survives route minimization
cycle_edges = [(0, 1, 1), (1, 2, 1), (2, 0, 1)]
cycle_residual = F(1) + F(1) + F(1)
d9 = shortest(3, cycle_edges)
record(
    "RW-036.C-9",
    cycle_residual == F(3)
    and cycle_residual != F(0)
    and d9[0][0] == F(0)
    and quasi_pseudo_ok(d9)
)

# C-10 negative control: d(B,C)=5 must violate the triangle inequality
d_bad = [
    [F(0), F(2), F(2)],
    [F(2), F(0), F(5)],
    [F(2), F(5), F(0)],
]
d_negative = [[F(0), F(1)], [F(-1), F(0)]]
negative_control_passed = (
    not quasi_pseudo_ok(d_bad)
    and not quasi_pseudo_ok(d_negative)
)
record("RW-036.NEG-1", negative_control_passed)

failed = False
for cid, ok in results:
    if ok:
        print("CHECK " + cid + ": PASS")
    else:
        print("CHECK " + cid + ": FAIL")
        failed = True

if failed:
    sys.exit(1)
