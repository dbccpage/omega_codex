# CHECKER
import sys
from fractions import Fraction


def consistent(n, edges):
    mat = []
    for (u, v, w) in edges:
        row = [Fraction(0) for _ in range(n + 1)]
        row[u] -= 1
        row[v] += 1
        row[n] += Fraction(w)
        mat.append(row)

    r = 0
    for c in range(n):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        p = mat[r][c]
        mat[r] = [x / p for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                mat[i] = [
                    mat[i][j] - fac * mat[r][j]
                    for j in range(n + 1)
                ]
        r += 1
        if r == len(mat):
            break

    for row in mat:
        if all(row[j] == 0 for j in range(n)) and row[n] != 0:
            return False
    return True


def maps_equal_on_states(maps, states):
    return all(
        maps[0][x] == maps[1][x]
        for x in states
    )


results = []


def report(claim, ok):
    results.append(bool(ok))
    print("CHECK " + claim + ": " + ("PASS" if ok else "FAIL"))


# C-RW033-1: Q-parallel-edge graph has equal scalar sums and is globally calibratable.
q_edges = [(0, 1, 0), (0, 1, 0)]
ok1 = (
    consistent(2, q_edges)
    and q_edges[0][2] == q_edges[1][2] == 0
)
report("C-RW033-1", ok1)

# C-RW033-2: same Q supports identity/identity and identity/swap with different path action.
maps_s = ([0, 1], [0, 1])
maps_t = ([0, 1], [1, 0])
ok2 = (
    maps_equal_on_states(maps_s, (0, 1))
    and not maps_equal_on_states(maps_t, (0, 1))
)
report("C-RW033-2", ok2)

# C-RW033-4: endpoint agreement coexists with a path-dependent comparison elsewhere.
endpoint_edges = [
    (0, 1, 1),  # A -> B
    (0, 2, 1),  # A -> C
    (2, 1, 0),  # C -> B
    (1, 2, 2),  # B -> C
]
direct_ab = endpoint_edges[0][2]
path_ab_via_c = endpoint_edges[1][2] + endpoint_edges[2][2]
direct_bc = endpoint_edges[3][2]
long_bc = endpoint_edges[3][2] + endpoint_edges[2][2] + endpoint_edges[3][2]
ok4 = (
    direct_ab == path_ab_via_c
    and direct_bc != long_bc
)
report("C-RW033-4", ok4)

# C-RW033-5: directed path agreement but no global scalar calibration.
alt_edges = [
    (0, 2, 0),
    (0, 3, 0),
    (1, 2, 0),
    (1, 3, 1),
]
outgoing = {}
for u, v, w in alt_edges:
    outgoing.setdefault(u, []).append(v)
no_parallel = all(len(vs) == len(set(vs)) for vs in outgoing.values())
sinks_have_no_exit = all(v not in outgoing for v in (2, 3))
ok5 = (
    not consistent(4, alt_edges)
    and no_parallel
    and sinks_have_no_exit
)
report("C-RW033-5", ok5)

# C-RW033-6: full alternating cycle fails, but every three-edge deletion calibrates.
all_deletions_calibrate = True
for i in range(len(alt_edges)):
    reduced = [
        e for j, e in enumerate(alt_edges)
        if j != i
    ]
    if not consistent(4, reduced):
        all_deletions_calibrate = False
ok6 = all_deletions_calibrate and not consistent(4, alt_edges)
report("C-RW033-6", ok6)

# C-RW033-7: positive calibrated triangle has equal path sums.
tri_edges = [
    (0, 1, 1),
    (1, 2, 1),
    (0, 2, 2),
]
ok7 = (
    consistent(3, tri_edges)
    and tri_edges[2][2] == tri_edges[0][2] + tri_edges[1][2]
)
report("C-RW033-7", ok7)

# C-RW033-9 negative control: the alternating four-cycle must NOT calibrate.
report("C-RW033-9", not consistent(4, alt_edges))

# C-RW033-10 negative control: the identity/swap assignment must NOT have equal path maps.
report("C-RW033-10", not maps_equal_on_states(maps_t, (0, 1)))

if not all(results):
    sys.exit(1)
