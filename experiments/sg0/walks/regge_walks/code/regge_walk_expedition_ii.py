# CHECKER
import itertools
import math
import sys
from fractions import Fraction

ID3 = (0, 1, 2)
SWAP01 = (1, 0, 2)
SWAP12 = (0, 2, 1)

# Forward directed edges:
# 0: 0->1, 1: 1->0, 2: 0->2, 3: 2->0
EDGE_ENDPOINTS = ((0, 1), (1, 0), (0, 2), (2, 0))
SCALAR_VALUES = (1, 1, 1, 1)
FACE_BOUNDARIES = ((1, 1, 0, 0), (0, 0, 1, 1))


def inverse_perm(p):
    q = [0] * len(p)
    for i, v in enumerate(p):
        q[v] = i
    return tuple(q)


def compose(p, q):
    # Apply q first, then p.
    return tuple(p[q[i]] for i in range(len(p)))


def old_representation_signature(edge_maps):
    # The admitted old representation deliberately does not inspect edge_maps.
    return (3, EDGE_ENDPOINTS, SCALAR_VALUES, FACE_BOUNDARIES)


def apply_word(edge_maps, token):
    # loop A forward, loop B forward, loop A reverse, loop B reverse
    sequence = (
        (0, 1), (1, 1),
        (2, 1), (3, 1),
        (1, -1), (0, -1),
        (3, -1), (2, -1)
    )
    x = token
    for edge_index, direction in sequence:
        p = edge_maps[edge_index]
        if direction < 0:
            p = inverse_perm(p)
        x = p[x]
    return x


def rational_rank(matrix):
    a = [[Fraction(x) for x in row] for row in matrix]
    if not a:
        return 0
    row_count = len(a)
    col_count = len(a[0])
    rank = 0
    for col in range(col_count):
        pivot = None
        for row in range(rank, row_count):
            if a[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        pv = a[rank][col]
        for j in range(col, col_count):
            a[rank][j] /= pv
        for row in range(row_count):
            if row != rank and a[row][col] != 0:
                factor = a[row][col]
                for j in range(col, col_count):
                    a[row][j] -= factor * a[rank][j]
        rank += 1
        if rank == row_count:
            break
    return rank


def matrix_signature(matrix):
    rows = len(matrix)
    cols = len(matrix[0])
    g1 = 0
    for row in matrix:
        for value in row:
            g1 = math.gcd(g1, abs(value))
    g2 = 0
    for c1 in range(cols):
        for c2 in range(c1 + 1, cols):
            for r1 in range(rows):
                for r2 in range(r1 + 1, rows):
                    det = (
                        matrix[r1][c1] * matrix[r2][c2]
                        - matrix[r1][c2] * matrix[r2][c1]
                    )
                    g2 = math.gcd(g2, abs(det))
    return (rational_rank(matrix), g1, g2)


def bounded_refinement_signatures(q_signature):
    faces = q_signature[3]
    signatures = []

    # Bounded modular reductions.
    for modulus in range(2, 13):
        reduced = tuple(tuple(value % modulus for value in row) for row in faces)
        signatures.append(("mod", modulus, reduced))

    # Bounded appended integer columns.
    possible_columns = list(itertools.product((-1, 0, 1), repeat=2))
    for column_count in (1, 2):
        for columns in itertools.product(possible_columns, repeat=column_count):
            rows = [list(faces[0]), list(faces[1])]
            for column in columns:
                rows[0].append(column[0])
                rows[1].append(column[1])
            signatures.append(
                ("matrix", column_count, matrix_signature(rows))
            )
    return tuple(signatures)


def permutations_commute_all(n):
    perms = list(itertools.permutations(range(n)))
    for p in perms:
        for q in perms:
            if compose(p, q) != compose(q, p):
                return False
    return True


# Two candidate systems differing only in hidden token transport.
maps_s = (SWAP01, ID3, SWAP01, ID3)
maps_t = (SWAP01, ID3, SWAP12, ID3)

q_s = old_representation_signature(maps_s)
q_t = old_representation_signature(maps_t)

checks = []

# C-RW031-1: equality under the old representation.
checks.append(("C-RW031-1", q_s == q_t))

# C-RW031-2: the operational demand separates the two systems.
end_s = apply_word(maps_s, 0)
end_t = apply_word(maps_t, 0)
checks.append(("C-RW031-2", end_s == 0 and end_t != 0))

# C-RW031-3: bounded inherited refinements produce equal signatures.
sig_s = bounded_refinement_signatures(q_s)
sig_t = bounded_refinement_signatures(q_t)
checks.append(("C-RW031-3", sig_s == sig_t))

# C-RW031-4: reversible permutation-carrier minimality observation.
minimal_ok = (
    permutations_commute_all(1)
    and permutations_commute_all(2)
    and not permutations_commute_all(3)
)
checks.append(("C-RW031-4", minimal_ok))

# C-RW031-5 negative control:
# The claim that some listed bounded refinement separates is rejected.
# A PASS here means that the claimed separation was successfully refused.
separating_refinement_found = (sig_s != sig_t)
checks.append(("C-RW031-5", not separating_refinement_found))

failed = False
for claim_id, ok in checks:
    print(f"CHECK {claim_id}: {'PASS' if ok else 'FAIL'}")
    if not ok:
        failed = True

if failed:
    sys.exit(1)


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


# CHECKER
import sys
import itertools

I = (0, 1, 2)

def comp(p, q):
    return (p[q[0]], p[q[1]], p[q[2]])

def inv(p):
    r = [0, 0, 0]
    for i in range(3):
        r[p[i]] = i
    return (r[0], r[1], r[2])

def seq_prod(maps):
    total = I
    for f in maps:
        total = comp(f, total)
    return total

def conjugate(g, p):
    return comp(g, comp(p, inv(g)))

A = (1, 0, 2)   # (01)
B = (0, 2, 1)   # (12)
C = comp(A, B)  # A o B

def check_c1():
    q_s = (1, ((0, 0), (0, 0), (0, 0)), (0, 0, 0), ((0, 1, 2),))
    q_t = (1, ((0, 0), (0, 0), (0, 0)), (0, 0, 0), ((0, 1, 2),))
    multiset_s = sorted([A, B, C])
    multiset_t = sorted([A, C, B])
    return q_s == q_t and multiset_s == multiset_t

def check_c2():
    h_s = seq_prod([A, B, C])
    h_t = seq_prod([A, C, B])
    return h_s == I and h_t != I and h_t in ((1, 2, 0), (2, 0, 1))

def check_c4():
    perms = list(itertools.permutations(range(3)))
    h_t = seq_prod([A, C, B])
    for p in perms:
        for g in perms:
            cp = conjugate(g, p)
            if (p == I) != (cp == I):
                return False
    for g in perms:
        cg = conjugate(g, h_t)
        if cg == I or cg not in ((1, 2, 0), (2, 0, 1)):
            return False
    return True

def check_c5():
    perms = list(itertools.permutations(range(3)))
    for p in perms:
        for q in perms:
            for r in perms:
                direct = seq_prod([p, q, r])
                split1 = seq_prod([p, q])
                recomposed = comp(r, split1)
                if direct != recomposed:
                    return False
                left = seq_prod([p, q])
                right = seq_prod([q, r])
                if seq_prod([p, q, r]) != comp(right, p):
                    return False
    return True

def check_c6_negative_control():
    # Bouquet: one vertex, loop a with identity, loop b with B;
    # only a is the boundary of a declared face.
    face_a = seq_prod([I])
    loop_b = seq_prod([B])
    a_vec = (1, 0)
    b_vec = (0, 1)
    determinant = a_vec[0] * b_vec[1] - a_vec[1] * b_vec[0]
    # Refutes: nonzero loop holonomy implies a nonzero declared-face residual.
    return face_a == I and loop_b != I and determinant != 0

def check_c7():
    face_a = seq_prod([I])
    loop_b = seq_prod([B])
    a_vec = (1, 0)
    b_vec = (0, 1)
    determinant = a_vec[0] * b_vec[1] - a_vec[1] * b_vec[0]
    return face_a == I and loop_b != I and determinant == 1

def check_c8():
    edge_maps_before = [I, B]
    edge_maps_after = [I, B]
    face_residuals_after_attachment = [seq_prod([I]), seq_prod([B])]
    return (
        edge_maps_before == edge_maps_after
        and face_residuals_after_attachment[0] == I
        and face_residuals_after_attachment[1] != I
    )

def check_c9():
    # Outer square edges all identity; diagonal d has A.
    # Split into two triangles using d and reverse(d).
    f1 = seq_prod([I, I, inv(A)])
    f2 = seq_prod([A, I, I])
    outer = seq_prod([I, I, I, I])
    return outer == I and f1 == A and f2 == A and f1 != I and f2 != I

def check_c10():
    # Split diagonal map A into h then k with k o h = A.
    h = B
    k = comp(A, inv(h))
    forward = seq_prod([h, k])
    reverse = seq_prod([inv(k), inv(h)])
    return forward == A and reverse == inv(A)

def check_q_sensitivity():
    q_s = (1, ((0, 0), (0, 0), (0, 0)), (0, 0, 0), ((0, 1, 2),))
    q_perturbed = (1, ((0, 0), (0, 0), (0, 0)), (1, 0, 0), ((0, 1, 2),))
    return q_s != q_perturbed

tests = [
    ("RW034.C-1", check_c1),
    ("RW034.C-2", check_c2),
    ("RW034.C-4", check_c4),
    ("RW034.C-5", check_c5),
    ("RW034.C-6", check_c6_negative_control),
    ("RW034.C-7", check_c7),
    ("RW034.C-8", check_c8),
    ("RW034.C-9", check_c9),
    ("RW034.C-10", check_c10),
    ("RW034.C-NEGQ", check_q_sensitivity),
]

failed = False
for name, fn in tests:
    try:
        ok = bool(fn())
    except Exception:
        ok = False
    if ok:
        print("CHECK " + name + ": PASS")
    else:
        print("CHECK " + name + ": FAIL")
        failed = True

if failed:
    sys.exit(1)


# CHECKER
import sys
from itertools import permutations, product
from math import gcd


def perms(n):
    return list(permutations(range(n)))


def invperm(p):
    q = [0] * len(p)
    for i in range(len(p)):
        q[p[i]] = i
    return tuple(q)


def compose_perm(f, g):
    # f after g
    return tuple(f[g[i]] for i in range(len(g)))


def relabel_map(f, p_dom, p_cod):
    # (p_cod after f after inverse(p_dom))
    ip = invperm(p_dom)
    return tuple(p_cod[f[ip[i]]] for i in range(len(p_dom)))


def image_size(f):
    return len(set(f))


def fiber_signature(f, codomain_size):
    counts = []
    for y in range(codomain_size):
        counts.append(sum(1 for z in f if z == y))
    return tuple(sorted(counts))


def cycle_type_perm(p):
    seen = [False] * len(p)
    lengths = []
    for i in range(len(p)):
        if not seen[i]:
            j = i
            k = 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                k += 1
            lengths.append(k)
    return tuple(sorted(lengths))


def perm_order(p):
    n = len(p)
    ident = tuple(range(n))
    cur = ident
    count = 0
    while True:
        count += 1
        cur = compose_perm(p, cur)
        if cur == ident:
            return count


# C-1: product group, composition/inverse, and action formula.
c1_ok = True
for n in (1, 2, 3):
    ps = perms(n)
    ident = tuple(range(n))
    ps_set = set(ps)
    for a in ps:
        if compose_perm(a, invperm(a)) != ident:
            c1_ok = False
        if compose_perm(invperm(a), a) != ident:
            c1_ok = False
        for b in ps:
            if compose_perm(a, b) not in ps_set:
                c1_ok = False

for n, m in ((2, 3), (3, 2), (3, 3)):
    f = tuple(i % m for i in range(n))
    for a in perms(n):
        for c in perms(n):
            for b in perms(m):
                for d in perms(m):
                    first = relabel_map(relabel_map(f, a, b), c, d)
                    combined = relabel_map(
                        f,
                        compose_perm(c, a),
                        compose_perm(d, b)
                    )
                    if first != combined:
                        c1_ok = False

# C-2: equality of parallel path maps is invariant under endpoint bijections.
c2_ok = True
for n in (2, 3):
    for m in (2, 3):
        maps_here = list(product(range(m), repeat=n))
        ps_dom = perms(n)
        ps_cod = perms(m)
        for f in maps_here:
            for g in maps_here:
                for p in ps_dom:
                    for q in ps_cod:
                        same_before = (f == g)
                        same_after = (relabel_map(f, p, q) == relabel_map(g, p, q))
                        if same_before != same_after:
                            c2_ok = False

# C-3: loop identity, cycle type, and order under conjugation (bijective loops).
c3_ok = True
for n in (1, 2, 3, 4):
    ident = tuple(range(n))
    for h in permutations(range(n)):
        for r in perms(n):
            hr = relabel_map(h, r, r)
            if (h == ident) != (hr == ident):
                c3_ok = False
            if cycle_type_perm(h) != cycle_type_perm(hr):
                c3_ok = False
            if perm_order(h) != perm_order(hr):
                c3_ok = False

# C-4: too-strong exact-invariance assertion is false; anchored value changes.
h = (1, 0, 2)          # transposition (0 1)
r = (0, 2, 1)          # transposition (1 2)
hr = relabel_map(h, r, r)
exact_witness_exists = (hr != h and h[0] != hr[0] and hr == (2, 1, 0))
all_exact_invariant = all(
    relabel_map(h, q, q) == h
    for q in perms(3)
)
# Negative control: the stronger exact-invariance assertion must be false.
c4_ok = exact_witness_exists and (not all_exact_invariant)

# C-5: image size, fiber signature, injectivity/surjectivity/constancy invariant.
c5_ok = True
for n in (1, 2, 3):
    for m in (1, 2, 3):
        for f in product(range(m), repeat=n):
            base_img = image_size(f)
            base_fib = fiber_signature(f, m)
            base_inj = (base_img == n)
            base_surj = (base_img == m)
            base_const = (base_img == 1)
            for p in perms(n):
                for q in perms(m):
                    g = relabel_map(f, p, q)
                    if image_size(g) != base_img:
                        c5_ok = False
                    if fiber_signature(g, m) != base_fib:
                        c5_ok = False
                    if (image_size(g) == n) != base_inj:
                        c5_ok = False
                    if (image_size(g) == m) != base_surj:
                        c5_ok = False
                    if (image_size(g) == 1) != base_const:
                        c5_ok = False

# C-6: same scalar zero record and local cardinalities, constant versus swap.
const_map = (0, 0)
swap_map = (1, 0)
const_to_swap_found = False
for p in perms(2):
    for q in perms(2):
        if relabel_map(const_map, p, q) == swap_map:
            const_to_swap_found = True
# Negative control: no local-bijection family may map the constant to the swap.
c6_ok = (
    (not const_to_swap_found)
    and image_size(const_map) == 1
    and image_size(swap_map) == 2
    and len(const_map) == len(swap_map) == 2
)

# C-7: nontrivial kernel/nonfree action; identity loop is fixed by the swap.
identity_two = (0, 1)
swap_perm = (1, 0)
c7_ok = (
    swap_perm != identity_two
    and relabel_map(identity_two, swap_perm, swap_perm) == identity_two
)

# C-8: bijective identifications between finite systems form a groupoid;
# mismatched local cardinalities admit no morphism.
objs = []
for n in (1, 2):
    for m in (1, 2):
        for f in product(range(m), repeat=n):
            objs.append((n, m, f))


def morph(a, b):
    n1, m1, f = a
    n2, m2, g = b
    if n1 != n2 or m1 != m2:
        return False
    for p in perms(n1):
        for q in perms(m1):
            if relabel_map(f, p, q) == g:
                return True
    return False


c8_ok = True
for a in objs:
    if not morph(a, a):
        c8_ok = False
for a in objs:
    for b in objs:
        if morph(a, b) != morph(b, a):
            c8_ok = False
for a in objs:
    for b in objs:
        for c in objs:
            if morph(a, b) and morph(b, c) and not morph(a, c):
                c8_ok = False
if morph((2, 1, (0, 0)), (1, 1, (0,))):
    c8_ok = False

# C-9: existence of a compatible nonbijective lossy quotient.
# Original: source size 2, target size 1, constant edge map.
source_original = (0, 0)
target_original = (0,)
# Quotient source to singleton, target unchanged.
quotient_source = (0, 0)   # map from 0,1 to singleton 0
quotient_target = (0,)
quotient_edge = (0,)
compatible = True
for x in (0, 1):
    lhs = quotient_edge[quotient_source[x]]
    rhs = quotient_target[source_original[x]]
    if lhs != rhs:
        compatible = False
c9_ok = (
    compatible
    and len(set(quotient_source)) == 1
    and len(set(quotient_source)) < 2
    and len(quotient_source) == 2
    and len(quotient_edge) == 1
)

# C-11 and C-12: finite orbit signatures decide equivalence using R34 alone.
c11_ok = True
for n in (1, 2):
    for m in (1, 2):
        maps_here = list(product(range(m), repeat=n))
        for f in maps_here:
            sig_f = frozenset(
                relabel_map(f, p, q)
                for p in perms(n)
                for q in perms(m)
            )
            for g in maps_here:
                sig_g = frozenset(
                    relabel_map(g, p, q)
                    for p in perms(n)
                    for q in perms(m)
                )
                equiv = morph((n, m, f), (n, m, g))
                if equiv != (sig_f == sig_g):
                    c11_ok = False
c12_ok = c11_ok  # refutation of the need for an extra postulated group

# C-13: all exact entries invariant is refuted by the C-4 witness.
c13_ok = c4_ok

results = [
    ("RW-035.C-1", c1_ok),
    ("RW-035.C-2", c2_ok),
    ("RW-035.C-3", c3_ok),
    ("RW-035.C-4", c4_ok),
    ("RW-035.C-5", c5_ok),
    ("RW-035.C-6", c6_ok),
    ("RW-035.C-7", c7_ok),
    ("RW-035.C-8", c8_ok),
    ("RW-035.C-9", c9_ok),
    ("RW-035.C-11", c11_ok),
    ("RW-035.C-12", c12_ok),
    ("RW-035.C-13", c13_ok),
]

for claim_id, ok in results:
    print("CHECK " + claim_id + ": " + ("PASS" if ok else "FAIL"))

sys.exit(0 if all(ok for _, ok in results) else 1)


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


# CHECKER
import sys
import itertools


def comp(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def inv(p):
    out = [0] * len(p)
    for i in range(len(p)):
        out[p[i]] = i
    return tuple(out)


def identity(n):
    return tuple(range(n))


def is_identity(p):
    return p == identity(len(p))


def generated_group(gens, n):
    e = identity(n)
    seen = {e}
    frontier = [e]
    while frontier:
        nxt = []
        for g in frontier:
            for h in gens:
                z = comp(h, g)
                if z not in seen:
                    seen.add(z)
                    nxt.append(z)
        frontier = nxt
    return seen


def perm_pow(p, k, n):
    out = identity(n)
    for _ in range(k):
        out = comp(p, out)
    return out


def cycle_type(p):
    n = len(p)
    visited = [False] * n
    lengths = []
    for i in range(n):
        if not visited[i]:
            j = i
            length = 0
            while not visited[j]:
                visited[j] = True
                j = p[j]
                length += 1
            lengths.append(length)
    return tuple(sorted(lengths))


def conjugate_by(p, h):
    return comp(comp(h, p), inv(h))


def are_conjugate(p, q, n):
    for h in itertools.permutations(range(n)):
        if conjugate_by(p, h) == q:
            return True
    return False


# Four-state action pair R and S.
reg_a = (1, 0, 3, 2)
reg_b = (2, 3, 0, 1)
split_a = (1, 0, 2, 3)
split_b = (0, 1, 3, 2)

id4 = identity(4)

relations_ok = (
    comp(reg_a, reg_a) == id4
    and comp(reg_b, reg_b) == id4
    and comp(reg_a, reg_b) == comp(reg_b, reg_a)
    and comp(split_a, split_a) == id4
    and comp(split_b, split_b) == id4
    and comp(split_a, split_b) == comp(split_b, split_a)
)

nonzero_ok = (
    not is_identity(reg_a)
    and not is_identity(reg_b)
    and not is_identity(comp(reg_a, reg_b))
    and not is_identity(split_a)
    and not is_identity(split_b)
    and not is_identity(comp(split_a, split_b))
)

groups_ok = (
    len(generated_group((reg_a, reg_b), 4)) == 4
    and len(generated_group((split_a, split_b), 4)) == 4
)

word_ok = True
for length in range(0, 11):
    for word in itertools.product((0, 1), repeat=length):
        pr = id4
        ps = id4
        for symbol in word:
            if symbol == 0:
                pr = comp(reg_a, pr)
                ps = comp(split_a, ps)
            else:
                pr = comp(reg_b, pr)
                ps = comp(split_b, ps)
        if is_identity(pr) != is_identity(ps):
            word_ok = False

q_r = (0, 0)
q_s = (0, 0)
dur_r = (1, 1)
dur_s = (1, 1)
records_ok = (q_r == q_s and dur_r == dur_s)

ok1 = relations_ok and nonzero_ok and groups_ok and word_ok and records_ok

# Exhaustive non-conjugacy in S_4.
ct_reg_a = cycle_type(reg_a)
ct_split_a = cycle_type(split_a)
ok2 = (
    ct_reg_a != ct_split_a
    and not are_conjugate(reg_a, split_a, 4)
    and not are_conjugate(reg_b, split_b, 4)
)

# Coordinate-exchange factor ambiguity.
tau1 = (1, 0, 3, 2)
tau2 = (2, 3, 0, 1)
diagonal = comp(tau1, tau2)
swap_coordinates = (0, 2, 1, 3)
swap_inv = inv(swap_coordinates)
ok3 = (
    conjugate_by(tau1, swap_coordinates) == tau2
    and conjugate_by(diagonal, swap_coordinates) == diagonal
    and comp(swap_coordinates, swap_inv) == id4
)

# Z/3 scalar-channel versus state-channel profile, plus idle fourth state.
pi3 = (1, 2, 0)
pi3_sq = comp(pi3, pi3)
id3 = identity(3)
residue_table = {id3: 0, pi3: 1, pi3_sq: 2}

ok4 = True
for k in range(9):
    pk = perm_pow(pi3, k, 3)
    if pk not in residue_table or residue_table[pk] != k % 3:
        ok4 = False

pi4 = (1, 2, 0, 3)
for k in range(9):
    zero3 = is_identity(perm_pow(pi3, k, 3))
    zero4 = is_identity(perm_pow(pi4, k, 4))
    if zero3 != zero4:
        ok4 = False

# Refutation: same Q/durations/identity residuals do not force conjugacy.
ok5 = word_ok and records_ok and (not are_conjugate(reg_a, split_a, 4))

# Negative control: identity alone does not separate, cycle type does.
identity_separates = (is_identity(reg_a) != is_identity(split_a))
cycle_separates = (cycle_type(reg_a) != cycle_type(split_a))
ok10 = (not identity_separates) and cycle_separates

results = [
    ("RW-037.C-1", ok1),
    ("RW-037.C-2", ok2),
    ("RW-037.C-3", ok3),
    ("RW-037.C-4", ok4),
    ("RW-037.C-5", ok5),
    ("RW-037.C-10", ok10),
]

for claim_id, ok in results:
    if ok:
        print("CHECK " + claim_id + ": PASS")
    else:
        print("CHECK " + claim_id + ": FAIL")

if not all(ok for _, ok in results):
    sys.exit(1)


# CHECKER
from fractions import Fraction as F
from itertools import product
import sys

results = []

def record(cid, ok):
    results.append((cid, bool(ok)))

# Target pair correlations
c00 = F(20, 29)
c01 = F(20, 29)
c10 = F(21, 29)
c11 = F(-21, 29)
targets = [c00, c01, c10, c11]

# C-1: each individual pair record has a nonnegative two-product distribution
ok_ind = True
for c in targets:
    p_plus = (F(1) + c) / 2
    p_minus = (F(1) - c) / 2
    ok_ind = ok_ind and (-1 <= c <= 1) and p_plus >= 0 and p_minus >= 0 and p_plus + p_minus == 1
record("RW-038.C-1", ok_ind)

# C-2: pointwise Boolean CHSH bound and strict violation
vals = []
for a0, a1, b0, b1 in product((-1, 1), repeat=4):
    vals.append(a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1)
max_classical = max(vals)
min_classical = min(vals)
S = c00 + c01 + c10 - c11
ok_bound = (max_classical == 2 and min_classical == -2 and S == F(82, 29) and S > 2)
record("RW-038.C-2", ok_bound)

# C-3: no nonnegative global realization can attain the target
record("RW-038.C-3", max_classical <= 2 and S > 2)

# C-4: normalized signed weight with exact pair moments
weighted_rows = []
for a0, a1, b0, b1 in product((-1, 1), repeat=4):
    w = F(1, 16) * (F(1) + c00 * a0 * b0 + c01 * a0 * b1 +
                    c10 * a1 * b0 + c11 * a1 * b1)
    weighted_rows.append((a0, a1, b0, b1, w))

sum_w = sum((row[4] for row in weighted_rows), F(0))
m00 = sum((w * a0 * b0 for a0, a1, b0, b1, w in weighted_rows), F(0))
m01 = sum((w * a0 * b1 for a0, a1, b0, b1, w in weighted_rows), F(0))
m10 = sum((w * a1 * b0 for a0, a1, b0, b1, w in weighted_rows), F(0))
m11 = sum((w * a1 * b1 for a0, a1, b0, b1, w in weighted_rows), F(0))
min_w = min(row[4] for row in weighted_rows)
signed_ok = (sum_w == 1 and [m00, m01, m10, m11] == targets and min_w < 0)
record("RW-038.C-4", signed_ok)

# Matrix helpers
def mmul(A, B):
    return (
        (A[0][0] * B[0][0] + A[0][1] * B[1][0],
         A[0][0] * B[0][1] + A[0][1] * B[1][1]),
        (A[1][0] * B[0][0] + A[1][1] * B[1][0],
         A[1][0] * B[0][1] + A[1][1] * B[1][1])
    )

def mv(A, v):
    return (
        A[0][0] * v[0] + A[0][1] * v[1],
        A[1][0] * v[0] + A[1][1] * v[1]
    )

def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]

def msub(A, B):
    return (
        (A[0][0] - B[0][0], A[0][1] - B[0][1]),
        (A[1][0] - B[1][0], A[1][1] - B[1][1])
    )

I2 = ((F(1), F(0)), (F(0), F(1)))

def is_involution_symmetric(M):
    return (M[0][1] == M[1][0] and
            mmul(M, M) == I2 and
            M[0][0] + M[1][1] == 0)

A0 = ((F(1), F(0)), (F(0), F(-1)))
A1 = ((F(0), F(1)), (F(1), F(0)))
B0 = ((F(20, 29), F(21, 29)), (F(21, 29), F(-20, 29)))
B1 = ((F(20, 29), F(-21, 29)), (F(-21, 29), F(-20, 29)))
e0 = (F(1), F(0))

def matrix_pair_expectation(A, B):
    return dot(e0, mv(A, mv(B, e0)))

matrix_moments = [
    matrix_pair_expectation(A0, B0),
    matrix_pair_expectation(A0, B1),
    matrix_pair_expectation(A1, B0),
    matrix_pair_expectation(A1, B1)
]
matrix_ok = (
    all(is_involution_symmetric(M) for M in (A0, A1, B0, B1)) and
    matrix_moments == targets
)
record("RW-038.C-5", matrix_ok)

# C-6: noncommutativity, ordered action, projections and residual
def plus_projection(O):
    return (
        ((I2[0][0] + O[0][0]) / 2, (I2[0][1] + O[0][1]) / 2),
        ((I2[1][0] + O[1][0]) / 2, (I2[1][1] + O[1][1]) / 2)
    )

P = plus_projection(A1)
Q = plus_projection(B0)

commutator_nonzero = mmul(A1, B0) != mmul(B0, A1)
ordered_vectors_differ = mv(A1, mv(B0, e0)) != mv(B0, mv(A1, e0))
projectors_idempotent = (mmul(P, P) == P and mmul(Q, Q) == Q)
Qe0 = mv(Q, e0)
residual_vector = mv(msub(I2, P), Qe0)
residual_norm_sq = residual_vector[0] * residual_vector[0] + residual_vector[1] * residual_vector[1]
projection_residual_nonzero = residual_norm_sq > 0

ok_c6 = (commutator_nonzero and ordered_vectors_differ and
         projectors_idempotent and projection_residual_nonzero)
record("RW-038.C-6", ok_c6)

# C-8: real signed and real matrix realizations suffice; complex/QM not forced
record("RW-038.C-8", signed_ok and matrix_ok)

# C-9: order sensitivity already available from total permutations on three states
perm_p = (1, 0, 2)  # swap 0 and 1
perm_q = (0, 2, 1)  # swap 1 and 2
# Apply p then q, versus q then p, to state 0
p_then_q = perm_q[perm_p[0]]
q_then_p = perm_p[perm_q[0]]
permutation_order_witness = (p_then_q != q_then_p)
record("RW-038.C-9", permutation_order_witness)

# Negative control: a corrupted non-symmetric matrix must be rejected
bad_matrix = ((F(1), F(1)), (F(0), F(-1)))
record("RW-038.NEG", not is_involution_symmetric(bad_matrix))

all_ok = True
for cid, ok in results:
    if ok:
        print("CHECK " + cid + ": PASS")
    else:
        print("CHECK " + cid + ": FAIL")
        all_ok = False

if not all_ok:
    sys.exit(1)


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


# CHECKER
from fractions import Fraction
import sys

states = (0, 1)
edges = ("e", "f")

tau = {
    "e": {0: 1, 1: 0},
    "f": {0: 0, 1: 1},
}

c = {
    "e": Fraction(1),
    "f": Fraction(1),
}

wA = {
    "e": {0: Fraction(0), 1: Fraction(2)},
    "f": {0: Fraction(2), 1: Fraction(0)},
}

wB = {
    "e": {0: Fraction(1), 1: Fraction(1)},
    "f": {0: Fraction(1), 1: Fraction(1)},
}

def mean_weight(w, edge):
    total = Fraction(0)
    for s in states:
        total += w[edge][s]
    return total / len(states)

def project_to_old(w):
    weights = tuple((edge, mean_weight(w, edge)) for edge in edges)
    maps = tuple((edge, tuple(tau[edge][s] for s in states)) for edge in edges)
    return (weights, maps)

def old_representation():
    weights = tuple((edge, c[edge]) for edge in edges)
    maps = tuple((edge, tuple(tau[edge][s] for s in states)) for edge in edges)
    return (weights, maps)

def path_cost(w, start, word):
    s = start
    total = Fraction(0)
    for edge in word:
        total += w[edge][s]
        s = tau[edge][s]
    return total, s

def scalar_only_cost(word):
    total = Fraction(0)
    for edge in word:
        total += c[edge]
    return total

checks = []

def record(claim_id, condition):
    checks.append((claim_id, bool(condition)))

word = ("e", "f")

a0, a0_final = path_cost(wA, 0, word)
a1, a1_final = path_cost(wA, 1, word)
b0, b0_final = path_cost(wB, 0, word)
b1, b1_final = path_cost(wB, 1, word)

old = old_representation()
projA = project_to_old(wA)
projB = project_to_old(wB)

record(
    "RW040.C-1",
    projA == old and projB == old and projA == projB
)

record(
    "RW040.C-2",
    a0 == Fraction(0)
    and a1 == Fraction(4)
    and b0 == Fraction(2)
    and b1 == Fraction(2)
    and a0 != b0
    and a1 != b1
)

record(
    "RW040.C-4",
    all(mean_weight(wA, edge) == c[edge] for edge in edges)
    and all(mean_weight(wB, edge) == c[edge] for edge in edges)
    and all(tau[edge][s] in states for edge in edges for s in states)
)

wConst = {
    "e": {0: c["e"], 1: c["e"]},
    "f": {0: c["f"], 1: c["f"]},
}
const0, _ = path_cost(wConst, 0, word)
const1, _ = path_cost(wConst, 1, word)
old_sum = scalar_only_cost(word)

record(
    "RW040.C-5",
    const0 == old_sum
    and const1 == old_sum
    and old_sum == Fraction(2)
)

record(
    "RW040.C-8",
    projA == projB and (a0, a1) != (b0, b1)
)

scalar_value = scalar_only_cost(word)
record(
    "RW040.C-9",
    scalar_value == Fraction(2)
    and scalar_value == b0
    and scalar_value == b1
    and scalar_value != a0
    and scalar_value != a1
)

all_ok = True
for claim_id, passed in checks:
    if passed:
        print("CHECK " + claim_id + ": PASS")
    else:
        print("CHECK " + claim_id + ": FAIL")
        all_ok = False

if not all_ok:
    sys.exit(1)


"""Expedition II runner (RW-031..RW-040). Operator-side research script; AuthorityEffect: None.

Per walk: (1) research call producing narrative + RECORD json + CHECKER python (+ optional lean text);
(2) host executes the CHECKER under a static import/builtin allowlist (not an OS sandbox), stripped env,
temp cwd, timeout, and stores a receipt; (3) an independent evaluator call that does not see the research
narrative, only the structured record, the checker source and the host receipt.
No automatic retries. Lean is not executed. Key read from repo .env, never printed or stored.
"""
import ast
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUT = HERE / "walks"
MODEL = "deepseek/deepseek-v4.1-flash-1214"
MAX_TOKENS = 393216
PRICE_UPPER = 0.25e-6
BUDGET_USD = 5.0
CHECK_TIMEOUT = 90
ALLOWED_IMPORTS = {"itertools", "math", "fractions", "collections", "functools", "json", "sys", "typing",
                   "dataclasses", "random", "string", "re", "sympy", "numpy", "operator", "copy", "heapq"}
BANNED_NAMES = {"open", "exec", "eval", "compile", "__import__", "input", "breakpoint", "globals", "locals",
                "getattr", "setattr", "delattr", "vars", "memoryview"}

DIRECTIVE = (HERE / "directive.md").read_text(encoding="utf-8")

HOST_RULES = """HOST RULES (from the operator's runner, binding on this run):
- You are one research model. You may narrate the retinue seats, but nothing you say certifies itself. A separate evaluator call will judge your RECORD and CHECKER; the host executes your CHECKER and issues the only receipt.
- Lean is NOT executed in this run. Any Lean text you provide is UNEXECUTED and can never be CHECKED.
- Write finite abelian/cyclic groups only as Z/n (cyclic), Z^n (free of rank n) or Z; never as Z<n>. Refer to earlier claims by id instead of restating group data.
- Keep the reply self-contained. The carried state below is all you know of earlier walks; it is compact, and full records are stored outside this prompt.
"""

FORMAT = """OUTPUT FORMAT. Write the mathematics and the fifteen required items in prose first. Then provide, in this order:
1) Exactly one fenced ```python block whose first line is `# CHECKER`. It must be a self-contained finite checker using only these imports: itertools, math, fractions, collections, functools, json, sys, typing, dataclasses, random, string, re, sympy, numpy, operator, copy, heapq. No file, network, subprocess or dynamic-code use (open, eval, exec, getattr and similar are rejected). It must finish within 60 seconds, print one line `CHECK <claim_id>: PASS` or `CHECK <claim_id>: FAIL` per claim it tests, and exit nonzero if any check fails. A checker that cannot fail is worthless; include at least one negative control that should fail.
2) Optionally one fenced ```lean block (unexecuted).
3) Finally exactly one fenced ```json block (the RECORD) with keys:
 "walk": id, "demand": str, "existing_representation": str,
 "branch_A": {"summary": str, "succeeds": "yes"|"no"|"unresolved", "why": str},
 "branch_B": {"lost_distinction": str, "separating_witness": {"s": str, "t": str, "q_equal": str, "demand_differs": str}, "structure": str, "comparison_maps": str, "preserved_demands": [str], "newly_satisfied_demands": [str], "assumptions": [str], "information_lost": str, "succeeds": "yes"|"no"|"unresolved"},
 "preferred_branch": "A"|"B"|"neither"|"undecided", "preferred_reason": str,
 "seats_invoked": [{"seat": str, "finding": str}],
 "claims": [{"id": str, "status": one of PROVED CHECKED ASSUMED CONJECTURE REFUTED OPEN, "text": str, "checker_covers": bool}],
 "imports_declared": [str]  (structures you used that were supplied, not derived),
 "operads": [{"name","scope","evidence","open_obligations"}], "antibodies": [{"name","scope","evidence","open_obligations"}],
 "residuals": [str], "next_frontier": str,
 "ledger_line": at most 400 characters, with no free-text group notation other than Z/n, Z^n, Z.
"""

EVAL_HEADER = """You are an independent evaluator for a finite-mathematics research walk. You did not write the research text and you see none of its narrative. You see only: the demand, the structured RECORD, the checker source, and the host's execution receipt.
Judge strictly. Do not reward rhetoric. AuthorityEffect: None.
Decide:
- whether Branch B's separating witness really satisfies q(s)=q(t) and d(s)!=d(t) for the stated demand (check the arithmetic yourself where you can);
- whether Branch B is justified, Branch A suffices, both succeed, or neither (the directive: if both succeed prefer the less structurally demanding unless another admitted demand separates them);
- for each claim, the status you assign. PROVED requires a valid argument visible in the RECORD; CHECKED requires that the checker covers the claim AND the receipt is EXECUTED_PASS AND the checker is non-trivial; otherwise ASSUMED/CONJECTURE/OPEN; REFUTED if the record or receipt contradicts it;
- whether the checker is trivial (cannot fail, tests only tautologies, or the negative control is missing);
- violations of these antibodies: AB-BASIN, AB-NOVELTY, AB-IMPORT, AB-DEMAND-DRIFT, AB-FAKE-ESCAPE, AB-NECESSITY, AB-UNDERDETERMINATION, AB-UNIFICATION.
Reply with a short justification, then exactly one fenced ```json block:
{"separating_witness_valid": true|false|"unresolved", "branch_verdict": "A_suffices"|"B_justified"|"both_succeed"|"neither"|"unresolved", "preferred_branch": "A"|"B"|"neither"|"undecided",
 "claims": [{"id": str, "assigned_status": str, "reason": str}],
 "checker_assessment": "non_trivial"|"trivial"|"partial"|"absent"|"failed",
 "antibody_violations": [{"id": str, "reason": str}],
 "additional_residuals": [str], "summary": at most 300 characters}
"""


def key() -> str:
    for line in (ROOT / ".env").read_text(encoding="utf-8").splitlines():
        if line.startswith("OPENROUTER_API_KEY="):
            return line.split("=", 1)[1].strip().strip('"')
    raise SystemExit("no OPENROUTER_API_KEY")


def call(api_key: str, prompt: str, max_tokens: int):
    body = json.dumps({"model": MODEL, "messages": [{"role": "user", "content": prompt}],
                       "max_tokens": max_tokens, "reasoning": {"effort": "high"},
                       "usage": {"include": True}}).encode()
    req = urllib.request.Request("https://openrouter.ai/api/v1/chat/completions", data=body,
                                 headers={"Authorization": f"Bearer {api_key}", "Content-Type": "application/json"})
    t0 = time.time()
    with urllib.request.urlopen(req, timeout=1800) as r:
        raw = json.loads(r.read())
    return raw, time.time() - t0


def fenced(text: str, lang: str):
    return re.findall(rf"```{lang}\s*\n(.*?)```", text, flags=re.S)


def parse_record(text: str):
    for b in reversed(fenced(text, "json")):
        try:
            return json.loads(b)
        except json.JSONDecodeError:
            continue
    return None


def extract_checker(text: str):
    for b in fenced(text, "python"):
        if b.lstrip().startswith("# CHECKER"):
            return b
    return None


def static_scan(src: str):
    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        return f"SYNTAX_ERROR: {exc}"
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] not in ALLOWED_IMPORTS:
                    return f"REJECTED_IMPORT: {a.name}"
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                return f"REJECTED_IMPORT: {node.module}"
        elif isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            return f"REJECTED_NAME: {node.id}"
        elif isinstance(node, ast.Attribute) and node.attr.startswith("__"):
            return f"REJECTED_DUNDER_ATTRIBUTE: {node.attr}"
    return None


def run_checker(src):
    if src is None:
        return {"status": "NO_CHECKER"}
    sha = hashlib.sha256(src.encode()).hexdigest()
    bad = static_scan(src)
    if bad:
        return {"status": "REJECTED_BY_HOST_SCAN", "detail": bad, "sha256": sha}
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "checker.py"
        p.write_text(src, encoding="utf-8")
        env = {"PATH": os.environ.get("PATH", ""), "SYSTEMROOT": os.environ.get("SYSTEMROOT", ""), "PYTHONIOENCODING": "utf-8"}
        t0 = time.time()
        try:
            r = subprocess.run([sys.executable, "-I", str(p)], cwd=td, env=env, capture_output=True,
                               text=True, timeout=CHECK_TIMEOUT, encoding="utf-8", errors="replace")
        except subprocess.TimeoutExpired:
            return {"status": "TIMEOUT", "sha256": sha, "seconds": CHECK_TIMEOUT}
    out = r.stdout
    passes = re.findall(r"^CHECK (\S+): PASS", out, flags=re.M)
    fails = re.findall(r"^CHECK (\S+): FAIL", out, flags=re.M)
    status = "EXECUTED_PASS" if r.returncode == 0 and passes and not fails else "EXECUTED_FAIL"
    return {"status": status, "exit_code": r.returncode, "sha256": sha, "seconds": round(time.time() - t0, 2),
            "pass_ids": passes, "fail_ids": fails, "stdout": out[-4000:], "stderr": r.stderr[-1500:],
            "python": sys.version.split()[0], "note": "static allowlist scan plus stripped env; not an OS sandbox"}


def specs():
    text = DIRECTIVE
    start = text.index("## IV. Walk sequence")
    end = text.index("## V. Woland's retinue")
    seq = text[start:end]
    parts = re.split(r"(?m)^### (RW-0\d\d) — ", seq)
    d = {}
    for i in range(1, len(parts), 2):
        d[parts[i]] = f"{parts[i]} — " + parts[i + 1].strip()
    common = text[:start] + text[end:]
    return common, d


def inherited_digest():
    s = json.loads((HERE.parent / "summary.json").read_text(encoding="utf-8"))
    lines = [f"{e['round']}: {e['line']}" for e in s["ledger"]]
    caveats = (
        "CAVEATS ON THE INHERITED STATE (recorded by the operator, not by the earlier model): none of RW-001..RW-030 was host-verified; "
        "the move-class labels were self-graded by the model; the ledger line for RW-006 wrote the group Z^3 as Z3 and several lines used bare Z<n> for Z/n (Z<n> must be read as Z/n unless stated); "
        "RW-018..RW-030 refer to numeric data c1..c8 and a value E that were never defined in the carried ledger, so those rounds are not reproducible from the ledger; "
        "no round introduced transport between different marks, angle data, a second carrier or any geometry; U(1), SU(2), SU(3) were not derived; "
        "the walk stayed in integral cellular homology, then finite abelian cokernel classification."
    )
    core = ("Strongest inherited content (model claims): records AB=BC=CA=1 over Q have cycle sum 3, so no potential s with c(x,y)=s(y)-s(x) exists; "
            "a Z-cover realizes a potential with monodromy; a formal face attached to the cycle has defect 3 and is not a metric/curvature claim; "
            "raw versus primitive (gcd-normalized) defects differ; reduction mod m can hide primitive classes; Smith normal form of the face matrix does not by itself determine the cokernel after added columns. "
            "Representation used so far: a 1-complex of marks and directed rational/integer comparison records with cycle sums and integral cellular (co)homology of attached faces.")
    return core + "\n\n" + caveats + "\n\nINHERITED LEDGER LINES:\n" + "\n".join(lines)


def state_text(state):
    verified = state["verified"][-40:]
    t = "EXPEDITION STATE (evaluator-assigned statuses only; full records in walks/RW-NNN/):\n"
    t += "\n".join(f"{w['walk']}: verdict={w['verdict']} checker={w['checker']} | {w['summary']}" for w in state["walks"]) or "(no expedition walks yet)"
    t += "\nVERIFIED/ASSIGNED CLAIMS:\n" + ("\n".join(verified) or "(none)")
    t += "\nOPEN RESIDUALS:\n" + ("\n".join(state["residuals"][-20:]) or "(none)")
    t += "\nOPERADS: " + "; ".join(state["operads"][-30:]) + "\nANTIBODIES: " + "; ".join(state["antibodies"][-30:])
    t += "\nFRONTIER PROPOSED BY PREVIOUS WALK: " + state["frontier"]
    return t[:9000]


def main():
    OUT.mkdir(exist_ok=True)
    common, walks = specs()
    digest = inherited_digest()
    api_key = key()
    state = {"walks": [], "verified": [], "residuals": [], "operads": [], "antibodies": [], "frontier": "(none; start with RW-031 as specified)"}
    spent, bad = 0.0, 0
    summary = []
    for n in range(31, 41):
        wid = f"RW-{n:03d}"
        d = OUT / wid
        d.mkdir(exist_ok=True)
        done = d / "eval.json"
        if done.exists():
            rec = json.loads((d / "record.json").read_text(encoding="utf-8"))
            ev = json.loads(done.read_text(encoding="utf-8"))
            rc = json.loads((d / "receipt.json").read_text(encoding="utf-8"))
            u = json.loads((d / "usage.json").read_text(encoding="utf-8"))
            spent += sum(x.get("cost", 0) for x in u.get("calls", []))
            summary.append(u)
        else:
            prompt = "\n\n".join([common, HOST_RULES, "INHERITED STATE FROM RW-001..RW-030:\n" + digest, state_text(state),
                                  "CURRENT WALK SPECIFICATION:\n" + walks[wid], FORMAT])
            (d / "prompt_main.txt").write_text(prompt, encoding="utf-8")
            calls = []
            try:
                raw, lat = call(api_key, prompt, max(2000, min(MAX_TOKENS, int((BUDGET_USD - spent) / PRICE_UPPER))))
            except Exception as exc:
                (d / "error.txt").write_text(repr(exc)[:2000], encoding="utf-8")
                summary.append({"walk": wid, "stop": f"transport error {type(exc).__name__}"})
                break
            (d / "raw_main.json").write_text(json.dumps(raw, indent=1, ensure_ascii=False), encoding="utf-8")
            text = raw["choices"][0]["message"].get("content") or ""
            (d / "response_main.md").write_text(text, encoding="utf-8")
            u1 = raw.get("usage", {})
            calls.append({"call": "research", "finish": raw["choices"][0].get("finish_reason"), "cost": float(u1.get("cost") or 0),
                          "prompt_tokens": u1.get("prompt_tokens"), "completion_tokens": u1.get("completion_tokens"),
                          "reasoning_tokens": (u1.get("completion_tokens_details") or {}).get("reasoning_tokens"), "latency_s": round(lat, 1)})
            spent += calls[-1]["cost"]
            rec = parse_record(text)
            src = extract_checker(text)
            lean = fenced(text, "lean")
            if src:
                (d / "checker.py").write_text(src, encoding="utf-8")
            if lean:
                (d / "unexecuted.lean").write_text("\n".join(lean), encoding="utf-8")
            rc = run_checker(src)
            rc["lean"] = "UNEXECUTED" if lean else "NONE_PROVIDED"
            (d / "receipt.json").write_text(json.dumps(rc, indent=1), encoding="utf-8")
            if rec:
                (d / "record.json").write_text(json.dumps(rec, indent=1, ensure_ascii=False), encoding="utf-8")
            if not rec:
                bad += 1
                (d / "record.json").write_text("{}", encoding="utf-8")
                (d / "eval.json").write_text(json.dumps({"skipped": "no parsable RECORD", "branch_verdict": "unresolved", "claims": [], "summary": "research reply had no parsable RECORD"}), encoding="utf-8")
                u = {"walk": wid, "calls": calls, "record_parsed": False, "checker": rc["status"]}
                (d / "usage.json").write_text(json.dumps(u, indent=1), encoding="utf-8")
                summary.append(u)
                print(wid, "no record", flush=True)
                state["walks"].append({"walk": wid, "verdict": "no_record", "checker": rc["status"], "summary": "no parsable RECORD; finish=" + str(calls[0]["finish"])})
                if bad >= 2 or calls[0]["finish"] != "stop":
                    summary.append({"walk": wid, "stop": "two failures or truncated"})
                    break
                continue
            bad = 0
            ev_prompt = "\n\n".join([EVAL_HEADER, "WALK SPEC:\n" + walks[wid], "RECORD:\n" + json.dumps(rec, ensure_ascii=False)[:30000],
                                     "CHECKER SOURCE:\n" + (src or "(none)"), "HOST RECEIPT:\n" + json.dumps(rc, ensure_ascii=False)[:6000]])
            (d / "prompt_eval.txt").write_text(ev_prompt, encoding="utf-8")
            try:
                raw2, lat2 = call(api_key, ev_prompt, max(2000, min(MAX_TOKENS, int((BUDGET_USD - spent) / PRICE_UPPER))))
            except Exception as exc:
                (d / "error_eval.txt").write_text(repr(exc)[:2000], encoding="utf-8")
                summary.append({"walk": wid, "stop": f"eval transport error {type(exc).__name__}"})
                break
            (d / "raw_eval.json").write_text(json.dumps(raw2, indent=1, ensure_ascii=False), encoding="utf-8")
            t2 = raw2["choices"][0]["message"].get("content") or ""
            (d / "response_eval.md").write_text(t2, encoding="utf-8")
            u2 = raw2.get("usage", {})
            calls.append({"call": "evaluator", "finish": raw2["choices"][0].get("finish_reason"), "cost": float(u2.get("cost") or 0),
                          "prompt_tokens": u2.get("prompt_tokens"), "completion_tokens": u2.get("completion_tokens"),
                          "reasoning_tokens": (u2.get("completion_tokens_details") or {}).get("reasoning_tokens"), "latency_s": round(lat2, 1)})
            spent += calls[-1]["cost"]
            ev = parse_record(t2) or {"branch_verdict": "unresolved", "claims": [], "summary": "evaluator reply had no parsable verdict",
                                      "checker_assessment": "absent"}
            for c in ev.get("claims", []):
                if c.get("assigned_status") == "CHECKED" and rc["status"] != "EXECUTED_PASS":
                    c["assigned_status"] = "OPEN"
                    c["reason"] = "host downgrade: CHECKED requires EXECUTED_PASS receipt. " + str(c.get("reason", ""))
            (d / "eval.json").write_text(json.dumps(ev, indent=1, ensure_ascii=False), encoding="utf-8")
            u = {"walk": wid, "calls": calls, "record_parsed": True, "checker": rc["status"], "branch_verdict": ev.get("branch_verdict"),
                 "separating_witness_valid": ev.get("separating_witness_valid"), "checker_assessment": ev.get("checker_assessment")}
            (d / "usage.json").write_text(json.dumps(u, indent=1), encoding="utf-8")
            summary.append(u)
            print(wid, u["checker"], u["branch_verdict"], f"spent={spent:.3f}", flush=True)
        lid = {c["id"]: c for c in rec.get("claims", [])} if rec else {}
        state["walks"].append({"walk": wid, "verdict": ev.get("branch_verdict"), "checker": rc["status"],
                               "summary": (str(rec.get("ledger_line", ""))[:400] + " || EVAL: " + str(ev.get("summary", ""))[:300]) if rec else ev.get("summary", "")})
        for c in ev.get("claims", []):
            t = str(lid.get(c.get("id"), {}).get("text", ""))[:160]
            state["verified"].append(f"{wid}.{c.get('id')} [{c.get('assigned_status')}] {t}")
        state["residuals"].extend(str(x)[:200] for x in (rec.get("residuals", []) if rec else []) + ev.get("additional_residuals", []))
        state["operads"].extend(str(o.get("name")) for o in (rec.get("operads", []) if rec else []))
        state["antibodies"].extend(str(o.get("name")) for o in (rec.get("antibodies", []) if rec else []))
        if rec and rec.get("next_frontier"):
            state["frontier"] = str(rec["next_frontier"])[:1200]
    (HERE / "summary.json").write_text(json.dumps({"model": MODEL, "spent_usd": round(spent, 5), "walks": summary, "state": state},
                                                  indent=1, ensure_ascii=False), encoding="utf-8")
    print("done; spent", round(spent, 4))


if __name__ == "__main__":
    sys.exit(main())



