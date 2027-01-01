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
