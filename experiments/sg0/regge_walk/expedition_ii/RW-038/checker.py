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
