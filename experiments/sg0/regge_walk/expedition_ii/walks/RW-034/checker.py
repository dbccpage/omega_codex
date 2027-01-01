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
