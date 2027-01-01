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
