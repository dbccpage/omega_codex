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
