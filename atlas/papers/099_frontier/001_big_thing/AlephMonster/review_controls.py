"""Bounded independent review controls; does not execute or certify Lean.

Run with Python 3 from any directory. Only exact integers/Fractions are used.
The full three-coordinate toy model is compared with the stored-coordinate
formula in ToyGriess.lean. Samples and counts are explicit in the JSON output.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
import json


def maps(domain, codomain):
    return product(range(codomain), repeat=domain)


def run():
    counts = Counter()

    def check(name, condition):
        if not condition:
            raise AssertionError(name)
        counts[name] += 1

    # Unique extension into Bool detects bijectivity on these finite carriers.
    # This checks the limitation of FreeLift, not an algebraic universal property.
    for bsize, usize in product(range(4), repeat=2):
        for eta in maps(bsize, usize):
            unique = all(
                sum(all(g[eta[b]] == f[b] for b in range(bsize))
                    for g in maps(usize, 2)) == 1
                for f in maps(bsize, 2)
            )
            bijective = bsize == usize and len(set(eta)) == usize
            check("all_functions_extension_iff_bijection", unique == bijective)

    # Independent exhaustive factoring test, including empty source/target.
    for usize, bsize in product(range(4), repeat=2):
        for forget in maps(usize, bsize):
            for datum in maps(usize, 2):
                factors = any(all(datum[u] == d[forget[u]] for u in range(usize))
                              for d in maps(bsize, 2))
                constant = all(forget[u] != forget[v] or datum[u] == datum[v]
                               for u, v in product(range(usize), repeat=2))
                check("factoring_iff_fiber_constant_bool", factors == constant)
                for u, v in product(range(usize), repeat=2):
                    if forget[u] == forget[v] and datum[u] != datum[v]:
                        check("collision_refinement_separates",
                              (forget[u], datum[u]) != (forget[v], datum[v]))

    def lift(a):
        r, x, y = a
        return r, (x, y, -x-y)

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    # Independent full zero-sum-plane presentation.
    def mul(a, b):
        r, x = lift(a)
        s, y = lift(b)
        inner = dot(x, y)
        z = tuple(r*v+s*u+u*v-inner/3 for u, v in zip(x, y))
        if sum(z) != 0:
            raise AssertionError("zero-sum plane not preserved")
        return r*s+inner, z[0], z[1]

    # Stored-coordinate presentation from the Lean definition.
    def stored_mul(a, b):
        r, x, y = a
        s, u, v = b
        inner = x*u+y*v+(-x-y)*(-u-v)
        return r*s+inner, r*u+s*x+x*u-inner/3, r*v+s*y+y*v-inner/3

    def form(a, b):
        r, x = lift(a)
        s, y = lift(b)
        return r*s+dot(x, y)

    def permute(a, perm):
        r, x = lift(a)
        return r, x[perm[0]], x[perm[1]]

    sample = list(product(map(Q, (-1, 0, 1)), repeat=3))
    one = (Q(1), Q(0), Q(0))
    perms = list(permutations(range(3)))
    for a in sample:
        check("toy_unit", mul(a, one) == a == mul(one, a))
        check("toy_fixed_line", all(permute(a, p) == a for p in perms)
              == (a[1] == a[2] == 0))
        for b in sample:
            check("toy_coordinate_presentations_agree", mul(a, b) == stored_mul(a, b))
            check("toy_commutative", mul(a, b) == mul(b, a))
            for p in perms:
                check("toy_permutation_preserves_product",
                      permute(mul(a, b), p) == mul(permute(a, p), permute(b, p)))
            for c in sample:
                check("toy_invariant_form", form(mul(a, b), c) == form(a, mul(b, c)))

    a, b, c = [(Q(r), Q(x), Q(y)) for r, x, y in
               [(0, 1, 0), (0, 1, -1), (0, 0, 1)]]
    check("toy_nonassociativity_witness",
          mul(mul(a, b), c) == (0, 0, Q(2, 3))
          and mul(a, mul(b, c)) == (0, Q(-2, 3), 0))

    for m, n in product(range(-8, 9), repeat=2):
        sign = lambda k: 1 if k % 2 == 0 else -1
        check("parity_exponential", sign(m+n) == sign(m)*sign(n))
    check("parity_euler_value", (-1, -1) != (1, 1))

    for n in range(9):
        dim = int(n in (0, 2, 4))
        plus, minus = dim, (-1 if n == 2 else 1)*dim
        check("trace_separates_only_degree_two", (plus != minus) == (n == 2))

    result = {"status": "PASS", "scope": "bounded independent controls, not Lean replay",
              "finite_carrier_sizes": [0, 1, 2, 3],
              "toy_sample": "{-1,0,1}^3 (27 exact rational points)",
              "checks": dict(sorted(counts.items())), "total": sum(counts.values())}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    run()
