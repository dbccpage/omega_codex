#!/usr/bin/env python3
"""Exact finite controls for BOLSHAYA SHTUKA (Lift. Forget.).

AuthorityEffect: None.  Exact integers and Fractions only; no floating
point occurs anywhere in this file's checks (no decimal literals, no
math.pi, no exp evaluation).  Analytic facts (exp(i*pi) = -1, the j
coefficients, the Monster/VOA identifications) enter only as labelled
SUPPLIED values and are never recomputed here.

Evidence classes (counted in the final summary):
  finite-exhaustive   -- every case in an explicitly bounded finite
                         domain was enumerated and checked exactly.
  sampled-with-fence  -- checked on a stated finite grid/sample; the
                         fence (what the sample does NOT prove) is
                         printed with the control.
  arithmetic-sanity   -- recomputation of a stated numeric identity;
                         verifies no construction behind the numbers.
  supplied-external   -- a supplied value used as an input, labelled;
                         not computed here.

Grid: VALUES = (-2, -1, -1/2, 0, 1/2, 1, 2) as Fractions; algebra
elements are pairs (a, b) over VALUES (49 elements).  Associativity /
distributivity are checked on all 49^3 triples of that grid: exhaustive
over the grid, sampled-with-fence as a statement about all of Q^2
(the polynomial identities in fact hold over Q by expansion; the grid
check is the executable witness, not a substitute for that expansion).

Every checker is also exercised on a deliberately broken input in the
mutation section, so a checker that cannot fire cannot pass silently.
"""

import sys
from fractions import Fraction
from itertools import product

F = Fraction
VALUES = (F(-2), F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(2))
ELEMENTS = tuple((a, b) for a in VALUES for b in VALUES)
ZERO = (F(0), F(0))
ONE = (F(1), F(0))

RESULTS = []  # (control_id, evidence_class, ok)


def control(cid, eclass, name, scope, ok, detail=""):
    RESULTS.append((cid, eclass, bool(ok)))
    status = "PASS" if ok else "FAIL"
    line = "[%s] %s (%s) %s | scope: %s" % (status, cid, eclass, name, scope)
    if detail:
        line += " | " + detail
    print(line)
    return ok


# ---------------------------------------------------------------- algebras
def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def scalar_mul(s, x):
    return (s * x[0], s * x[1])


def mul_nil(x, y):
    """Dual numbers Q[e]/(e^2): (a,b)(c,d) = (ac, ad+bc). e=(0,1) nilpotent."""
    a, b = x
    c, d = y
    return (a * c, a * d + b * c)


def mul_split(x, y):
    """(a,b)(c,d) = (ac, ad+bc+bd); isomorphic to Q x Q via (a,b)->(a,a+b).
    e=(0,1) is idempotent: e^2 = e."""
    a, b = x
    c, d = y
    return (a * c, a * d + b * c + b * d)


def mul_broken(x, y):
    """Deliberately broken bilinear product (bc term dropped) for mutation
    testing: (a,b)(c,d) = (ac+bd, ad).  Not associative, no two-sided unit."""
    a, b = x
    c, d = y
    return (a * c + b * d, a * d)


ALGEBRAS = (("A_nil", mul_nil), ("A_split", mul_split))


def check_commutative(mul, elems):
    bad = [(x, y) for x in elems for y in elems if mul(x, y) != mul(y, x)]
    return bad


def check_associative(mul, elems):
    bad = []
    for x, y, z in product(elems, repeat=3):
        if mul(mul(x, y), z) != mul(x, mul(y, z)):
            bad.append((x, y, z))
            if len(bad) >= 3:
                break
    return bad


def check_unit(mul, elems, unit=ONE):
    return [x for x in elems
            if mul(unit, x) != x or mul(x, unit) != x]


def check_distributive(mul, elems):
    bad = []
    for x, y, z in product(elems, repeat=3):
        if mul(add(x, y), z) != add(mul(x, z), mul(y, z)):
            bad.append((x, y, z))
            if len(bad) >= 3:
                break
    return bad


def rational_roots_monic_quadratic(p, q):
    """All rational roots of t^2 + p t + q = 0, p,q integers, exactly.
    Rational root theorem: any rational root of a monic integer polynomial
    is an integer dividing q (q=0 handled separately).  Finite enumeration."""
    roots = []
    if q == 0:
        cand = {0, -p}
    else:
        cand = set()
        for d in range(1, abs(q) + 1):
            if q % d == 0:
                cand.add(d)
                cand.add(-d)
    for t in sorted(cand):
        if t * t + p * t + q == 0:
            roots.append(F(t))
    return roots


def section1_rival_algebras():
    print("\n== 1. Rival unital commutative algebras on Q^2 ==")
    print("grid VALUES =", [str(v) for v in VALUES],
          "; elements =", len(ELEMENTS))
    for name, mul in ALGEBRAS:
        control("1.%s.comm" % name, "sampled-with-fence",
                "%s commutative" % name,
                "all %d pairs of grid elements; fence: grid, not all Q^2"
                % (len(ELEMENTS) ** 2),
                not check_commutative(mul, ELEMENTS))
        control("1.%s.assoc" % name, "sampled-with-fence",
                "%s associative" % name,
                "all %d triples of grid elements; fence: grid, not all Q^2"
                % (len(ELEMENTS) ** 3),
                not check_associative(mul, ELEMENTS))
        control("1.%s.unit" % name, "sampled-with-fence",
                "%s unit (1,0) two-sided" % name,
                "all %d grid elements; fence: grid" % len(ELEMENTS),
                not check_unit(mul, ELEMENTS))
        control("1.%s.distrib" % name, "sampled-with-fence",
                "%s distributive over addition" % name,
                "all %d grid triples; fence: grid" % (len(ELEMENTS) ** 3),
                not check_distributive(mul, ELEMENTS))

    # Scalar line {(a,0)}: closed, and (a,0)(c,0) = (ac,0) (isomorphic to Q
    # via a |-> (a,0) on the sampled scalars; additivity checked too).
    for name, mul in ALGEBRAS:
        ok = all(mul((a, F(0)), (c, F(0))) == (a * c, F(0))
                 and add((a, F(0)), (c, F(0))) == (a + c, F(0))
                 for a in VALUES for c in VALUES)
        control("1.%s.scalar_line" % name, "sampled-with-fence",
                "%s scalar line closed, product/addition = Q operations" % name,
                "sampled scalars VALUES x VALUES; fence: sampled scalars",
                ok)

    # Sampled automorphisms fix the unit (honest scope: these named maps
    # only; no classification of Aut is claimed).
    # A_nil: phi_t(a,b) = (a, t b), t != 0.  A_split: swap of the two
    # Q x Q coordinates, phi(a,b) = (a+b, -b).
    autos = []
    for t in (F(-1), F(2), F(1, 2)):
        autos.append(("A_nil_t%s" % t, mul_nil,
                      (lambda t: (lambda x: (x[0], t * x[1])))(t),
                      "phi(a,b)=(a,%s*b)" % t))
    autos.append(("A_split_swap", mul_split,
                  lambda x: (x[0] + x[1], -x[1]),
                  "phi(a,b)=(a+b,-b) coordinate swap"))
    for name, mul, phi, desc in autos:
        mult_ok = all(phi(mul(x, y)) == mul(phi(x), phi(y))
                      for x in ELEMENTS for y in ELEMENTS)
        add_ok = all(phi(add(x, y)) == add(phi(x), phi(y))
                     for x in ELEMENTS for y in ELEMENTS)
        inj_ok = len({phi(x) for x in ELEMENTS}) == len(ELEMENTS)
        control("1.%s.auto" % name, "sampled-with-fence",
                "%s sampled automorphism %s: multiplicative, additive, "
                "injective on grid, fixes unit" % (name, desc),
                "grid pairs; fence: named maps only, no Aut classification",
                mult_ok and add_ok and inj_ok and phi(ONE) == ONE
                and phi(ZERO) == ZERO)

    # A_split coordinate isomorphism (a,b) -> (a, a+b) onto Q x Q, checked
    # as a ring map into componentwise product on the grid.
    def to_qq(x):
        return (x[0], x[0] + x[1])

    def mul_qq(u, v):
        return (u[0] * v[0], u[1] * v[1])

    ok = all(to_qq(mul_split(x, y)) == mul_qq(to_qq(x), to_qq(y))
             for x in ELEMENTS for y in ELEMENTS)
    ok = ok and to_qq(ONE) == (F(1), F(1)) and to_qq((F(0), F(1))) == (F(0), F(1))
    control("1.A_split.qq_iso", "sampled-with-fence",
            "A_split -> QxQ, (a,b)->(a,a+b), multiplicative; e=(0,1)->(0,1)",
            "grid pairs; fence: grid witness of the stated isomorphism", ok)

    # Nilpotent / idempotent censuses: grid census + exact equation solve.
    # Square formulas (by direct substitution in the definitions):
    #   A_nil:   (a,b)^2 = (a^2, 2ab)
    #   A_split: (a,b)^2 = (a^2, 2ab + b^2)
    # Exact solving over Q:
    #   nilpotent: a^2 = 0 => a = 0 (Q is a field).  Then A_nil second
    #     coordinate is 0 for every b: nilpotents = {(0,b) : b in Q}.
    #     A_split second coordinate is b^2 = 0 => b = 0: only zero.
    #   idempotent: a^2 = a => a in {0,1} (roots of t^2 - t).
    #     A_nil: 2ab = b => b = 0 in both cases: idempotents {0, 1}.
    #     A_split: b^2 + (2a-1)b = 0 => b in {0, 1-2a}:
    #     idempotents {(0,0), (0,1), (1,0), (1,-1)}.
    for name, mul in ALGEBRAS:
        if name == "A_nil":
            sq = lambda x: (x[0] * x[0], 2 * x[0] * x[1])
        else:
            sq = lambda x: (x[0] * x[0], 2 * x[0] * x[1] + x[1] * x[1])
        control("1.%s.square_formula" % name, "sampled-with-fence",
                "%s square formula matches implemented product" % name,
                "all grid elements; fence: grid", 
                all(mul(x, x) == sq(x) for x in ELEMENTS))
        grid_nilp = [x for x in ELEMENTS if x != ZERO and mul(x, x) == ZERO]
        grid_idem = [x for x in ELEMENTS if mul(x, x) == x]
        print("   %s grid nilpotents (nonzero): %s" % (name, grid_nilp))
        print("   %s grid idempotents: %s" % (name, grid_idem))

    a_roots = rational_roots_monic_quadratic(-1, 0)  # t^2 - t = 0
    nil_idem_exact = []
    split_idem_exact = []
    for a in a_roots:
        # A_nil: (2a-1) b = 0, and 2a-1 != 0 for a in {0,1}, so b = 0.
        assert 2 * a - 1 != 0
        nil_idem_exact.append((a, F(0)))
        # A_split: b^2 + (2a-1) b = 0.
        for b in rational_roots_monic_quadratic(int(2 * a - 1), 0):
            split_idem_exact.append((a, b))
    control("1.exact_idempotents", "finite-exhaustive",
            "exact idempotents over Q: A_nil {(0,0),(1,0)}, "
            "A_split {(0,0),(0,1),(1,0),(1,-1)}",
            "finite rational-root enumeration of t^2-t and b^2+(2a-1)b; "
            "exact over Q given the square formulas",
            sorted(nil_idem_exact) == [(F(0), F(0)), (F(1), F(0))]
            and sorted(split_idem_exact) == [(F(0), F(0)), (F(0), F(1)),
                                             (F(1), F(-1)), (F(1), F(0))]
            and all(mul_nil(x, x) == x for x in nil_idem_exact)
            and all(mul_split(x, x) == x for x in split_idem_exact),
            "nil=%s split=%s" % (sorted(nil_idem_exact),
                                 sorted(split_idem_exact)))
    # Exact nilpotent dichotomy: a^2=0 => a=0; then 0 vs b^2.
    e = (F(0), F(1))
    control("1.exact_nilpotents", "finite-exhaustive",
            "A_nil has nonzero nilpotent e=(0,1), e^2=0; A_split (0,b)^2="
            "(0,b^2) so no nonzero nilpotent (a^2=0=>a=0, then b^2=0=>b=0)",
            "exact equation solve over Q + implemented product on witnesses; "
            "grid census above agrees",
            mul_nil(e, e) == ZERO and e != ZERO
            and mul_split(e, e) == e
            and all(mul_split((F(0), b), (F(0), b)) == (F(0), b * b)
                    for b in VALUES))
    # Conclusion: nilpotence is preserved by any algebra isomorphism, so
    # the two algebras are non-isomorphic despite equal dimension (2),
    # equal unit, equal scalar line.  Dimension + unitality + invariant
    # scalar line do not select the algebra.
    control("1.nonselection", "finite-exhaustive",
            "same dimension 2, same unit (1,0), same scalar line, but "
            "non-isomorphic (nilpotent invariant) => those data do not "
            "select the algebra",
            "consequence of exact nilpotent census above; dimension is the "
            "pair representation, not a computed invariant",
            mul_nil(e, e) == ZERO and mul_split(e, e) != ZERO)

    # Positive detection / mutation: broken product must be caught.
    bad_assoc = check_associative(mul_broken, ELEMENTS)
    bad_unit = check_unit(mul_broken, ELEMENTS)
    bad_comm = check_commutative(mul_broken, ELEMENTS)
    control("1.mutation_broken_product", "finite-exhaustive",
            "mutation: perturbed product (ac+bd, ad) is caught by "
            "associativity, unit and commutativity checkers",
            "grid; checker must fire (nonempty failure lists)",
            bool(bad_assoc) and bool(bad_unit) and bool(bad_comm),
            "assoc witness %s; unit failures %d; comm failures %d"
            % (bad_assoc[0], len(bad_unit), len(bad_comm)))


# ---------------------------------------------------------------- closure
def closure(seed, universe, generators, binary_ops):
    """Least fixed point: start from seed, repeatedly adjoin generator
    outputs and binary-op results that land in the (truncated) universe."""
    cur = set(seed)
    while True:
        nxt = set(cur)
        nxt |= {g for g in generators if g in universe}
        for x in cur:
            for y in cur:
                for op in binary_ops:
                    r = op(x, y)
                    if r in universe:
                        nxt.add(r)
        if nxt == cur:
            return cur
        cur = nxt


def section2_empty_generation():
    print("\n== 2. Empty generation (sampled/truncated, fenced) ==")
    sampled_scalars = (F(-2), F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(2))
    scalar_line = {(s, F(0)) for s in sampled_scalars}
    # Truncated universe: scalar-line samples plus the off-line probe
    # elements (0,1), (1,1), (0,-1).  Closure results outside the universe
    # are discarded (truncation fence): this computes the sampled closure,
    # it does not by itself prove the untruncated Q-statement.  The exact
    # companion fact -- scalar line closed under add/mul -- is 1.*.scalar_line.
    universe = scalar_line | {(F(0), F(1)), (F(1), F(1)), (F(0), F(-1))}
    for name, mul in ALGEBRAS:
        unital = closure(set(), universe, scalar_line | {ZERO},
                         [add, mul])
        control("2.%s.unital_empty" % name, "sampled-with-fence",
                "%s: closure of empty set under {0, sampled scalar line, "
                "add, mul} = sampled scalar line" % name,
                "truncated universe of %d elements; fence: sampled scalars "
                "and truncation, not the full Q-algebra statement"
                % len(universe),
                unital == scalar_line,
                "closure size %d" % len(unital))
        nonunital = closure(set(), universe, {ZERO}, [add, mul])
        control("2.%s.nonunital_empty" % name, "sampled-with-fence",
                "%s: closure of empty set under {0, add, mul} (no scalar-"
                "line clause) = {0}" % name,
                "same truncated universe; fence as above",
                nonunital == {ZERO})
    # Mutation: adjoining the off-line generator (0,1) must enlarge the
    # closure beyond the scalar line, proving the closure code can
    # distinguish generation notions.
    grown = closure(set(), universe, scalar_line | {(F(0), F(1))},
                    [add, mul_nil])
    control("2.mutation_generator", "finite-exhaustive",
            "mutation: adjoining generator (0,1) strictly enlarges closure "
            "beyond scalar line",
            "truncated universe as above",
            scalar_line < grown and (F(0), F(1)) in grown,
            "closure size %d vs scalar line %d"
            % (len(grown), len(scalar_line)))


# ---------------------------------------------------------------- lift/forget
def all_functions(domain_size, codomain_size):
    return product(range(codomain_size), repeat=domain_size)


def compose(f, g):
    """f after g, functions as tuples of images."""
    return tuple(f[g[i]] for i in range(len(g)))


def section3_lift_forget():
    print("\n== 3. Lift / Forget finite countermodel ==")
    # Specific: X={0,1}, Y={0,1,2}, L=(0,1), F=(0,1,0).
    L = (0, 1)
    Fm = (0, 1, 0)
    control("3.specific_retract", "finite-exhaustive",
            "F o L = id on {0,1} but L o F != id on {0,1,2}",
            "single explicit pair, checked pointwise",
            compose(Fm, L) == (0, 1) and compose(L, Fm) == (0, 1, 0)
            and compose(L, Fm) != (0, 1, 2))
    # Two distinct lifts (sections) of the same projection F.
    lifts = [l for l in all_functions(2, 3) if compose(Fm, l) == (0, 1)]
    control("3.two_lifts", "finite-exhaustive",
            "projection F=(0,1,0) has exactly two sections (lifts): "
            "(0,1) and (2,1)",
            "all 3^2 candidate lifts enumerated",
            sorted(lifts) == [(0, 1), (2, 1)], "lifts=%s" % sorted(lifts))
    # Exhaustive counts of section/retraction pairs for small sizes.
    expected = {(1, 2): 2, (2, 2): 2, (2, 3): 12, (3, 3): 6, (1, 3): 3,
                (3, 2): 0}
    counts = {}
    for (nx, ny) in sorted(expected):
        n = 0
        for l in all_functions(nx, ny):
            for f in all_functions(ny, nx):
                if compose(f, l) == tuple(range(nx)):
                    n += 1
        counts[(nx, ny)] = n
    control("3.pair_counts", "finite-exhaustive",
            "section/retraction pair counts |X|,|Y| -> pairs: %s "
            "(nonunique completion whenever |Y|>|X|>=1; none if |Y|<|X|)"
            % counts,
            "all functions enumerated for each size pair",
            counts == expected, "counts=%s" % counts)
    # Mutation: a non-section must be rejected by the same predicate.
    control("3.mutation_nonsection", "finite-exhaustive",
            "mutation: L=(2,2) is not a section of F=(0,1,0) and the "
            "predicate rejects it",
            "single explicit pair",
            compose(Fm, (2, 2)) != (0, 1))


# ---------------------------------------------------------------- graded
def section4_graded_projection():
    print("\n== 4. Graded-dimension projection loss ==")
    # Toy graded structures: dimension sequence [1,0,2]; degree-2 piece
    # carries A_nil product in one, A_split product in the other.
    dims_nil = (1, 0, 2)
    dims_split = (1, 0, 2)
    e = (F(0), F(1))
    control("4.dimension_map_blind", "finite-exhaustive",
            "dimension/character coefficient map equal ([1,0,2]) while "
            "degree-2 products differ: e^2=0 (nil) vs e^2=e (split); "
            "product checker distinguishes, dimension map does not",
            "toy degree-2 piece = rival algebras of section 1",
            dims_nil == dims_split
            and mul_nil(e, e) != mul_split(e, e))
    # Bookkeeping only: the moonshine dimension sequence.  196884 is a
    # SUPPLIED dimension (j coefficient / Griess algebra dimension from
    # the literature); no product at that dimension is constructed here.
    dims_bookkeeping = (1, 0, 196884)
    control("4.bookkeeping_196884", "arithmetic-sanity",
            "196884 = 196883 + 1 (arithmetic sanity only; dimension "
            "sequence [1,0,196884] is SUPPLIED bookkeeping, no algebra "
            "constructed at that dimension)",
            "integer identity; establishes nothing about representations",
            196883 + 1 == 196884 and dims_bookkeeping[2] == 196884)
    # Mutation: dimension map does distinguish different sequences, so
    # the blindness above is specific, not a broken comparator.
    control("4.mutation_dims", "finite-exhaustive",
            "mutation: [1,0,2] != [1,0,3] under the dimension map",
            "tuple comparison",
            (1, 0, 2) != (1, 0, 3))


# ---------------------------------------------------------------- euler
def section5_euler_residue():
    print("\n== 5. Euler finite residue ==")
    supplied_exp_value = F(-1)  # SUPPLIED analytic fact exp(i*pi) = -1;
    # not computed here; no exp, no pi, no floating point in this file.
    control("5.supplied_exp", "supplied-external",
            "exp(i*pi) = -1 taken as SUPPLIED analytic fact, entered as "
            "Fraction(-1); not computed",
            "supplied input only",
            supplied_exp_value == F(-1))
    control("5.minus_one", "finite-exhaustive",
            "(-1) != 1 in Q and (-1)^2 = 1 (exact Fractions)",
            "rational arithmetic",
            F(-1) != F(1) and F(-1) * F(-1) == F(1))
    for name, mul in ALGEBRAS:
        transported = add(scalar_mul(supplied_exp_value, ONE), ONE)
        control("5.%s.transport" % name, "finite-exhaustive",
                "%s: (-1).1 + 1 = 0 via implemented scalar action and "
                "addition (finite residue of Euler identity)" % name,
                "supplied scalar -1; algebra operations implemented",
                transported == ZERO and mul(ONE, ONE) == ONE)
    # Mutation: (+1).1 + 1 != 0, so the check distinguishes the sign.
    control("5.mutation_sign", "finite-exhaustive",
            "mutation: (+1).1 + 1 = (2,0) != 0 in both rival algebras",
            "implemented scalar action",
            all(add(scalar_mul(F(1), ONE), ONE) == (F(2), F(0))
                for _, _ in ALGEBRAS))


# ---------------------------------------------------------------- genesis
def section6_genesis():
    print("\n== 6. Genesis countermodels (finite exhaustive) ==")
    # All binary operations on a 2-element set {0,1}: table = images of
    # (0,0),(0,1),(1,0),(1,1); 2^4 = 16 operations.
    ops = list(product((0, 1), repeat=4))

    def apply_op(op, x, y):
        return op[2 * x + y]

    def has_two_sided_unit(op):
        return [e for e in (0, 1)
                if all(apply_op(op, e, x) == x and apply_op(op, x, e) == x
                       for x in (0, 1))]

    def is_associative(op):
        return all(apply_op(op, apply_op(op, x, y), z)
                   == apply_op(op, x, apply_op(op, y, z))
                   for x in (0, 1) for y in (0, 1) for z in (0, 1))

    def is_commutative(op):
        return all(apply_op(op, x, y) == apply_op(op, y, x)
                   for x in (0, 1) for y in (0, 1))

    with_unit = [op for op in ops if has_two_sided_unit(op)]
    without_unit = [op for op in ops if not has_two_sided_unit(op)]
    assoc = [op for op in ops if is_associative(op)]
    comm = [op for op in ops if is_commutative(op)]
    print("   2-element ops: total %d, with two-sided unit %d, without %d, "
          "associative %d, commutative %d"
          % (len(ops), len(with_unit), len(without_unit),
             len(assoc), len(comm)))
    control("6.unit_census", "finite-exhaustive",
            "of 16 binary ops on {0,1}, exactly 4 have a two-sided unit "
            "and 12 have none (unit is an extra commitment, not forced)",
            "all 2^4 operation tables enumerated",
            len(ops) == 16 and len(with_unit) == 4
            and len(without_unit) == 12)
    # Witness: constant-zero op has no unit; AND has unit 1; XOR unit 0.
    const0 = (0, 0, 0, 0)
    and_op = (0, 0, 0, 1)
    xor_op = (0, 1, 1, 0)
    control("6.unit_witnesses", "finite-exhaustive",
            "constant-0 op: no unit; AND: unit 1; XOR: unit 0",
            "explicit tables, checked pointwise",
            has_two_sided_unit(const0) == []
            and has_two_sided_unit(and_op) == [1]
            and has_two_sided_unit(xor_op) == [0])
    # Nonassociative witness: NAND, table (1,1,1,0).
    nand = (1, 1, 1, 0)
    witness = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)
               if apply_op(nand, apply_op(nand, x, y), z)
               != apply_op(nand, x, apply_op(nand, y, z))]
    control("6.nonassoc_witness", "finite-exhaustive",
            "NAND is nonassociative (associativity is an extra "
            "commitment); %d of 16 ops are associative" % len(assoc),
            "all triples checked; census over all 16 ops",
            not is_associative(nand) and bool(witness)
            and len(assoc) == 8,
            "first witness triple %s" % (witness[0],))
    # Witnessed irreflexive relation => distinct elements.
    for n in (2, 3):
        pairs = [(x, y) for x in range(n) for y in range(n)]
        total = 0
        violations = 0
        witnessed = 0
        for mask in range(2 ** len(pairs)):
            rel = {pairs[i] for i in range(len(pairs)) if mask >> i & 1}
            total += 1
            irreflexive = all((x, x) not in rel for x in range(n))
            if irreflexive and rel:
                witnessed += 1
                if any(x == y for (x, y) in rel):
                    violations += 1
        control("6.irreflexive_%d" % n, "finite-exhaustive",
                "on %d elements: every witnessed irreflexive relation "
                "(%d of %d relations) relates only distinct elements"
                % (n, witnessed, total),
                "all 2^%d relations enumerated" % len(pairs),
                violations == 0 and witnessed > 0)
    # Mutation: a reflexive witnessed relation does NOT force distinct
    # elements; the irreflexivity checker must reject {(0,0)}.
    rel = {(0, 0)}
    control("6.mutation_reflexive", "finite-exhaustive",
            "mutation: relation {(0,0)} is witnessed but reflexive; "
            "irreflexivity check rejects it and distinctness fails",
            "explicit relation",
            not all((x, x) not in rel for x in (0, 1))
            and any(x == y for (x, y) in rel))


def main():
    print("finite_witness.py -- exact controls, AuthorityEffect: None")
    print("python:", sys.version.split()[0])
    section1_rival_algebras()
    section2_empty_generation()
    section3_lift_forget()
    section4_graded_projection()
    section5_euler_residue()
    section6_genesis()

    print("\n== Summary by evidence class ==")
    classes = {}
    for _, eclass, ok in RESULTS:
        tot, passed = classes.get(eclass, (0, 0))
        classes[eclass] = (tot + 1, passed + (1 if ok else 0))
    for eclass in sorted(classes):
        tot, passed = classes[eclass]
        print("  %-20s %d/%d PASS" % (eclass, passed, tot))
    total = len(RESULTS)
    passed = sum(1 for _, _, ok in RESULTS if ok)
    print("  %-20s %d/%d PASS" % ("TOTAL", passed, total))
    if passed != total:
        print("FAILURES PRESENT")
        return 1
    print("ALL CONTROLS PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
