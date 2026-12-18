"""Exact finite checks for gr090_mechanisms.  No floats, no GR claim."""
import os
import random
import sys
from fractions import Fraction as F
from itertools import product

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "python"))
import gr090_mechanisms as m  # noqa: E402

TRI_EDGES = [(0, 1), (1, 2), (2, 0)]
SQUARE_EDGES = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]  # + diagonal


def test_d1_d0_zero_exhaustive_small():
    for vals in product(range(-2, 3), repeat=3):
        alpha = dict(enumerate(F(v) for v in vals))
        assert m.d1_triangle(TRI_EDGES, m.d0(TRI_EDGES, alpha), (0, 1, 2)) == 0


def test_cycle_holonomy_gauge_invariant_random():
    rng = random.Random(90)
    for _ in range(200):
        delta = tuple(F(rng.randint(-5, 5), rng.randint(1, 4))
                      for _ in SQUARE_EDGES)
        alpha = {v: F(rng.randint(-5, 5), 3) for v in range(4)}
        for cycle in [(0, 1, 2, 3), (0, 1, 2), (0, 2, 3)]:
            before = m.cycle_holonomy(SQUARE_EDGES, delta, cycle)
            after = m.cycle_holonomy(
                SQUARE_EDGES, m.gauge_transform(SQUARE_EDGES, delta, alpha), cycle)
            assert before == after


def test_exact_iff_residuals_vanish():
    # exact cochain: residuals all zero
    alpha = {0: F(1), 1: F(3), 2: F(-2), 3: F(5)}
    delta = m.d0(SQUARE_EDGES, alpha)
    _, res = m.spanning_tree_potentials(range(4), SQUARE_EDGES, delta, 0)
    assert all(r == 0 for r in res)
    # one obstructed edge: residual is the cycle holonomy, nonzero
    delta2 = list(delta)
    delta2[4] += F(7, 2)  # diagonal 0->2
    _, res2 = m.spanning_tree_potentials(range(4), SQUARE_EDGES, tuple(delta2), 0)
    assert any(r != 0 for r in res2)
    assert m.cycle_holonomy(SQUARE_EDGES, tuple(delta2), (0, 1, 2)) == F(-7, 2)


def test_dual_witness_certifies_l1_lower_bound():
    # triangle, delta = (1,1,1): holonomy 3; dual witness certifies >= 1,
    # checked against integer brute force below (not asserted from memory)
    delta = (F(1), F(1), F(1))
    y = (F(1, 3), F(1, 3), F(1, 3))  # in ker(d0^T)? each vertex: +1/3-1/3=0
    bound = m.check_dual_witness(TRI_EDGES, delta, y)
    assert bound == F(1)
    brute = m.l1_repair_cost_bruteforce(TRI_EDGES, range(3), delta, 3)
    assert bound <= brute
    # invalid certificates are refused
    for bad in [(F(1), F(0), F(0)), (F(2), F(2), F(2))]:
        try:
            m.check_dual_witness(TRI_EDGES, delta, bad)
            raise AssertionError("bad witness accepted")
        except ValueError:
            pass
    # exact delta: every dual bound is 0 (no manufactured stickiness)
    delta_exact = m.d0(TRI_EDGES, {0: F(0), 1: F(2), 2: F(5)})
    assert m.check_dual_witness(TRI_EDGES, delta_exact, y) == 0


def test_nonabelian_holonomy_conjugates_under_gauge():
    rng = random.Random(35)
    perms = [tuple(rng.sample(range(4), 4)) for _ in range(8)]
    transports, gauges = perms[:3], perms[3:6]
    gauges = gauges + [gauges[0]]  # closed loop: g3 = g0 (4 gauges, 3 edges)
    h = m.loop_holonomy(transports)
    h2 = m.loop_holonomy(m.gauge_transform_loop(transports, gauges))
    conj = m.perm_compose(gauges[0], m.perm_compose(h, m.perm_inverse(gauges[0])))
    assert h2 == conj
    # flat loop stays flat under any gauge
    flat = [m.perm_identity(4)] * 3
    assert m.loop_holonomy(m.gauge_transform_loop(flat, gauges)) == m.perm_identity(4)


def test_regge_deficit_decoupled_from_cochain_curvature():
    # flat vertex: 6 equilateral triangles, deficit 0
    assert m.deficit_coeff([F(1, 3)] * 6) == 0
    # Gauss-Bonnet counting (pi-coefficient units): tetra/octa/icosa, chi=2
    for (v, e, f, per) in [(4, 6, 4, 3), (6, 12, 8, 4), (12, 30, 20, 5)]:
        assert m.regular_triangulation_deficit_total(v, per) == m.gauss_bonnet_coeff(v, e, f) == 4
    # decoupling witness (R03 fence): same additive curvature, different
    # declared-angle deficit -- they are different data, not identical.
    delta = (F(1), F(0), F(0))
    assert m.d1_triangle(TRI_EDGES, delta, (0, 1, 2)) == 1
    assert m.deficit_coeff([F(1, 3)] * 6) == 0 != 1


def test_l1_causal_lattice_scaling_and_propagation():
    for n in range(0, 9):
        assert m.diamond_count_bruteforce(n) == m.diamond_count_formula(n)
    for n in range(1, 50):
        _, ok = m.diamond_ratio_bounds(n)
        assert ok
    # dilation preserves and reflects causality for k > 0 (exhaustive box)
    pts = [(t, x) for t in range(-3, 4) for x in range(-3, 4)]
    for p, q in product(pts, repeat=2):
        for k in (1, 2, 3):
            assert m.causal_leq(p, q) == m.causal_leq(m.dilate(p, k), m.dilate(q, k))
    # antisymmetry + transitivity on the box
    for p, q, r in product(pts, repeat=3):
        if m.causal_leq(p, q) and m.causal_leq(q, p):
            assert p == q
        if m.causal_leq(p, q) and m.causal_leq(q, r):
            assert m.causal_leq(p, r)
    # finite propagation: support after s steps is exactly the s-neighbourhood
    assert m.propagate_support({0}, 3) == set(range(-3, 4))
    assert m.propagate_support({0, 10}, 2) == {-2, -1, 0, 1, 2, 8, 9, 10, 11, 12}


def test_constraint_closure_examples_and_counterexample():
    for f in (m.su2_structure(), m.heisenberg_structure()):
        assert m.is_antisymmetric(f)
        assert m.satisfies_jacobi(f)
        # self-bracket vanishes; closure: bracket of combos is a combo
        x, y = (F(1), F(2), F(-1)), (F(3), F(0), F(1, 2))
        assert m.bracket(f, x, x) == (F(0),) * 3
        assert m.bracket(f, x, y) == tuple(-v for v in m.bracket(f, y, x))
    # antisymmetric but non-Jacobi tensor is detected, not waved through
    f = [[[F(0)] * 3 for _ in range(3)] for _ in range(3)]
    f[0][1][0] = F(1); f[1][0][0] = F(-1)   # [e0,e1]=e0
    f[1][2][1] = F(1); f[2][1][1] = F(-1)   # [e1,e2]=e1
    assert m.is_antisymmetric(f) and not m.satisfies_jacobi(f)


def test_dirac_matrix_parity():
    # odd-size antisymmetric => singular (exact det 0), all small cases
    rng = random.Random(1)
    for n in (1, 3, 5):
        a = [[F(0)] * n for _ in range(n)]
        for i, j in product(range(n), repeat=2):
            if i < j:
                a[i][j] = F(rng.randint(-3, 3), 2)
                a[j][i] = -a[i][j]
        assert m.exact_det(a) == 0
    # second-class pair: invertible
    assert m.exact_det([[F(0), F(1)], [F(-1), F(0)]]) == 1
    assert m.exact_det([[F(0), F(2)], [F(-2), F(0)]]) == 4


def test_tensor_sign_graded_vs_unsigned():
    assert m.tensor_d_squared_entry(graded=True) == 0
    assert m.tensor_d_squared_entry(graded=False) == 2


# ------------------------------------------- adversarial validation (Slice A)
def _rejected(fn):
    try:
        fn()
    except m.InvalidExactInput:
        return
    raise AssertionError("invalid input was accepted")


def test_dimension_mismatch_never_silently_truncates():
    delta = (F(1), F(1), F(1))
    alpha = {0: F(0), 1: F(0), 2: F(0)}
    short, long = (F(1), F(1)), (F(1), F(1), F(1), F(1))
    # every former zip site: gauge, spanning residuals, dual balance/dot,
    # primal cost, brute-force cost -- short AND long must both refuse
    for bad in (short, long):
        _rejected(lambda b=bad: m.gauge_transform(TRI_EDGES, b, alpha))
        _rejected(lambda b=bad: m.spanning_tree_potentials(range(3), TRI_EDGES, b, 0))
        _rejected(lambda b=bad: m.check_dual_witness(TRI_EDGES, b, delta))
        _rejected(lambda b=bad: m.check_dual_witness(TRI_EDGES, delta, b))
        _rejected(lambda b=bad: m.check_l1_certificate(TRI_EDGES, b, alpha, delta))
        _rejected(lambda b=bad: m.check_l1_certificate(TRI_EDGES, delta, alpha, b))
        _rejected(lambda b=bad: m.l1_repair_cost_bruteforce(TRI_EDGES, range(3), b, 2))
        _rejected(lambda b=bad: m.d1_triangle(TRI_EDGES, b, (0, 1, 2)))
        _rejected(lambda b=bad: m.cycle_holonomy(TRI_EDGES, b, (0, 1, 2)))
        _rejected(lambda b=bad: m.triangle_l1_min_cost(b))
        _rejected(lambda b=bad: m.check_triangle_l1_certificate(b, alpha, delta))
        _rejected(lambda b=bad: m.check_triangle_l1_certificate(delta, b, delta))
        _rejected(lambda b=bad: m.check_triangle_l1_certificate(delta, alpha, b))
    # tensor / matrix / permutation dimension mismatches
    f = m.su2_structure()
    _rejected(lambda: m.bracket(f, (F(1), F(0)), (F(1), F(0), F(0))))
    _rejected(lambda: m.bracket(f, (F(1), F(0), F(0)), (F(1), F(0))))
    ragged_f = [[[F(0)] * 3 for _ in range(3)] for _ in range(3)]
    ragged_f[1][2] = [F(0)] * 2
    _rejected(lambda: m.is_antisymmetric(ragged_f))
    _rejected(lambda: m.satisfies_jacobi(ragged_f))
    _rejected(lambda: m.exact_det([[F(1), F(0)], [F(0)]]))          # ragged
    _rejected(lambda: m.exact_det([[F(1), F(0), F(0)], [F(0), F(1), F(0)]]))
    _rejected(lambda: m.dirac_matrix([[F(0), F(1)], [F(-1)]]))
    _rejected(lambda: m.perm_compose((0, 1), (0, 1, 2)))
    _rejected(lambda: m.loop_holonomy([(0, 1), (0, 1, 2)]))
    _rejected(lambda: m.gauge_transform_loop([(0, 1)], [(0, 1)]))            # short
    _rejected(lambda: m.gauge_transform_loop([(0, 1)], [(0, 1)] * 3))        # long


def test_duplicate_oriented_edges_and_vertices_rejected():
    dup = [(0, 1), (1, 2), (2, 0), (0, 1)]  # dict index would collapse these
    delta4 = (F(1),) * 4
    alpha = {0: F(0), 1: F(0), 2: F(0)}
    _rejected(lambda: m.d0(dup, alpha))
    _rejected(lambda: m.d1_triangle(dup, delta4, (0, 1, 2)))
    _rejected(lambda: m.cycle_holonomy(dup, delta4, (0, 1, 2)))
    _rejected(lambda: m.gauge_transform(dup, delta4, alpha))
    _rejected(lambda: m.check_dual_witness(dup, delta4, delta4))
    _rejected(lambda: m.spanning_tree_potentials(range(3), dup, delta4, 0))
    _rejected(lambda: m.l1_repair_cost_bruteforce(dup, range(3), delta4, 2))
    # reverse edge is a distinct oriented edge, not a duplicate
    assert m.d0([(0, 1), (1, 0)], {0: F(1), 1: F(4)}) == (F(3), F(-3))
    # duplicate vertices would collapse adj/alpha dicts
    _rejected(lambda: m.spanning_tree_potentials([0, 1, 2, 2], TRI_EDGES, (F(1),) * 3, 0))
    _rejected(lambda: m.l1_repair_cost_bruteforce(TRI_EDGES, [0, 1, 1], (F(1),) * 3, 2))
    _rejected(lambda: m.d1_triangle(TRI_EDGES, (F(1),) * 3, (0, 1, 1)))


def test_invalid_vertex_references_rejected():
    delta = (F(1), F(1), F(1))
    _rejected(lambda: m.d0(TRI_EDGES, {0: F(0), 1: F(0)}))                 # missing 2
    _rejected(lambda: m.gauge_transform(TRI_EDGES, delta, {0: F(0), 1: F(0)}))
    _rejected(lambda: m.spanning_tree_potentials(range(3), [(0, 1), (1, 9)], (F(1), F(1)), 0))
    _rejected(lambda: m.spanning_tree_potentials(range(3), TRI_EDGES, delta, 9))
    _rejected(lambda: m.l1_repair_cost_bruteforce([(0, 9)], range(3), (F(1),), 2))
    _rejected(lambda: m.d1_triangle([(0, 1), (1, 2)], (F(1), F(1)), (0, 1, 2)))
    _rejected(lambda: m.d1_triangle(TRI_EDGES, delta, (0, 1, 9)))
    _rejected(lambda: m.cycle_holonomy(TRI_EDGES, delta, (0, 1, 9)))
    _rejected(lambda: m.cycle_holonomy(TRI_EDGES, delta, ()))
    _rejected(lambda: m.cycle_holonomy(TRI_EDGES, delta, (0,)))
    _rejected(lambda: m.d0([(0, 1, 2)], {0: F(0), 1: F(0), 2: F(0)}))      # edge arity
    _rejected(lambda: m.d0([(0,)], {0: F(0)}))
    _rejected(lambda: m.d0([(0.0, 1)], {0: F(0), 1: F(0)}))                # float vertex
    _rejected(lambda: m.d0([(True, 1)], {0: F(0), 1: F(0)}))               # bool vertex
    # triangle alpha: missing and stray keys both refuse
    _rejected(lambda: m.check_triangle_l1_certificate(delta, {0: 0, 1: 0}, delta))
    _rejected(lambda: m.check_triangle_l1_certificate(
        delta, {0: 0, 1: 0, 2: 0, 3: 0}, delta))


def test_invalid_permutation_transports_rejected():
    for bad in [(0, 0), (1, 1), (0, 2), (0, -1), (0, 1.0), (0, True),
                (0, "1"), (), (0, 1, 1), (2, 0, 3)]:
        _rejected(lambda b=bad: m.perm_inverse(b))
        _rejected(lambda b=bad: m.perm_compose(b, b))
        _rejected(lambda b=bad: m.loop_holonomy([b]))
    _rejected(lambda: m.loop_holonomy([]))
    _rejected(lambda: m.gauge_transform_loop([], [(0,)]))
    # gauges must share the transports' n and close the loop g_k == g_0
    _rejected(lambda: m.gauge_transform_loop([(0, 1)], [(0, 1, 2), (0, 1, 2)]))
    _rejected(lambda: m.gauge_transform_loop([(1, 0)], [(0, 1), (1, 0)]))
    _rejected(lambda: m.perm_identity(2.0))
    _rejected(lambda: m.perm_identity(True))
    _rejected(lambda: m.perm_identity(-1))
    # positive controls still compose/invert exactly
    assert m.perm_compose((1, 0), (1, 0)) == (0, 1)
    assert m.loop_holonomy([(1, 2, 0), (1, 0, 2)]) == (0, 2, 1)


def test_float_and_bool_rejected_by_exact_checkers():
    delta = (F(1), F(1), F(1))
    alpha = {0: F(0), 1: F(0), 2: F(0)}
    for bad in (1.0, 0.5, True, False, "1", None):
        _rejected(lambda b=bad: m.check_dual_witness(TRI_EDGES, (b, 1, 1), delta))
        _rejected(lambda b=bad: m.check_dual_witness(TRI_EDGES, delta, (b, 1, 1)))
        _rejected(lambda b=bad: m.d0(TRI_EDGES, {0: b, 1: 0, 2: 0}))
        _rejected(lambda b=bad: m.gauge_transform(TRI_EDGES, (b, 1, 1), alpha))
        _rejected(lambda b=bad: m.spanning_tree_potentials(
            range(3), TRI_EDGES, (b, 1, 1), 0))
        _rejected(lambda b=bad: m.triangle_l1_min_cost((b, 1, 1)))
        _rejected(lambda b=bad: m.check_triangle_l1_certificate((b, 1, 1), alpha, delta))
        _rejected(lambda b=bad: m.check_triangle_l1_certificate(delta, (b, 0, 0), delta))
        _rejected(lambda b=bad: m.check_triangle_l1_certificate(delta, alpha, (b, 1, 1)))
        _rejected(lambda b=bad: m.deficit_coeff([b]))
        _rejected(lambda b=bad: m.exact_det([[b]]))
        _rejected(lambda b=bad: m.bracket(m.su2_structure(), (b, 0, 0), (1, 0, 0)))
        _rejected(lambda b=bad: m.diamond_count_formula(b))
        _rejected(lambda b=bad: m.causal_leq((b, 0), (1, 0)))
    _rejected(lambda: m.tensor_d_squared_entry(graded=1))
    _rejected(lambda: m.tensor_d_squared_entry(graded=0.0))
    # int and Fraction are accepted, mixed, with exact results
    assert m.check_dual_witness(TRI_EDGES, (1, F(1), 1), (1, F(1), 1)) == F(3)
    assert m.d0(TRI_EDGES, {0: 0, 1: F(3, 2), 2: 2}) == (F(3, 2), F(1, 2), F(-2))
    # the rejection type is catchable as either ValueError or TypeError
    assert issubclass(m.InvalidExactInput, ValueError)
    assert issubclass(m.InvalidExactInput, TypeError)


def test_triangle_l1_exact_min_is_abs_sum():
    # headline certificate: delta=(1,1,1), alpha=0, y=(1,1,1), cost 3.
    # (y=(1/3,1/3,1/3) only certifies 1; it is valid dual, not optimal.)
    assert m.triangle_l1_min_cost((1, 1, 1)) == F(3)
    assert m.check_triangle_l1_certificate(
        (1, 1, 1), {0: 0, 1: 0, 2: 0}, (1, 1, 1)) == (F(3), F(3))
    assert m.check_triangle_l1_certificate(
        (F(1), F(1), F(1)), (0, 0, 0), (F(1), F(1), F(1))) == (F(3), F(3))
    assert m.check_dual_witness(TRI_EDGES, (1, 1, 1), (1, 1, 1)) == F(3)
    _rejected(lambda: m.check_triangle_l1_certificate(
        (1, 1, 1), (0, 0, 0), (F(1, 3), F(1, 3), F(1, 3))))
    # exhaustive integer deltas: constructed primal/dual pair attains
    # |sum delta|, and integer brute force (bound 4 covers a shifted
    # optimum) agrees -- so min_alpha ||delta - d0 alpha||_1 = |sum delta|
    for vals in product(range(-2, 3), repeat=3):
        delta = tuple(F(v) for v in vals)
        expected = abs(sum(delta, F(0)))
        assert m.triangle_l1_min_cost(delta) == expected
        alpha, y, cost = m.triangle_l1_certificate(delta)
        assert cost == expected
        assert m.check_triangle_l1_certificate(delta, alpha, y) == (expected, expected)
        assert m.l1_repair_cost_bruteforce(TRI_EDGES, range(3), delta, 4) == expected
    # exact rational deltas, including negative/zero sums
    for delta in [(F(1, 2), F(-1, 3), F(2)), (F(-1), F(-2), F(0)),
                  (F(3, 4), F(-3, 4), F(0)), (F(0), F(0), F(0)),
                  (F(-5, 2), F(1, 2), F(1, 2))]:
        expected = abs(sum(delta, F(0)))
        alpha, y, cost = m.triangle_l1_certificate(delta)
        assert cost == m.triangle_l1_min_cost(delta) == expected
        assert m.check_triangle_l1_certificate(delta, alpha, y) == (expected, expected)
        # residuals really are (S, 0, 0): primal cost recomputed from d0
        g = m.d0(TRI_EDGES, alpha)
        residuals = tuple(d - x for d, x in zip(delta, g, strict=True))
        assert residuals == (sum(delta, F(0)), F(0), F(0))


# ------------------------- adversarial validation (Slice B, PR1529)
def test_negative_lattice_radii_step_and_count_inputs_rejected():
    # radii / step counts / counts: negative refused at every entry point
    _rejected(lambda: m.diamond_count_bruteforce(-1))
    _rejected(lambda: m.diamond_count_formula(-1))
    _rejected(lambda: m.diamond_ratio_bounds(-1))
    _rejected(lambda: m.diamond_ratio_bounds(0))       # ratio needs n >= 1
    _rejected(lambda: m.propagate_support({0}, -1))
    _rejected(lambda: m.dilate((1, 1), 0))             # dilation k >= 1
    _rejected(lambda: m.dilate((1, 1), -2))
    _rejected(lambda: m.l1_repair_cost_bruteforce(TRI_EDGES, range(3), (1, 1, 1), -1))
    _rejected(lambda: m.regular_triangulation_deficit_total(-1, 6))
    _rejected(lambda: m.regular_triangulation_deficit_total(4, -1))
    _rejected(lambda: m.gauss_bonnet_coeff(-1, 0, 0))
    _rejected(lambda: m.gauss_bonnet_coeff(0, -1, 0))
    _rejected(lambda: m.gauss_bonnet_coeff(0, 0, -1))
    _rejected(lambda: m.perm_identity(0))              # nonempty range(n)
    _rejected(lambda: m.perm_identity(-3))
    # float/bool counts are not coerced either
    for bad in (1.0, True, "1", None):
        _rejected(lambda b=bad: m.diamond_count_bruteforce(b))
        _rejected(lambda b=bad: m.diamond_ratio_bounds(b))
        _rejected(lambda b=bad: m.propagate_support({0}, b))
        _rejected(lambda b=bad: m.propagate_support({b}, 1))
        _rejected(lambda b=bad: m.dilate((1, 1), b))
        _rejected(lambda b=bad: m.dilate((b, 1), 2))
        _rejected(lambda b=bad: m.causal_leq((0, 0), (b, 0)))
        _rejected(lambda b=bad: m.l1_repair_cost_bruteforce(
            TRI_EDGES, range(3), (1, 1, 1), b))
        _rejected(lambda b=bad: m.regular_triangulation_deficit_total(b, 6))
        _rejected(lambda b=bad: m.regular_triangulation_deficit_total(4, b))
        _rejected(lambda b=bad: m.gauss_bonnet_coeff(b, 0, 0))
    # point arity and support type
    _rejected(lambda: m.causal_leq((0,), (1, 0)))
    _rejected(lambda: m.causal_leq((0, 0, 0), (1, 0)))
    _rejected(lambda: m.dilate((1, 1, 1), 2))
    _rejected(lambda: m.propagate_support("0", 1))
    # positive controls at the boundary values themselves
    assert m.diamond_count_formula(0) == m.diamond_count_bruteforce(0) == 1
    assert m.propagate_support({0}, 0) == {0}
    assert m.dilate((1, -1), 1) == (1, -1)
    assert m.perm_identity(1) == (0,)


def test_nonsquare_determinant_and_dirac_inputs_rejected():
    nonsquare = [
        [[F(1), F(2)]],                                # 1x2
        [[F(1)], [F(2)]],                              # 2x1
        [[F(1), F(0), F(0)], [F(0), F(1), F(0)]],      # 2x3
        [[F(1), F(0)], [F(0), F(1)], [F(0), F(0)]],   # 3x2
        [[F(1), F(0)], [F(0), F(1), F(0)]],            # ragged long row
        [[F(1)], [F(0), F(1)]],                        # ragged short row
        [[]],                                           # 1x0
        [[], []],                                       # 2x0
        ["12", "34"],                                   # string rows
        [F(1), F(2)],                                   # scalar rows
        "12",                                           # string matrix
        {0: [F(1)]},                                    # mapping matrix
    ]
    for bad in nonsquare:
        _rejected(lambda b=bad: m.exact_det(b))
        _rejected(lambda b=bad: m.dirac_matrix(b))
    # square exact inputs still accepted; 0x0 det is the empty product 1
    assert m.exact_det([]) == F(1)
    assert m.dirac_matrix([]) == []
    assert m.exact_det([[F(2)]]) == F(2)
    assert m.dirac_matrix([[0, 1], [-1, 0]]) == [[F(0), F(1)], [F(-1), F(0)]]


def test_loop_gauge_endpoints_and_transport_dimensions_rejected():
    ident, swap = (0, 1), (1, 0)
    # inconsistent closed-loop endpoints, one and several transports
    _rejected(lambda: m.gauge_transform_loop([swap], [ident, swap]))
    _rejected(lambda: m.gauge_transform_loop(
        [swap, ident], [ident, swap, swap]))
    _rejected(lambda: m.gauge_transform_loop(
        [swap, ident], [swap, ident, ident]))
    # invalid permutations in transport or gauge position, not just loop
    _rejected(lambda: m.gauge_transform_loop([(0, 0)], [ident, ident]))
    _rejected(lambda: m.gauge_transform_loop([swap], [(0, 0), (0, 0)]))
    _rejected(lambda: m.gauge_transform_loop([swap], [ident, (0, 0)]))
    _rejected(lambda: m.loop_holonomy([swap, (0, 0)]))     # later transport
    _rejected(lambda: m.perm_compose((0, 0), swap))        # second invalid
    _rejected(lambda: m.perm_compose(swap, (0, 0)))        # first invalid
    # dimension disagreement between transports and gauges
    _rejected(lambda: m.gauge_transform_loop([swap, (0, 1, 2)],
                                             [ident, ident, ident]))
    _rejected(lambda: m.gauge_transform_loop([swap], [(0, 1, 2), (0, 1, 2)]))
    _rejected(lambda: m.gauge_transform_loop([swap, swap], [ident, ident]))
    _rejected(lambda: m.gauge_transform_loop([swap], [ident, ident, ident]))
    # consistent endpoints still accepted and conjugate as claimed
    out = m.gauge_transform_loop([swap], [swap, swap])
    assert m.loop_holonomy(out) == swap


def test_missing_vertices_invalid_roots_and_disconnected_rejected():
    from decimal import Decimal
    delta = (F(1), F(1), F(1))
    # disconnected spanning graph: InvalidExactInput, not plain ValueError
    _rejected(lambda: m.spanning_tree_potentials([0, 1, 2], [(0, 1)], (F(1),), 0))
    _rejected(lambda: m.spanning_tree_potentials([0, 1], [], (), 0))
    _rejected(lambda: m.spanning_tree_potentials([], [], (), 0))
    # invalid roots: absent, and aliasing/non-exact label types
    for bad_root in (9, True, 0.0, Decimal(0), 0j, "0", None, [0]):
        _rejected(lambda r=bad_root: m.spanning_tree_potentials(
            range(3), TRI_EDGES, delta, r))
    # aliasing vertex labels refused wherever vertices are named
    for bad_v in (True, 0.0, Decimal(0), 0j):
        _rejected(lambda v=bad_v: m.d0([(v, 1)], {0: 0, 1: 0}))
        _rejected(lambda v=bad_v: m.d0(TRI_EDGES, {v: 0, 1: 0, 2: 0}))
        _rejected(lambda v=bad_v: m.cycle_holonomy(TRI_EDGES, delta, (v, 1, 2)))
        _rejected(lambda v=bad_v: m.d1_triangle(TRI_EDGES, delta, (v, 1, 2)))
    # missing alpha vertex in the primal/dual certificate checker
    _rejected(lambda: m.check_l1_certificate(
        TRI_EDGES, delta, {0: 0, 1: 0}, delta))
    _rejected(lambda: m.check_l1_certificate(
        [(0, 1), (1, 2), (2, 0), (0, 1)], (F(1),) * 4,
        {0: 0, 1: 0, 2: 0}, (F(1),) * 4))              # duplicate edge
    # cochain containers of the wrong kind are not sequences/mappings
    _rejected(lambda: m.d0(TRI_EDGES, (0, 0, 0)))       # alpha not a mapping
    _rejected(lambda: m.triangle_l1_min_cost({0: 1, 1: 1, 2: 1}))
    _rejected(lambda: m.triangle_l1_min_cost("111"))
    _rejected(lambda: m.triangle_l1_certificate((1, 1)))       # short delta
    _rejected(lambda: m.triangle_l1_certificate((1, 1, 1, 1)))  # long delta
    # positive controls: single-vertex spanning tree, string labels
    alpha, res = m.spanning_tree_potentials([0], [], (), 0)
    assert alpha == {0: F(0)} and res == ()
    assert m.d0([("a", "b")], {"a": 1, "b": 4}) == (F(3),)


def test_exact_rational_only_at_remaining_entry_points():
    from decimal import Decimal
    delta = (F(1), F(1), F(1))
    alpha = {0: F(0), 1: F(0), 2: F(0)}
    f = m.su2_structure()
    for bad in (1.0, True, Decimal(1), 1 + 0j, "1", None):
        _rejected(lambda b=bad: m.d1_triangle(TRI_EDGES, (b, 1, 1), (0, 1, 2)))
        _rejected(lambda b=bad: m.cycle_holonomy(TRI_EDGES, (b, 1, 1), (0, 1, 2)))
        _rejected(lambda b=bad: m.check_l1_certificate(
            TRI_EDGES, delta, {0: b, 1: 0, 2: 0}, delta))
        _rejected(lambda b=bad: m.l1_repair_cost_bruteforce(
            TRI_EDGES, range(3), (b, 1, 1), 2))
        _rejected(lambda b=bad: m.triangle_l1_certificate((b, 1, 1)))
        _rejected(lambda b=bad: m.bracket(f, (1, 0, 0), (b, 0, 0)))
        _rejected(lambda b=bad: m.is_antisymmetric([[[b]]]))
        _rejected(lambda b=bad: m.satisfies_jacobi([[[b]]]))
        _rejected(lambda b=bad: m.jacobi_defects([[[b]]]))
        _rejected(lambda b=bad: m.dirac_matrix([[b]]))
        _rejected(lambda b=bad: m.deficit_coeff([F(1, 3), b]))
    # structure-tensor dimension must match the bracket vectors
    _rejected(lambda: m.bracket(f, (1, 0), (0, 1)))            # f is 3^3
    _rejected(lambda: m.bracket([[[F(0)]]], (1, 0, 0), (0, 1, 0)))
    _rejected(lambda: m.bracket(f, (), ()))                    # empty vectors
    _rejected(lambda: m.is_antisymmetric([]))                  # empty tensor
    _rejected(lambda: m.satisfies_jacobi([]))
    # int/Fraction mixtures remain exact at those same entry points
    assert m.bracket(f, (1, 0, 0), (0, F(1, 2), 0)) == (F(0), F(0), F(1, 2))
    assert m.deficit_coeff([F(1, 3)] * 6) == 0


def test_zip_calls_in_module_are_strict():
    # Regression guard: no zip in the mechanism module may truncate.
    import ast
    with open(m.__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    zips = [node for node in ast.walk(tree)
            if isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name) and node.func.id == "zip"]
    assert zips, "expected zip call sites to audit"
    for node in zips:
        strict = [kw for kw in node.keywords if kw.arg == "strict"]
        assert strict and isinstance(strict[0].value, ast.Constant) \
            and strict[0].value.value is True, \
            f"zip at line {node.lineno} lacks strict=True"


def test_flat_not_exact_unfilled_four_cycle():
    # Negative control: 4-edge cycle 01,12,23,30 with NO 2-cell attached,
    # so C^2 = 0, d1 is the zero map, and every 1-cochain is flat.
    # delta = (1,0,0,0) is therefore flat but not exact: exact data has
    # cycle sum 0, the witness has cycle sum 1 (gauge-invariant), and its
    # spanning-tree residuals do not all vanish.  Contrast the filled
    # triangle, where flat (zero holonomy) iff exact.
    cycle_edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    delta = (F(1), F(0), F(0), F(0))
    assert m.cycle_holonomy(cycle_edges, delta, (0, 1, 2, 3)) == F(1)
    # exact => cycle sum 0, for a concrete potential and under gauge shifts
    alpha = {0: F(2), 1: F(-1), 2: F(3), 3: F(5)}
    exact = m.d0(cycle_edges, alpha)
    assert m.cycle_holonomy(cycle_edges, exact, (0, 1, 2, 3)) == 0
    shifted = m.gauge_transform(cycle_edges, delta, alpha)
    assert m.cycle_holonomy(cycle_edges, shifted, (0, 1, 2, 3)) == F(1)
    # not exact: residuals against spanning-tree potentials are nonzero
    # (the single non-tree edge carries the cycle sum, here edge 12)
    _, res = m.spanning_tree_potentials(range(4), cycle_edges, delta, 0)
    assert res == (F(0), F(1), F(0), F(0))
