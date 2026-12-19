"""Exact finite checks for gr090_mechanisms.  No floats, no GR claim.

Every check is an explicit ``_check(...)`` call that raises, never a
bare ``assert`` statement: ``python -O`` strips assert statements, so
an assert-based suite can silently succeed with all checks disabled.
This file must pass identically under ``python`` and ``python -O``
(and a mutated expectation must fail under both).  Run directly --
``python tests/test_gr090_mechanisms.py`` -- or under a test runner
that collects ``test_*`` functions; the direct runner exits nonzero
on any failure and refuses to report success if it found no tests.
"""
import os
import random
import sys
from fractions import Fraction as F
from itertools import product

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "python"))
import gr090_mechanisms as m  # noqa: E402

TRI_EDGES = [(0, 1), (1, 2), (2, 0)]
SQUARE_EDGES = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]  # + diagonal


def _check(condition, message="check failed"):
    """Explicit check: raises AssertionError, survives ``python -O``."""
    if not condition:
        raise AssertionError(message)


def test_d1_d0_zero_exhaustive_small():
    for vals in product(range(-2, 3), repeat=3):
        alpha = dict(enumerate(F(v) for v in vals))
        _check(m.d1_triangle(TRI_EDGES, m.d0(TRI_EDGES, alpha), (0, 1, 2)) == 0)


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
            _check(before == after)


def test_exact_iff_residuals_vanish():
    # exact cochain: residuals all zero
    alpha = {0: F(1), 1: F(3), 2: F(-2), 3: F(5)}
    delta = m.d0(SQUARE_EDGES, alpha)
    _, res = m.spanning_tree_potentials(range(4), SQUARE_EDGES, delta, 0)
    _check(all(r == 0 for r in res))
    # one obstructed edge: residual is the cycle holonomy, nonzero
    delta2 = list(delta)
    delta2[4] += F(7, 2)  # diagonal 0->2
    _, res2 = m.spanning_tree_potentials(range(4), SQUARE_EDGES, tuple(delta2), 0)
    _check(any(r != 0 for r in res2))
    _check(m.cycle_holonomy(SQUARE_EDGES, tuple(delta2), (0, 1, 2)) == F(-7, 2))


def test_dual_witness_certifies_l1_lower_bound():
    # triangle, delta = (1,1,1): holonomy 3; dual witness certifies >= 1,
    # checked against integer brute force below (not asserted from memory)
    delta = (F(1), F(1), F(1))
    y = (F(1, 3), F(1, 3), F(1, 3))  # in ker(d0^T)? each vertex: +1/3-1/3=0
    bound = m.check_dual_witness(TRI_EDGES, delta, y)
    _check(bound == F(1))
    brute = m.l1_repair_cost_bruteforce(TRI_EDGES, range(3), delta, 3)
    _check(bound <= brute)
    # invalid certificates are refused
    for bad in [(F(1), F(0), F(0)), (F(2), F(2), F(2))]:
        try:
            m.check_dual_witness(TRI_EDGES, delta, bad)
            raise AssertionError("bad witness accepted")
        except ValueError:
            pass
    # exact delta: every dual bound is 0 (no manufactured stickiness)
    delta_exact = m.d0(TRI_EDGES, {0: F(0), 1: F(2), 2: F(5)})
    _check(m.check_dual_witness(TRI_EDGES, delta_exact, y) == 0)


def test_nonabelian_holonomy_conjugates_under_gauge():
    rng = random.Random(35)
    perms = [tuple(rng.sample(range(4), 4)) for _ in range(8)]
    transports, gauges = perms[:3], perms[3:6]
    gauges = gauges + [gauges[0]]  # closed loop: g3 = g0 (4 gauges, 3 edges)
    h = m.loop_holonomy(transports)
    h2 = m.loop_holonomy(m.gauge_transform_loop(transports, gauges))
    conj = m.perm_compose(gauges[0], m.perm_compose(h, m.perm_inverse(gauges[0])))
    _check(h2 == conj)
    # flat loop stays flat under any gauge
    flat = [m.perm_identity(4)] * 3
    _check(m.loop_holonomy(m.gauge_transform_loop(flat, gauges)) == m.perm_identity(4))


def test_regge_deficit_decoupled_from_cochain_curvature():
    # flat vertex: 6 equilateral triangles, deficit 0
    _check(m.deficit_coeff([F(1, 3)] * 6) == 0)
    # Gauss-Bonnet counting (pi-coefficient units): tetra/octa/icosa, chi=2
    for (v, e, f, per) in [(4, 6, 4, 3), (6, 12, 8, 4), (12, 30, 20, 5)]:
        _check(m.regular_triangulation_deficit_total(v, per) == m.gauss_bonnet_coeff(v, e, f) == 4)
    # decoupling witness (R03 fence): same additive curvature, different
    # declared-angle deficit -- they are different data, not identical.
    delta = (F(1), F(0), F(0))
    _check(m.d1_triangle(TRI_EDGES, delta, (0, 1, 2)) == 1)
    _check(m.deficit_coeff([F(1, 3)] * 6) == 0 != 1)


def test_l1_causal_lattice_scaling_and_propagation():
    for n in range(0, 9):
        _check(m.diamond_count_bruteforce(n) == m.diamond_count_formula(n))
    for n in range(1, 50):
        _, ok = m.diamond_ratio_bounds(n)
        _check(ok)
    # dilation preserves and reflects causality for k > 0 (exhaustive box)
    pts = [(t, x) for t in range(-3, 4) for x in range(-3, 4)]
    for p, q in product(pts, repeat=2):
        for k in (1, 2, 3):
            _check(m.causal_leq(p, q) == m.causal_leq(m.dilate(p, k), m.dilate(q, k)))
    # antisymmetry + transitivity on the box
    for p, q, r in product(pts, repeat=3):
        if m.causal_leq(p, q) and m.causal_leq(q, p):
            _check(p == q)
        if m.causal_leq(p, q) and m.causal_leq(q, r):
            _check(m.causal_leq(p, r))
    # finite propagation: support after s steps is exactly the s-neighbourhood
    _check(m.propagate_support({0}, 3) == set(range(-3, 4)))
    _check(m.propagate_support({0, 10}, 2) == {-2, -1, 0, 1, 2, 8, 9, 10, 11, 12})


def test_constraint_closure_examples_and_counterexample():
    for f in (m.su2_structure(), m.heisenberg_structure()):
        _check(m.is_antisymmetric(f))
        _check(m.satisfies_jacobi(f))
        # self-bracket vanishes; closure: bracket of combos is a combo
        x, y = (F(1), F(2), F(-1)), (F(3), F(0), F(1, 2))
        _check(m.bracket(f, x, x) == (F(0),) * 3)
        _check(m.bracket(f, x, y) == tuple(-v for v in m.bracket(f, y, x)))
    # antisymmetric but non-Jacobi tensor is detected, not waved through
    f = [[[F(0)] * 3 for _ in range(3)] for _ in range(3)]
    f[0][1][0] = F(1); f[1][0][0] = F(-1)   # [e0,e1]=e0
    f[1][2][1] = F(1); f[2][1][1] = F(-1)   # [e1,e2]=e1
    _check(m.is_antisymmetric(f) and not m.satisfies_jacobi(f))


def test_dirac_matrix_parity():
    # odd-size antisymmetric => singular (exact det 0), all small cases
    rng = random.Random(1)
    for n in (1, 3, 5):
        a = [[F(0)] * n for _ in range(n)]
        for i, j in product(range(n), repeat=2):
            if i < j:
                a[i][j] = F(rng.randint(-3, 3), 2)
                a[j][i] = -a[i][j]
        _check(m.exact_det(a) == 0)
    # second-class pair: invertible
    _check(m.exact_det([[F(0), F(1)], [F(-1), F(0)]]) == 1)
    _check(m.exact_det([[F(0), F(2)], [F(-2), F(0)]]) == 4)


def test_tensor_sign_graded_vs_unsigned():
    _check(m.tensor_d_squared_entry(graded=True) == 0)
    _check(m.tensor_d_squared_entry(graded=False) == 2)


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
    _check(m.d0([(0, 1), (1, 0)], {0: F(1), 1: F(4)}) == (F(3), F(-3)))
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
    _check(m.perm_compose((1, 0), (1, 0)) == (0, 1))
    _check(m.loop_holonomy([(1, 2, 0), (1, 0, 2)]) == (0, 2, 1))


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
    _check(m.check_dual_witness(TRI_EDGES, (1, F(1), 1), (1, F(1), 1)) == F(3))
    _check(m.d0(TRI_EDGES, {0: 0, 1: F(3, 2), 2: 2}) == (F(3, 2), F(1, 2), F(-2)))
    # the rejection type is catchable as either ValueError or TypeError
    _check(issubclass(m.InvalidExactInput, ValueError))
    _check(issubclass(m.InvalidExactInput, TypeError))


def test_triangle_l1_exact_min_is_abs_sum():
    # headline certificate: delta=(1,1,1), alpha=0, y=(1,1,1), cost 3.
    # (y=(1/3,1/3,1/3) only certifies 1; it is valid dual, not optimal.)
    _check(m.triangle_l1_min_cost((1, 1, 1)) == F(3))
    _check(m.check_triangle_l1_certificate(
        (1, 1, 1), {0: 0, 1: 0, 2: 0}, (1, 1, 1)) == (F(3), F(3)))
    _check(m.check_triangle_l1_certificate(
        (F(1), F(1), F(1)), (0, 0, 0), (F(1), F(1), F(1)))
        == (F(3), F(3)))
    _check(m.check_dual_witness(TRI_EDGES, (1, 1, 1), (1, 1, 1)) == F(3))
    _rejected(lambda: m.check_triangle_l1_certificate(
        (1, 1, 1), (0, 0, 0), (F(1, 3), F(1, 3), F(1, 3))))
    # exhaustive integer deltas: constructed primal/dual pair attains
    # |sum delta|, and integer brute force (bound 4 covers a shifted
    # optimum) agrees -- so min_alpha ||delta - d0 alpha||_1 = |sum delta|
    for vals in product(range(-2, 3), repeat=3):
        delta = tuple(F(v) for v in vals)
        expected = abs(sum(delta, F(0)))
        _check(m.triangle_l1_min_cost(delta) == expected)
        alpha, y, cost = m.triangle_l1_certificate(delta)
        _check(cost == expected)
        _check(m.check_triangle_l1_certificate(delta, alpha, y) == (expected, expected))
        _check(m.l1_repair_cost_bruteforce(TRI_EDGES, range(3), delta, 4) == expected)
    # exact rational deltas, including negative/zero sums
    for delta in [(F(1, 2), F(-1, 3), F(2)), (F(-1), F(-2), F(0)),
                  (F(3, 4), F(-3, 4), F(0)), (F(0), F(0), F(0)),
                  (F(-5, 2), F(1, 2), F(1, 2))]:
        expected = abs(sum(delta, F(0)))
        alpha, y, cost = m.triangle_l1_certificate(delta)
        _check(cost == m.triangle_l1_min_cost(delta) == expected)
        _check(m.check_triangle_l1_certificate(delta, alpha, y) == (expected, expected))
        # residuals really are (S, 0, 0): primal cost recomputed from d0
        g = m.d0(TRI_EDGES, alpha)
        residuals = tuple(d - x for d, x in zip(delta, g, strict=True))
        _check(residuals == (sum(delta, F(0)), F(0), F(0)))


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
    _check(m.diamond_count_formula(0) == m.diamond_count_bruteforce(0) == 1)
    _check(m.propagate_support({0}, 0) == {0})
    _check(m.dilate((1, -1), 1) == (1, -1))
    _check(m.perm_identity(1) == (0,))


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
    _check(m.exact_det([]) == F(1))
    _check(m.dirac_matrix([]) == [])
    _check(m.exact_det([[F(2)]]) == F(2))
    _check(m.dirac_matrix([[0, 1], [-1, 0]]) == [[F(0), F(1)], [F(-1), F(0)]])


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
    _check(m.loop_holonomy(out) == swap)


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
    _check(alpha == {0: F(0)} and res == ())
    _check(m.d0([("a", "b")], {"a": 1, "b": 4}) == (F(3),))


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
    _check(m.bracket(f, (1, 0, 0), (0, F(1, 2), 0)) == (F(0), F(0), F(1, 2)))
    _check(m.deficit_coeff([F(1, 3)] * 6) == 0)


def test_zip_calls_in_module_are_strict():
    # Regression guard: no zip in the mechanism module may truncate.
    import ast
    with open(m.__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    zips = [node for node in ast.walk(tree)
            if isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name) and node.func.id == "zip"]
    _check(zips, "expected zip call sites to audit")
    for node in zips:
        strict = [kw for kw in node.keywords if kw.arg == "strict"]
        _check(strict and isinstance(strict[0].value, ast.Constant)
               and strict[0].value.value is True,
               f"zip at line {node.lineno} lacks strict=True")


def test_flat_not_exact_unfilled_four_cycle():
    # Negative control: 4-edge cycle 01,12,23,30 with NO 2-cell attached,
    # so C^2 = 0, d1 is the zero map, and every 1-cochain is flat.
    # delta = (1,0,0,0) is therefore flat but not exact: exact data has
    # cycle sum 0, the witness has cycle sum 1 (gauge-invariant), and its
    # spanning-tree residuals do not all vanish.  Contrast the filled
    # triangle, where flat (zero holonomy) iff exact.
    cycle_edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    delta = (F(1), F(0), F(0), F(0))
    _check(m.cycle_holonomy(cycle_edges, delta, (0, 1, 2, 3)) == F(1))
    # exact => cycle sum 0, for a concrete potential and under gauge shifts
    alpha = {0: F(2), 1: F(-1), 2: F(3), 3: F(5)}
    exact = m.d0(cycle_edges, alpha)
    _check(m.cycle_holonomy(cycle_edges, exact, (0, 1, 2, 3)) == 0)
    shifted = m.gauge_transform(cycle_edges, delta, alpha)
    _check(m.cycle_holonomy(cycle_edges, shifted, (0, 1, 2, 3)) == F(1))
    # not exact: residuals against spanning-tree potentials are nonzero
    # (the single non-tree edge carries the cycle sum, here edge 12)
    _, res = m.spanning_tree_potentials(range(4), cycle_edges, delta, 0)
    _check(res == (F(0), F(1), F(0), F(0)))


# ----------------- simplicial vs directed edges, vertices (PR1529 final)
def test_simplicial_vs_directed_antiparallel_edges():
    # Independent directed antiparallel edges: each entry is positional
    # and unrelated to the other (2 and 3, not negations of each other).
    directed = [(0, 1), (1, 0)]
    delta = (F(2), F(3))
    _check(m.directed_edges(directed) == ((0, 1), (1, 0)))
    _check(m.d0(directed, {0: F(1), 1: F(4)}) == (F(3), F(-3)))
    # dual/primal L1 machinery is directed-regime: y=(1,1) is balanced
    # (each vertex sees one head +1 and one tail -1) and certifies 5.
    _check(m.check_dual_witness(directed, delta, (F(1), F(1))) == F(5))
    _check(m.check_l1_certificate(
        directed, delta, {0: F(0), 1: F(0)}, (F(1), F(1))) == (F(5), F(5)))
    # not exact: exact directed data would need delta[1] == -delta[0];
    # the spanning-tree residual on the second edge is 2 + 3 = 5.
    _, res = m.spanning_tree_potentials([0, 1], directed, delta, 0)
    _check(res == (F(0), F(5)))
    _, res_exact = m.spanning_tree_potentials(
        [0, 1], directed, (F(2), F(-2)), 0)
    _check(res_exact == (F(0), F(0)))
    # The same pair is NOT one oriented simplicial edge: every
    # simplicial entry point refuses it instead of picking a side.
    _rejected(lambda: m.simplicial_edges(directed))
    _rejected(lambda: m.cycle_holonomy(directed, delta, (0, 1)))
    _rejected(lambda: m.simplicial_edge_value(directed, delta, (0, 1)))
    _rejected(lambda: m.d1_triangle(
        [(0, 1), (1, 0), (1, 2), (2, 0)],
        (F(1), F(1), F(1), F(1)), (0, 1, 2)))
    # self-loops likewise: directed only, no simplicial orientation.
    _check(m.directed_edges([(0, 0)]) == ((0, 0),))
    _rejected(lambda: m.simplicial_edges([(0, 0)]))
    _rejected(lambda: m.cycle_holonomy([(0, 0)], (F(7),), (0, 0)))
    # one simplicial edge, read in either stated orientation: reversal
    # negates, it does not select a second independent entry.
    _check(m.simplicial_edges([(0, 1)]) == ((0, 1),))
    _check(m.simplicial_edge_value([(0, 1)], (F(2),), (0, 1)) == F(2))
    _check(m.simplicial_edge_value([(0, 1)], (F(2),), (1, 0)) == F(-2))
    _rejected(lambda: m.simplicial_edge_value([(0, 1)], (F(2),), (0, 2)))
    _rejected(lambda: m.simplicial_edge_value([(0, 1)], (F(2), F(3)), (0, 1)))
    # a two-vertex vertex-cycle over one simplicial edge backtracks to
    # 0; it must not be read as the two-edge directed cycle (2 + 3).
    _check(m.cycle_holonomy([(0, 1)], (F(2),), (0, 1)) == F(0))


def test_orientation_reversal_is_explicit():
    _check(m.reverse_edge((0, 1)) == (1, 0))
    _check(m.reverse_edge(m.reverse_edge((0, 1))) == (0, 1))
    _check(m.reverse_edge(("a", (1, "b"))) == ((1, "b"), "a"))
    _rejected(lambda: m.reverse_edge((0, 0)))        # loop: reverse is itself
    _rejected(lambda: m.reverse_edge((True, 1)))     # aliasing label
    _rejected(lambda: m.reverse_edge(((True,), 1)))  # compound aliasing label
    _rejected(lambda: m.reverse_edge((0,)))          # arity
    _rejected(lambda: m.reverse_edge((0, 1, 2)))
    # Reversing a stated orientation AND negating its cochain entry
    # preserves the cycle holonomy; reversing without negating does not
    # (negative control: the sign is carried by the orientation).
    delta = (F(1), F(2), F(3))
    _check(m.cycle_holonomy(TRI_EDGES, delta, (0, 1, 2)) == F(6))
    _check(m.cycle_holonomy(TRI_EDGES, delta, (0, 2, 1)) == F(-6))
    flipped = [(1, 0), (1, 2), (2, 0)]
    _check(m.cycle_holonomy(
        flipped, (F(-1), F(2), F(3)), (0, 1, 2)) == F(6))
    _check(m.cycle_holonomy(
        flipped, delta, (0, 1, 2)) == F(4))
    # d1_triangle uses signed incidence, matching cycle_holonomy and
    # simplicial_edge_value: reversing a stored edge and negating its value
    # leaves curvature unchanged.
    _check(m.d1_triangle(
        flipped, (F(-1), F(2), F(3)), (0, 1, 2)) == F(6))
    _check(m.d1_triangle(
        [(0, 1), (1, 2), (0, 2)], (F(1), F(2), F(3)), (0, 1, 2)) == F(0))
    _check(m.d1_triangle(
        TRI_EDGES, delta, (0, 1, 2)) == F(6))
    # Missing boundary edge (in either orientation) is still rejected.
    _rejected(lambda: m.d1_triangle(
        [(0, 1), (1, 2)], (F(1), F(2)), (0, 1, 2)))
    _check(m.simplicial_edge_value(TRI_EDGES, delta, (1, 0)) == F(-1))


def test_d1_triangle_orientation_invariance_gauge_and_nilpotency():
    from itertools import product
    base_edges = ((0, 1), (1, 2), (2, 0))
    base_delta = (F(5, 2), F(-3, 4), F(7, 3))
    expected = sum(base_delta)
    alpha = {0: F(2), 1: F(-5, 3), 2: F(11, 7)}
    for flips in product((False, True), repeat=3):
        edges = tuple((v, u) if fl else (u, v) for (u, v), fl in zip(base_edges, flips))
        oriented_delta = tuple(-d if fl else d for d, fl in zip(base_delta, flips))
        _check(m.d1_triangle(edges, oriented_delta, (0, 1, 2)) == expected)
        _check(m.d1_triangle(edges, m.d0(edges, alpha), (0, 1, 2)) == F(0))
        shifted = m.gauge_transform(edges, oriented_delta, alpha)
        _check(m.d1_triangle(edges, shifted, (0, 1, 2)) == expected)
        _check(m.d1_triangle(edges, oriented_delta, (0, 2, 1)) == -expected)


def test_two_edge_directed_cycle_explicit_steps():
    directed = [(0, 1), (1, 0)]
    delta = (F(2), F(3))
    # The two-edge directed cycle, named edge by edge: 2 + 3.
    _check(m.edge_cycle_holonomy(
        directed, delta, [(0, 1), (1, 1)]) == F(5))
    # Backtracking on one named edge, and the fully reversed cycle.
    _check(m.edge_cycle_holonomy(
        directed, delta, [(0, 1), (0, -1)]) == F(0))
    _check(m.edge_cycle_holonomy(
        directed, delta, [(1, -1), (0, -1)]) == F(-5))
    # A directed self-loop: the explicit sign, not the pair, flips it.
    _check(m.edge_cycle_holonomy([(0, 0)], (F(7),), [(0, 1)]) == F(7))
    _check(m.edge_cycle_holonomy([(0, 0)], (F(7),), [(0, -1)]) == F(-7))
    # Negative controls: discontinuous, open, empty, bad index/sign.
    _rejected(lambda: m.edge_cycle_holonomy(
        directed, delta, [(0, 1), (0, 1)]))     # ends 1, next starts 0
    _rejected(lambda: m.edge_cycle_holonomy(
        directed, delta, [(1, 1), (1, 1)]))
    _rejected(lambda: m.edge_cycle_holonomy(
        directed, delta, [(0, 1)]))             # open: ends 1, starts 0
    _rejected(lambda: m.edge_cycle_holonomy(directed, delta, []))
    for bad_index in (2, -1, True, 1.0, "0", None):
        _rejected(lambda b=bad_index: m.edge_cycle_holonomy(
            directed, delta, [(b, 1), (1, 1)]))
    for bad_sign in (0, 2, -2, True, -1.0, "+1", None):
        _rejected(lambda b=bad_sign: m.edge_cycle_holonomy(
            directed, delta, [(0, b), (1, 1)]))
    for bad_step in ((0,), (0, 1, 1), "01", 0, None):
        _rejected(lambda b=bad_step: m.edge_cycle_holonomy(
            directed, delta, [b, (1, 1)]))
    _rejected(lambda: m.edge_cycle_holonomy(
        directed, (F(2),), [(0, 1), (1, 1)]))           # short delta
    _rejected(lambda: m.edge_cycle_holonomy(
        directed, (2.0, F(3)), [(0, 1), (1, 1)]))       # float delta
    _rejected(lambda: m.edge_cycle_holonomy(
        [(0, 1), (0, 1)], delta, [(0, 1), (1, -1)]))   # duplicate edge


def test_compound_vertex_labels_aliasing_int_rejected():
    from decimal import Decimal

    class AliasInt:
        """Custom label aliasing vertex 1 via Python equality/hash."""
        def __eq__(self, other):
            return isinstance(other, int) and other == 1
        def __hash__(self):
            return hash(1)

    class EqualsEverything:
        def __eq__(self, other):
            return True
        def __hash__(self):
            return 0

    class Exploding:
        """Equality/hash/repr must never be invoked by validation."""
        def __eq__(self, other):
            raise RuntimeError("eq invoked")
        def __hash__(self):
            raise RuntimeError("hash invoked")
        def __repr__(self):
            raise RuntimeError("repr invoked")

    class IntSub(int):
        pass

    class StrSub(str):
        pass

    class TupleSub(tuple):
        pass

    _check(AliasInt() == 1 and hash(AliasInt()) == hash(1))
    _check((True,) == (1,) and (1.0,) == (1,))
    _check(frozenset({True}) == frozenset({1}))
    bad_labels = [
        True, 1.0, 1 + 0j, Decimal(1), F(1), F(2, 2),  # alias int 1
        AliasInt(), EqualsEverything(), Exploding(),   # custom eq/hash
        IntSub(1), StrSub("a"), TupleSub((1,)),        # subclasses
        (True,), (1.0,), ((True,),), (F(1),), ("a", True), ((1, 1.0),),
        frozenset({True}), frozenset({(1.0,)}),        # compound aliasing
        None, object(), [1], {1: 0}, {1, 2},           # non-labels
    ]
    for bad in bad_labels:
        _rejected(lambda b=bad: m.d0([(b, 2)], {1: F(0), 2: F(0)}))
        _rejected(lambda b=bad: m.spanning_tree_potentials(
            [1, b, 2], [(1, 2)], (F(1),), 1))
        _rejected(lambda b=bad: m.cycle_holonomy(
            TRI_EDGES, (F(1),) * 3, (b, 1, 2)))
        _rejected(lambda b=bad: m.spanning_tree_potentials(
            range(3), TRI_EDGES, (F(1),) * 3, b))
    # hashable bad labels are also refused as alpha keys (the dict keeps
    # the first-inserted key object, so the alias label is what is seen)
    for bad in bad_labels:
        try:
            hash(bad)
        except Exception:
            continue
        _rejected(lambda b=bad: m.d0(TRI_EDGES, {b: F(0), 1: F(0), 2: F(0)}))
    # alias pairs presented together in a vertex list are refused, not
    # collapsed by the duplicate check into one vertex
    for pair in ([1, True], [1, 1.0], [1, F(1)], [(1,), (True,)],
                 [frozenset({1}), frozenset({True})], [(1, "a"), (1, "a")]):
        _rejected(lambda p=pair: m.spanning_tree_potentials(
            p, [], (), p[0]))
    # excessive compound nesting is refused, ordinary nesting is fine
    deep = 1
    for _ in range(70):
        deep = (deep,)
    _rejected(lambda: m.d0([(deep, 2)], {2: F(0)}))
    shallow = 1
    for _ in range(10):
        shallow = (shallow,)
    _check(m.d0([(shallow, 2)], {shallow: F(0), 2: F(5)}) == (F(5),))
    # Positive controls: exact compound labels, and labels that merely
    # look alike across exact types stay distinct vertices.
    verts = [(1, "a"), (1, "b"), (2, "a")]
    edges = [((1, "a"), (1, "b")), ((1, "b"), (2, "a")),
             ((2, "a"), (1, "a"))]
    alpha = {(1, "a"): F(0), (1, "b"): F(3), (2, "a"): F(10)}
    _check(m.d0(edges, alpha) == (F(3), F(7), F(-10)))
    _check(m.cycle_holonomy(
        edges, (F(3), F(7), F(-10)), tuple(verts)) == F(0))
    _check(m.d0([(frozenset({1, 2}), frozenset({1, 3}))],
                {frozenset({1, 2}): F(1), frozenset({1, 3}): F(4)})
           == (F(3),))
    mixed = [1, "1", (1,), b"1"]
    mixed_edges = [(1, "1"), ("1", (1,)), ((1,), b"1")]
    _check(m.d0(mixed_edges,
                {1: F(0), "1": F(1), (1,): F(2), b"1": F(4)})
           == (F(1), F(1), F(2)))
    _, res = m.spanning_tree_potentials(
        mixed, mixed_edges, (F(1), F(1), F(2)), 1)
    _check(res == (F(0), F(0), F(0)))


def test_primal_dual_headline_certificate_exact():
    # delta=(1,1,1), y=(1,1,1), alpha=0 on the oriented triangle:
    # dual feasibility, primal cost 3, dual bound 3, all exact Fraction.
    delta = (1, 1, 1)
    y = (1, 1, 1)
    alpha = {0: 0, 1: 0, 2: 0}
    # dual feasibility recomputed independently: balance at each vertex
    # (sum over heads minus sum over tails) is 0 and ||y||_inf <= 1
    for v in (0, 1, 2):
        balance = sum((F(y[i]) for i, (t, h) in enumerate(TRI_EDGES)
                       if h == v), F(0)) \
            - sum((F(y[i]) for i, (t, h) in enumerate(TRI_EDGES)
                   if t == v), F(0))
        _check(balance == F(0) and type(balance) is F)
    _check(all(abs(F(yi)) <= 1 for yi in y))
    bound = m.check_dual_witness(TRI_EDGES, delta, y)
    _check(bound == F(3) and type(bound) is F)
    # primal cost recomputed from residuals delta - d0(alpha) = delta
    residuals = tuple(F(d) - g for d, g in
                      zip(delta, m.d0(TRI_EDGES, alpha), strict=True))
    _check(residuals == (F(1), F(1), F(1)))
    primal = sum((abs(r) for r in residuals), F(0))
    _check(primal == F(3) and type(primal) is F)
    # equality of primal and dual certifies alpha optimal, minimum 3
    for result in (m.check_l1_certificate(TRI_EDGES, delta, alpha, y),
                   m.check_triangle_l1_certificate(delta, alpha, y),
                   m.check_triangle_l1_certificate(delta, (0, 0, 0), y)):
        _check(result == (F(3), F(3)))
        _check(all(type(v) is F for v in result))
    # negative controls: infeasible y, ||y||_inf > 1, suboptimal alpha
    # (primal 5 != dual 3), and float entries are never coerced
    _rejected(lambda: m.check_dual_witness(TRI_EDGES, delta, (1, 1, -1)))
    _rejected(lambda: m.check_dual_witness(TRI_EDGES, delta, (2, 2, 2)))
    _rejected(lambda: m.check_l1_certificate(
        TRI_EDGES, delta, {0: 0, 1: 2, 2: 0}, y))
    _rejected(lambda: m.check_triangle_l1_certificate(
        (1.0, 1, 1), alpha, y))
    _rejected(lambda: m.check_triangle_l1_certificate(
        delta, alpha, (1.0, 1, 1)))
    _rejected(lambda: m.check_triangle_l1_certificate(
        delta, {0: 0.0, 1: 0, 2: 0}, y))


def test_explicit_checks_cannot_be_disabled_by_optimized_mode():
    # _check raises explicitly, so it fires under python -O as well;
    # a bare assert statement would be stripped there and this suite
    # could silently succeed with every check disabled.
    _check(True)
    try:
        _check(False, "deliberate failure")
    except AssertionError:
        pass
    else:
        raise AssertionError("_check(False) did not raise")
    # regression guard: no bare assert statements anywhere in this file
    import ast
    with open(__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    asserts = [node for node in ast.walk(tree)
               if isinstance(node, ast.Assert)]
    _check(not asserts,
           f"bare assert statements at lines "
           f"{[node.lineno for node in asserts]}: use _check")


def _run_all():
    """Direct runner: every test_* function, nonzero exit on failure."""
    tests = [(name, obj) for name, obj in list(globals().items())
             if name.startswith("test_") and callable(obj)]
    if not tests:
        print("no tests found; refusing to report success",
              file=sys.stderr)
        return 2
    failures = 0
    for name, fn in tests:
        try:
            fn()
        except Exception as exc:  # noqa: BLE001 - report and continue
            failures += 1
            print(f"FAIL {name}: {type(exc).__name__}: {exc}")
        else:
            print(f"PASS {name}")
    print(f"{len(tests) - failures}/{len(tests)} tests passed")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(_run_all())
