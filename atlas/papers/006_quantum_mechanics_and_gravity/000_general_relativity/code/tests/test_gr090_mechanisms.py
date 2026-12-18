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
    transports, gauges = perms[:3], perms[3:7]
    gauges = gauges + [gauges[0]]  # closed loop: g3 = g0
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
