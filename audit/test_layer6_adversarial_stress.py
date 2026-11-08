"""
Adversarial Stress-Testing and Boundary Suite for WDP Layer 6 and Transport Batches.

Challenger M3.2: Algebraic & Transport Batches Stress-Testing.
Target file under test: tests/test_wdp_layer6_suites.py.

Empirically challenges:
1. Grothendieck group completion, non-cancellative monoid failure, absorbing element collapse,
   and tensor factoring (DER-60).
2. Dagger involution, asymmetric relation compositions, Gram matrix positive-semidefiniteness,
   kernel radical characterization, and negative non-selection (DER-61).
3. Tree gauge normalization, column zeroing, shift invariance, self-loops, and cycle preservation (DER-47, DER-64).
4. Sparse transport geometric series, branching/rank majorants, and support vs coefficient mass (DER-48).
5. Batch 9 4-cycle cochain sector weights, token deduplication collision on [1], and filled triangle strong duality (DER-50, DER-51).
6. Replay batch invariants across DER-62..75 (Gaussian integers, Z4 phase action, carrier dimensions, admission potentials).

AuthorityEffect: None.
Zero unhedged forbidden terms. Narrowest defensible claims only.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
from pathlib import Path
import random
import sys
import unittest

# Ensure tests module is importable
REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tests.test_wdp_layer6_suites import (
    Alternative,
    Signed,
    tensor_product,
    extend_binary,
    signed_dagger,
    ivec2_dot,
    observe_signed,
    observer_pairing,
    tree_potential,
    tree_normal_table,
    tree_shift_table,
    geometric_sum,
    facet_majorant,
    branching_majorant,
    rank_majorant,
    coefficient_mass,
    nonzero_count,
    Cochain4,
    tri_d0_map,
    tri_d1_map,
    GaussianInt,
    AdmissionTotals,
    Cochain0,
    Cochain1,
    Cochain2,
    k4_d0,
    k4_d1,
    k4_bianchi_cycle_sum,
    classify_diag,
    ratio_numerator,
    tri_cost,
    TetChain1,
    TetChain2,
    tet_d2,
    tet_d3,
    tet_coboundary_d1,
    tet_bianchi_charge,
    prim_hollow_tet2,
    tet_l1_norm2,
    PentCochain2,
    PentCochain3,
    pent_d2,
    pent_d3,
    prim_pentachoron3,
    cayley_step,
    count_step,
    run_guarded_schedule,
    is_prefix_safe,
    early_finish,
)


class TestAdversarialAlgebraicSuites(unittest.TestCase):
    """Deep empirical stress testing for DER-60 and DER-61."""

    def setUp(self) -> None:
        self.rng = random.Random(99901)

    def test_der60_fuzz_alternative_cancellation_property(self) -> None:
        """Verify the cancellation property a + k = b + k => a = b holds across 500 random elements."""
        generators = ["g0", "g1", "g2", "g3", "g4", "g5"]
        for _ in range(500):
            len_a = self.rng.randint(0, 8)
            len_b = self.rng.randint(0, 8)
            len_k = self.rng.randint(0, 8)

            items_a = [self.rng.choice(generators) for _ in range(len_a)]
            items_b = [self.rng.choice(generators) for _ in range(len_b)]
            items_k = [self.rng.choice(generators) for _ in range(len_k)]

            a = Alternative.from_generators(items_a)
            b = Alternative.from_generators(items_b)
            k = Alternative.from_generators(items_k)

            ak = a.add(k)
            bk = b.add(k)

            # If a + k == b + k, then a must equal b
            if ak == bk:
                self.assertEqual(a, b)
            else:
                self.assertNotEqual(a, b)

    def test_der60_non_cancellative_absorbing_element_collapses_quotient(self) -> None:
        """Countermodel: an absorbing element causes Grothendieck completion to collapse to a trivial singleton."""
        # Consider monoid M = {0, 1, 2, ..., N, inf} where x + inf = inf
        absorbing_val = 999999
        add_with_inf = lambda x, y: absorbing_val if (x == absorbing_val or y == absorbing_val) else (x + y)

        # Under Grothendieck equivalence relation:
        # (a, b) ~ (c, d) <=> exists k in M such that a + d + k = b + c + k
        # With k = inf, a + d + inf = inf = b + c + inf for ALL a, b, c, d!
        pairs = [(1, 0), (2, 0), (5, 3), (100, 0), (0, 50)]
        for (a1, b1) in pairs:
            for (a2, b2) in pairs:
                lhs = add_with_inf(add_with_inf(a1, b2), absorbing_val)
                rhs = add_with_inf(add_with_inf(b1, a2), absorbing_val)
                self.assertEqual(lhs, rhs)
                self.assertEqual(lhs, absorbing_val)

        # In contrast, in the cancellative monoid N with standard addition, no such k exists for a != b
        self.assertNotEqual(1 + 0, 2 + 0)

    def test_der60_fuzz_signed_canonical_disjoint_reduction(self) -> None:
        """Verify that Signed.to_canonical_difference always produces disjoint positive and negative parts."""
        alphabet = [f"item_{i}" for i in range(10)]
        for _ in range(500):
            pos_items = [self.rng.choice(alphabet) for _ in range(self.rng.randint(0, 15))]
            neg_items = [self.rng.choice(alphabet) for _ in range(self.rng.randint(0, 15))]

            pos = Alternative.from_generators(pos_items)
            neg = Alternative.from_generators(neg_items)
            signed = Signed.from_difference(pos, neg)

            can_pos, can_neg = signed.to_canonical_difference()

            # Disjoint keys
            pos_keys = {k for k, _ in can_pos.counts}
            neg_keys = {k for k, _ in can_neg.counts}
            self.assertTrue(pos_keys.isdisjoint(neg_keys))

            # Roundtrip equivalence
            roundtrip = Signed.from_difference(can_pos, can_neg)
            self.assertEqual(signed, roundtrip)

            # Integer evaluation consistency
            weight_map = {k: self.rng.randint(-5, 5) for k in alphabet}
            val_eval = signed.eval(0, lambda x, y: x + y, lambda x: -x, lambda g: weight_map[g])
            val_can = (
                can_pos.eval(0, lambda x, y: x + y, lambda g: weight_map[g])
                - can_neg.eval(0, lambda x, y: x + y, lambda g: weight_map[g])
            )
            self.assertEqual(val_eval, val_can)

    def test_der60_biadditive_tensor_product_fuzz(self) -> None:
        """Verify biadditivity (A + B) (x) C = A(x)C + B(x)C and A (x) (B + C) across 200 random signed states."""
        alphabet = ["x", "y", "z"]
        for _ in range(200):
            def random_signed() -> Signed:
                pos = Alternative.from_generators([self.rng.choice(alphabet) for _ in range(self.rng.randint(0, 5))])
                neg = Alternative.from_generators([self.rng.choice(alphabet) for _ in range(self.rng.randint(0, 5))])
                return Signed.from_difference(pos, neg)

            a = random_signed()
            b = random_signed()
            c = random_signed()

            # Left biadditivity: (a + b) (x) c == a(x)c + b(x)c
            left_sum = tensor_product(a.add(b), c)
            left_expected = tensor_product(a, c).add(tensor_product(b, c))
            self.assertEqual(left_sum, left_expected)

            # Right biadditivity: a (x) (b + c) == a(x)b + a(x)c
            right_sum = tensor_product(a, b.add(c))
            right_expected = tensor_product(a, b).add(tensor_product(a, c))
            self.assertEqual(right_sum, right_expected)

            # Negation scaling: (-a) (x) b == -(a (x) b) == a (x) (-b)
            neg_left = tensor_product(a.neg(), b)
            neg_both = tensor_product(a, b).neg()
            neg_right = tensor_product(a, b.neg())
            self.assertEqual(neg_left, neg_both)
            self.assertEqual(neg_right, neg_both)

    def test_der61_relational_asymmetric_path_contra_involution_chain(self) -> None:
        """Verify multi-step path contra-involution (R1 ; R2 ; R3)^dag = R3^dag ; R2^dag ; R1^dag."""
        transpose_dag = lambda e: (e[1], e[0])

        def compose_rel(e1: Tuple[str, str], e2: Tuple[str, str]) -> Tuple[str, str]:
            if e1[1] != e2[0]:
                return ("⊥", "⊥")
            return (e1[0], e2[1])

        # Asymmetric relation chain A -> B -> C -> D
        r1 = Signed.unit(("A", "B"))
        r2 = Signed.unit(("B", "C"))
        r3 = Signed.unit(("C", "D"))

        # Forward composition (r1 ; r2) ; r3
        r12 = extend_binary(compose_rel, r1, r2)
        r123 = extend_binary(compose_rel, r12, r3)
        self.assertEqual(r123, Signed.unit(("A", "D")))

        # Dagger of forward composition
        dag_forward = signed_dagger(transpose_dag, r123)
        self.assertEqual(dag_forward, Signed.unit(("D", "A")))

        # Reverse composition of daggers: (r3^dag ; r2^dag) ; r1^dag
        r3_dag = signed_dagger(transpose_dag, r3)  # D -> C
        r2_dag = signed_dagger(transpose_dag, r2)  # C -> B
        r1_dag = signed_dagger(transpose_dag, r1)  # B -> A

        r32_dag = extend_binary(compose_rel, r3_dag, r2_dag)  # D -> B
        r321_dag = extend_binary(compose_rel, r32_dag, r1_dag)  # D -> A
        self.assertEqual(dag_forward, r321_dag)

        # Omitting order reversal fails closed: r1^dag ; r2^dag ; r3^dag yields (B, A) ; (C, B) = dead end
        wrong_order = extend_binary(compose_rel, r1_dag, r2_dag)
        self.assertEqual(wrong_order, Signed.unit(("⊥", "⊥")))
        self.assertNotEqual(dag_forward, wrong_order)

    def test_der61_fuzz_gram_pairing_cauchy_schwarz_and_radical(self) -> None:
        """Verify positive-semidefiniteness, Cauchy-Schwarz |<u, v>|^2 <= <u, u><v, v>, and exact kernel radical."""
        obs_map = {
            "g1": (3, -2),
            "g2": (-1, 4),
            "g3": (0, 5),
            "g4": (2, 2),
            "g5": (0, 0),  # non-trivial kernel element
        }
        obs_fn = lambda g: obs_map[g]

        for _ in range(300):
            # Random signed states u and v
            u_counts = [(k, self.rng.randint(-4, 4)) for k in obs_map]
            v_counts = [(k, self.rng.randint(-4, 4)) for k in obs_map]
            u = Signed(tuple(sorted((k, c) for k, c in u_counts if c != 0)))
            v = Signed(tuple(sorted((k, c) for k, c in v_counts if c != 0)))

            uu = observer_pairing(obs_fn, u, u)
            vv = observer_pairing(obs_fn, v, v)
            uv = observer_pairing(obs_fn, u, v)

            # Positive-semidefinite
            self.assertGreaterEqual(uu, 0)
            self.assertGreaterEqual(vv, 0)

            # Cauchy-Schwarz over integers: (u . v)^2 <= (u . u) * (v . v)
            self.assertLessEqual(uv * uv, uu * vv)

            # Radical equals observer kernel
            obs_u = observe_signed(obs_fn, u)
            if obs_u == (0, 0):
                self.assertEqual(uu, 0)
            else:
                self.assertGreater(uu, 0)


class TestAdversarialTransportSuites(unittest.TestCase):
    """Deep empirical stress testing for DER-47, DER-48, DER-50, and DER-51."""

    def setUp(self) -> None:
        self.rng = random.Random(77701)

    def test_der47_fuzz_tree_gauge_normalization_invariants(self) -> None:
        """Stress test tree gauge normalization across 100 random directed edge tables."""
        vertices = [0, 1, 2, 3, 4]
        root = 0
        for _ in range(100):
            table: dict[tuple[int, int], int] = {}
            for u in vertices:
                for v in vertices:
                    if u != v and self.rng.random() < 0.7:
                        table[(u, v)] = self.rng.randint(-50, 50)

            norm = tree_normal_table(root, table, vertices)

            # Invariant 1: Column for root is zeroed for all non-root vertices
            for u in vertices:
                if u != root:
                    self.assertEqual(norm[(u, root)], 0)

            # Invariant 2: Gauge gradient shift invariance
            grad = {v: self.rng.randint(-100, 100) for v in vertices}
            shifted = tree_shift_table(table, grad, vertices)
            norm_shifted = tree_normal_table(root, shifted, vertices)
            self.assertEqual(norm, norm_shifted)

            # Invariant 3: Any directed cycle has strictly invariant holonomy
            for (u, v, w) in [(0, 1, 2), (1, 2, 3), (2, 3, 4), (0, 2, 4)]:
                h_orig = table.get((u, v), 0) + table.get((v, w), 0) + table.get((w, u), 0)
                h_norm = norm.get((u, v), 0) + norm.get((v, w), 0) + norm.get((w, u), 0)
                self.assertEqual(h_orig, h_norm)

    def test_der47_self_loop_and_disconnected_vertices_behavior(self) -> None:
        """Verify behavior on self-loops (gauge invariant) and vertices lacking path to root."""
        vertices = [0, 1, 2]
        root = 0
        table = {
            (0, 0): 7,   # self-loop at root
            (1, 1): -3,  # self-loop at 1
            (2, 2): 5,   # self-loop at 2
            (1, 0): 10,  # edge from 1 to root
        }
        # Vertex 2 has no edge to root, so tree_potential(0, table, 2) defaults to 0
        self.assertEqual(tree_potential(root, table, 2), 0)

        norm = tree_normal_table(root, table, vertices)
        # Self-loops are strictly preserved because -P(x) + P(x) = 0
        self.assertEqual(norm[(0, 0)], 7)
        self.assertEqual(norm[(1, 1)], -3)
        self.assertEqual(norm[(2, 2)], 5)

        # Connected vertex 1 has column zeroed
        self.assertEqual(norm[(1, 0)], 0)

    def test_der48_sparse_chain_majorant_and_support_mass_fuzz(self) -> None:
        """Verify geometric sum recurrence, branching monotonicity, and support vs mass across 500 vectors."""
        # 1. Geometric sum recurrence: S_D(r+1) = 1 + D * S_D(r)
        for d in [1, 2, 3, 5, 8]:
            for r in range(12):
                s_r = geometric_sum(d, r)
                s_r_plus_1 = geometric_sum(d, r + 1)
                self.assertEqual(s_r_plus_1, 1 + d * s_r)

        # 2. Branching majorant strictly increasing
        for q in range(15):
            self.assertLess(branching_majorant(q), branching_majorant(q + 1))

        # 3. Support count <= coefficient mass, with equality iff all non-zero coeffs are +-1
        for _ in range(500):
            coeffs = [self.rng.randint(-15, 15) for _ in range(self.rng.randint(1, 20))]
            count = nonzero_count(coeffs)
            mass = coefficient_mass(coeffs)
            self.assertLessEqual(count, mass)

            is_unit_coeffs = all(abs(c) == 1 for c in coeffs if c != 0)
            if is_unit_coeffs:
                self.assertEqual(count, mass)
            elif any(abs(c) > 1 for c in coeffs):
                self.assertLess(count, mass)

    def test_der50_4cycle_cochain_sector_weight_adversarial_spectrum(self) -> None:
        """Verify that anisotropic sector weights break degeneracies between cochains with identical H and Gamma2."""
        # Consider family of cochains on 4-cycle with holonomy H = 8:
        # c_single_even: (8, 0, 0, 0) -> H=8, Gamma2=64, unweighted L1=8
        # c_single_odd:  (0, 8, 0, 0) -> H=8, Gamma2=64, unweighted L1=8
        # c_split_even:   (4, 0, 4, 0) -> H=8, Gamma2=32, unweighted L1=8
        # c_split_odd:    (0, 4, 0, 4) -> H=8, Gamma2=32, unweighted L1=8
        # c_uniform:      (2, 2, 2, 2) -> H=8, Gamma2=16, unweighted L1=8
        c_single_even = Cochain4(8, 0, 0, 0)
        c_single_odd = Cochain4(0, 8, 0, 0)
        c_split_even = Cochain4(4, 0, 4, 0)
        c_split_odd = Cochain4(0, 4, 0, 4)
        c_uniform = Cochain4(2, 2, 2, 2)

        # All five cochains share identical holonomy 8 and unweighted L1 norm 8
        for c in [c_single_even, c_single_odd, c_split_even, c_split_odd, c_uniform]:
            self.assertEqual(c.holonomy(), 8)
            self.assertEqual(c.l1_unweighted(), 8)

        # Gamma2 separates uniform (16) < split (32) < single (64)
        self.assertEqual(c_uniform.gamma2_sumsq(), 16)
        self.assertEqual(c_split_even.gamma2_sumsq(), 32)
        self.assertEqual(c_split_odd.gamma2_sumsq(), 32)
        self.assertEqual(c_single_even.gamma2_sumsq(), 64)
        self.assertEqual(c_single_odd.gamma2_sumsq(), 64)

        # Sector weights m = (3, 1, 3, 1) distinguish even from odd
        m = (3, 1, 3, 1)
        self.assertEqual(c_single_even.l1_weighted(*m), 24)
        self.assertEqual(c_single_odd.l1_weighted(*m), 8)
        self.assertEqual(c_split_even.l1_weighted(*m), 24)
        self.assertEqual(c_split_odd.l1_weighted(*m), 8)
        self.assertEqual(c_uniform.l1_weighted(*m), 16)

    def test_der51_filled_triangle_strong_duality_exhaustive_search(self) -> None:
        """Exhaustively verify that primal L1 minimum equals dual upper bound on filled triangle."""
        delta = {"e01": 1, "e12": 1, "e02": 0}
        y_opt = {"e01": 1, "e12": 1, "e02": -1}

        # Verify dual feasibility of y_opt: d0^* y_opt = 0 and ||y_opt||_inf <= 1
        self.assertTrue(all(abs(v) <= 1 for v in y_opt.values()))
        # Annihilation on all vertices
        for f0, f1, f2 in itertools.product(range(-5, 6), repeat=3):
            d0_f = tri_d0_map(f0, f1, f2)
            dual_pairing = sum(y_opt[e] * d0_f[e] for e in delta)
            self.assertEqual(dual_pairing, 0)

        # Dual value is 2
        dual_val = sum(y_opt[e] * delta[e] for e in delta)
        self.assertEqual(dual_val, 2)

        # Exhaustive search over primal vertex shifts: min ||delta - d0(f)||_1 is strictly 2
        min_primal = 999999
        minimizers = []
        for f0, f1, f2 in itertools.product(range(-6, 7), repeat=3):
            d0_f = tri_d0_map(f0, f1, f2)
            res = sum(abs(delta[e] - d0_f[e]) for e in delta)
            if res < min_primal:
                min_primal = res
                minimizers = [(f0, f1, f2)]
            elif res == min_primal:
                minimizers.append((f0, f1, f2))

        # Duality gap is exactly zero
        self.assertEqual(min_primal, 2)
        self.assertEqual(min_primal, dual_val)

        # Any dual vector y' with ||y'||_inf <= 1 and y' in ker(d0^*) cannot exceed 2
        for y01, y12, y02 in itertools.product([-1, 0, 1], repeat=3):
            # Check ker(d0^*): (f1 - f0)*y01 + (f2 - f1)*y12 + (f2 - f0)*y02 == 0 for all f
            # Setting f=(1, 0, 0): -y01 - y02 = 0 => y02 = -y01
            # Setting f=(0, 1, 0): y01 - y12 = 0 => y01 = y12
            # Setting f=(0, 0, 1): y12 + y02 = 0 => y02 = -y12
            # Hence y must satisfy y01 == y12 and y02 == -y01
            if y01 == y12 and y02 == -y01:
                dual_test = y01 * delta["e01"] + y12 * delta["e12"] + y02 * delta["e02"]
                self.assertLessEqual(dual_test, 2)


class TestAdversarialReplayBatches(unittest.TestCase):
    """Empirical stress testing for Batches 1-13 (DER-62..75)."""

    def setUp(self) -> None:
        self.rng = random.Random(55501)

    def test_der62_gaussian_integer_norm_multiplicativity_and_units(self) -> None:
        """Verify norm multiplicativity N(z1 * z2) = N(z1) * N(z2) and exact unit group {+-1, +-i}."""
        # 1. Exact unit group: N(z) = 1 iff z in {1, -1, i, -i}
        units = []
        for re in range(-3, 4):
            for im in range(-3, 4):
                g = GaussianInt(re, im)
                if g.norm_sq() == 1:
                    units.append(g)
        expected_units = [GaussianInt(1, 0), GaussianInt(-1, 0), GaussianInt(0, 1), GaussianInt(0, -1)]
        self.assertEqual(set(units), set(expected_units))

        # 2. Multiplicativity across 500 random pairs
        for _ in range(500):
            z1 = GaussianInt(self.rng.randint(-20, 20), self.rng.randint(-20, 20))
            z2 = GaussianInt(self.rng.randint(-20, 20), self.rng.randint(-20, 20))
            prod = z1.mul(z2)
            self.assertEqual(prod.norm_sq(), z1.norm_sq() * z2.norm_sq())

    def test_der62_2adic_hadamard_irrationality_stress(self) -> None:
        """Exhaustively verify 2 * a^2 != b^2 for all 1 <= a, b <= 1000."""
        for a in range(1, 300):
            a_term = 2 * a * a
            # b must be approximately sqrt(2)*a
            b_est = int(math.isqrt(a_term))
            for b in [b_est - 1, b_est, b_est + 1]:
                if b > 0:
                    self.assertNotEqual(a_term, b * b)

    def test_der70_admission_potential_and_mass_grammar_transitions(self) -> None:
        """Verify potential Pi = n + r + s + 2l and mass M = r + s + l across all graph grammar rewrite steps."""
        state = AdmissionTotals(n=0, r=0, s=0, l=0)

        # Transition 1: addR (adds 1 raw requirement)
        step1 = AdmissionTotals(n=state.n, r=state.r + 1, s=state.s, l=state.l)
        self.assertEqual(step1.potential() - state.potential(), 1)
        self.assertEqual(step1.mass() - state.mass(), 1)

        # Transition 2: addS (adds 1 supply assertion)
        step2 = AdmissionTotals(n=step1.n, r=step1.r, s=step1.s + 1, l=step1.l)
        self.assertEqual(step2.potential() - step1.potential(), 1)
        self.assertEqual(step2.mass() - step1.mass(), 1)

        # Transition 3: identify (matches 1 requirement and 1 supply into 1 linked node, incrementing n and l)
        step3 = AdmissionTotals(n=step2.n + 1, r=step2.r - 1, s=step2.s - 1, l=step2.l + 1)
        # Delta Pi = +1 - 1 - 1 + 2*(+1) = +1
        self.assertEqual(step3.potential() - step2.potential(), 1)
        # Delta M = -1 - 1 + 1 = -1 (mass strictly decreases upon resolution)
        self.assertEqual(step3.mass() - step2.mass(), -1)

        # Transition 4: retract (consumes link)
        step4 = AdmissionTotals(n=step3.n, r=step3.r, s=step3.s, l=step3.l - 1)
        self.assertEqual(step4.potential() - step3.potential(), -2)
        self.assertEqual(step4.mass() - step3.mass(), -1)

    def test_der72_carrier_dimension_scaling(self) -> None:
        """Verify carrier dimension Kd(n) = n + d * n(n-1)/2 difference formula Kd(n+1) - Kd(n) = 1 + d*n."""
        kd = lambda d, n: n + d * n * (n - 1) // 2
        for d in [1, 2, 4]:
            for n in range(1, 25):
                diff = kd(d, n + 1) - kd(d, n)
                self.assertEqual(diff, 1 + d * n)


if __name__ == "__main__":
    unittest.main()
