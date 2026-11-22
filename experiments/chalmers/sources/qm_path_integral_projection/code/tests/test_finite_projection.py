"""Run with python -m unittest discover -s code/tests from this experiment."""
import sys
import unittest
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from finite_projection import (cnot, cycle_edges, density, graph_signs, hadamard, mixed,
                               partial_trace, permute, small_report, stabilizer_group,
                               walsh, xz_expectation)


class FiniteProjectionTests(unittest.TestCase):
    def test_simple_graph_and_phase_terms(self):
        loop = cycle_edges(5)
        for calculate in (graph_signs, stabilizer_group):
            self.assertEqual(calculate(5, iter(loop)), calculate(5, loop))
            with self.assertRaises(ValueError):
                calculate(5, (*loop, (0, 4)))
        for malformed in ((1, 1, 1), (1, 0)):
            with self.assertRaises(ValueError):
                walsh(malformed)

    def test_report_and_gate_sites_match_the_carrier(self):
        rho = density((1, 0, 0, 0))
        for sites in (0, 1, 3):
            with self.assertRaises(ValueError):
                small_report(rho, sites)
        for control, target in ((2, 0), (0, 2), (-1, 0), (0, -1)):
            with self.assertRaises(ValueError):
                cnot(rho, control, target)
        with self.assertRaises(ValueError):
            hadamard(rho, 2)
        self.assertEqual(small_report(mixed(1), 0), ())

    def test_five_cycle_marginals_and_stabilizers(self):
        rho = density(graph_signs(5, cycle_edges(5)))
        for n in (1, 2):
            for sites in combinations(range(5), n):
                self.assertEqual(partial_trace(rho, sites), mixed(1 << n), sites)
        for j in range(5):
            z = (1 << ((j - 1) % 5)) | (1 << ((j + 1) % 5))
            self.assertEqual(xz_expectation(rho, 1 << j, z), 1)
            self.assertEqual(xz_expectation(mixed(32), 1 << j, z), 0)

    def test_binary_stabilizers_and_missing_edge_control(self):
        loop = cycle_edges(5)
        group = set(stabilizer_group(5, loop))
        self.assertEqual(len(group), 32)
        self.assertEqual(min((x | z).bit_count() for _, x, z in group if x | z), 3)
        self.assertIn((0, 1, 18), group)
        signs = graph_signs(5, loop)
        for phase, flip, z_mask in group:
            self.assertIn(phase, (0, 2))
            for word, amplitude in enumerate(signs):
                factor = (-1) ** (phase // 2 + (z_mask & word).bit_count())
                self.assertEqual(factor * amplitude, signs[word ^ flip])
        # K0 at the end of the opened chain has only X0 Z1.
        self.assertIn((0, 1, 2), stabilizer_group(5, loop[:-1]))
        self.assertEqual(xz_expectation(density(graph_signs(5, loop[:-1])), 1, 2), 1)
        self.assertNotEqual(partial_trace(density(graph_signs(5, loop[:-1])), (0, 1)), mixed(4))

    def test_walsh_path_sum_against_gate_conjugation(self):
        signs = graph_signs(5, cycle_edges(5))
        amps = walsh(signs)
        rho = density(signs)
        numerators = list(signs)
        for j in range(5):
            mask = 1 << j
            for word in range(32):
                if word & mask == 0:
                    a, b = numerators[word], numerators[word | mask]
                    numerators[word], numerators[word | mask] = a + b, a - b
            rho = hadamard(rho, j)
        self.assertEqual(amps, tuple(Fraction(value, 32) for value in numerators))
        self.assertEqual(sum(a*a for a in amps), 1)
        self.assertEqual(rho, density(amps))
        self.assertEqual(walsh((1, 1)), (1, 0))

    def test_phase_and_dephasing_controls(self):
        signs = graph_signs(5, cycle_edges(5))
        flipped = density(tuple(-v if x & 1 else v for x, v in enumerate(signs)))
        self.assertEqual(small_report(flipped, 5), small_report(mixed(32), 5))
        self.assertEqual(xz_expectation(flipped, 1, 18), -1)
        rho = density(signs)
        dephased = tuple(tuple(rho[x][y] if x == y else 0 for y in range(32)) for x in range(32))
        self.assertEqual(dephased, mixed(32))

    def test_bell_decoder_and_classical_control(self):
        for phase in (1, -1):
            bell = density((1, 0, 0, phase))
            for j in (0, 1):
                self.assertEqual(partial_trace(bell, (j,)), mixed(2))
            self.assertEqual(xz_expectation(bell, 3, 0), phase)
            decoded = hadamard(cnot(bell, 0, 1), 0)
            self.assertEqual(decoded, density((1, 0, 0, 0) if phase == 1 else (0, 1, 0, 0)))
        for parity in (0, 1):
            classical = tuple(tuple(Fraction(1, 2) if x == y and (x.bit_count() % 2) == parity
                                    else Fraction(0) for y in range(4)) for x in range(4))
            for j in (0, 1):
                self.assertEqual(partial_trace(classical, (j,)), mixed(2))
            self.assertEqual(partial_trace(cnot(classical, 0, 1), (1,)),
                             density((1, 0) if parity == 0 else (0, 1)))

    def test_permitted_swaps_and_overlapping_order(self):
        rho = density((1, 0, 0, 0))
        def flip0(state):
            return permute(state, lambda x: x ^ 1)
        self.assertEqual(hadamard(flip0(rho), 1), flip0(hadamard(rho, 1)))
        self.assertNotEqual(hadamard(flip0(rho), 0), flip0(hadamard(rho, 0)))
        # H X H = Z, checked on a coherent input.
        plus = density((1, 1))
        self.assertEqual(hadamard(flip0(hadamard(plus, 0)), 0), density((1, -1)))

if __name__ == "__main__":
    unittest.main()
