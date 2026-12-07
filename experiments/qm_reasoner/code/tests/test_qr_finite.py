"""Finite checks and refusal controls cited by the quantum-reasoning claim ledger."""

from __future__ import annotations

from fractions import Fraction
import importlib.util
from pathlib import Path
import sys
from types import ModuleType
import unittest


def _load_qr_finite() -> ModuleType:
    mod_name = "qm_reasoner_qr_finite"
    existing = sys.modules.get(mod_name)
    if existing is not None:
        return existing
    mod_path = Path(__file__).resolve().parents[1] / "qr_finite.py"
    spec = importlib.util.spec_from_file_location(mod_name, mod_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    try:
        spec.loader.exec_module(mod)
    except Exception:
        sys.modules.pop(mod_name, None)
        raise
    return mod


qr_finite = _load_qr_finite()


class TripotentLaplacian(unittest.TestCase):
    def test_edge_swap_identity_and_spectrum(self) -> None:
        rule = qr_finite.edge_swap(4, 0, 1)
        self.assertTrue(qr_finite.tripotent_identity_holds(rule))
        plus, minus, rest_one, rest_two = qr_finite.swap_spectrum()
        self.assertEqual(plus, [Fraction(0), Fraction(0), Fraction(0), Fraction(0)])
        self.assertEqual(minus, [Fraction(2), Fraction(-2), Fraction(0), Fraction(0)])
        self.assertEqual(rest_one, [Fraction(0), Fraction(0), Fraction(0), Fraction(0)])
        self.assertEqual(rest_two, [Fraction(0), Fraction(0), Fraction(0), Fraction(0)])

    def test_non_tripotent_matrix_rejected(self) -> None:
        scaled = qr_finite.smul(Fraction(2), qr_finite.edge_swap(4, 0, 1))
        self.assertFalse(qr_finite.tripotent_identity_holds(scaled))

    def test_edge_swap_refuses_invalid_or_equal_indices(self) -> None:
        with self.assertRaises(ValueError):
            qr_finite.edge_swap(4, 1, 1)
        with self.assertRaises(ValueError):
            qr_finite.edge_swap(4, -1, 1)
        with self.assertRaises(ValueError):
            qr_finite.edge_swap(4, 0, 4)

    def test_path_constants_are_the_zero_mode(self) -> None:
        laplacian = qr_finite.path_laplacian()
        constant = [Fraction(1), Fraction(1), Fraction(1)]
        spike = [Fraction(1), Fraction(0), Fraction(0)]
        self.assertEqual(qr_finite.apply(laplacian, constant), [Fraction(0), Fraction(0), Fraction(0)])
        image = qr_finite.apply(laplacian, spike)
        self.assertGreater(qr_finite.dot(spike, image), 0)


class OrbitArithmetic(unittest.TestCase):
    def test_partition_overlap_is_zero_or_one(self) -> None:
        left = {0, 1}
        right = {2}
        self.assertEqual(qr_finite.squared_uniform_overlap(left, left), Fraction(1))
        self.assertEqual(qr_finite.squared_uniform_overlap(left, right), Fraction(0))

    def test_overlap_refuses_empty_classes(self) -> None:
        with self.assertRaises(ValueError):
            qr_finite.squared_uniform_overlap(set(), {0})
        with self.assertRaises(ValueError):
            qr_finite.squared_uniform_overlap({0}, set())

    def test_flat_state_recovers_class_size(self) -> None:
        members = {0, 1}
        self.assertEqual(qr_finite.class_size_from_flat_state(3, members), Fraction(len(members)))

    def test_class_size_refuses_empty_or_out_of_range_members(self) -> None:
        with self.assertRaises(ValueError):
            qr_finite.class_size_from_flat_state(3, set())
        with self.assertRaises(ValueError):
            qr_finite.class_size_from_flat_state(3, {-1, 0})
        with self.assertRaises(ValueError):
            qr_finite.class_size_from_flat_state(3, {0, 3})
        with self.assertRaises(ValueError):
            qr_finite.class_size_from_flat_state(0, {0})


class Readout(unittest.TestCase):
    def test_maxent_qubit_matches_the_declared_expectation(self) -> None:
        expectation = Fraction(1, 2)
        ground, excited = qr_finite.maxent_qubit(expectation)
        self.assertEqual(ground + excited, Fraction(1))
        self.assertEqual(ground - excited, expectation)
        self.assertGreaterEqual(ground, 0)
        self.assertGreaterEqual(excited, 0)

    def test_maxent_qubit_refuses_out_of_range_expectation(self) -> None:
        with self.assertRaises(ValueError):
            qr_finite.maxent_qubit(Fraction(3, 2))
        with self.assertRaises(ValueError):
            qr_finite.maxent_qubit(Fraction(-5, 4))

    def test_ridge_example(self) -> None:
        self.assertEqual(qr_finite.ridge_weights(), (Fraction(3, 4), Fraction(3, 4)))


class AuthorityEnvelope(unittest.TestCase):
    def test_one_constructor_does_not_bind_every_constructor(self) -> None:
        bout = qr_finite.envelope("none", "bout")
        other = qr_finite.envelope("kernelCertified", "other")
        self.assertEqual(bout[0], "none")
        self.assertEqual(other[0], "kernelCertified")
        self.assertNotEqual(bout[0], other[0])

    def test_envelope_refuses_unknown_authority_effect(self) -> None:
        with self.assertRaises(ValueError):
            qr_finite.envelope("escalated", "bad")  # type: ignore[arg-type]


if __name__ == "__main__":
    unittest.main()
