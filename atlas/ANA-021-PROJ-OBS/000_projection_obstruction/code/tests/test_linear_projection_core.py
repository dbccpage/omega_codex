"""Exact checks for the linear projection core (no floats)."""
import importlib.util
import pathlib
import unittest

_PATH = pathlib.Path(__file__).resolve().parent.parent / "linear_projection_core.py"
_spec = importlib.util.spec_from_file_location("linear_projection_core", _PATH)
_mod = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_mod)


class TestLinearProjectionCore(unittest.TestCase):
    def test_exact_checks(self):
        counts = _mod.run_all()
        # Counts stay separated by kind; external/Lean results are not
        # Python checks and must not inflate the total.
        self.assertEqual(counts["external"], 0)
        for kind in ("property", "fixture", "control"):
            self.assertGreater(counts[kind], 0, kind)
        self.assertEqual(sum(counts.values()), 710)  # exact total; update with checker

    def test_repr_exact(self):
        from fractions import Fraction
        g = _mod.G(Fraction(1, 2), Fraction(-3, 4))
        self.assertEqual(repr(g), "G(Fraction(1, 2), Fraction(-3, 4))")

    def test_malformed_rejected(self):
        with self.assertRaises((ValueError, TypeError)):
            _mod.mat([[1, 2], [3]])
        with self.assertRaises((ValueError, TypeError)):
            _mod.mat([[1.0]])
        with self.assertRaises(ValueError):
            _mod.mmul(_mod.eye(2), _mod.eye(3))


if __name__ == "__main__":
    unittest.main()
