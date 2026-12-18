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
        self.assertGreater(_mod.run_all(), 600)


if __name__ == "__main__":
    unittest.main()
