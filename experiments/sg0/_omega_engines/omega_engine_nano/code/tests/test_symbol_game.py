import unittest
from omega_engine_nano.code.symbol_game import check_factorization, run_two_rule_step

class SymbolGameTests(unittest.TestCase):
    def test_report_collision_with_different_readout_refutes_decoder(self):
        result = check_factorization({"a": "same", "b": "same"}, {"a": "left", "b": "right"})
        self.assertFalse(result.factors)
        self.assertEqual((result.collision.left, result.collision.right), ("a", "b"))

    def test_fiber_constant_readout_factors(self):
        result = check_factorization({"a": "x", "b": "x", "c": "y"},
                                     {"a": "u", "b": "u", "c": "v"})
        self.assertTrue(result.factors)
        self.assertIsNone(result.collision)

    def test_undecidable_dispatch_is_not_silently_r2(self):
        self.assertEqual(run_two_rule_step(None, lambda: 1, lambda: 2), ("UNRESOLVED", None))
