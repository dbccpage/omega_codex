"""
test_worked_example.py
E2E Integration Test Suite for FORGE-S3 Worked Example Pipeline.
AuthorityEffect: None.
"""

import unittest
from examples.density_matrix_worked_example import run_density_matrix_pipeline


class TestWorkedExample(unittest.TestCase):
    def test_density_matrix_pipeline_e2e(self):
        """Verify worked example pipeline executes cleanly and outputs valid receipt."""
        receipt = run_density_matrix_pipeline()
        self.assertIsNotNone(receipt)
        self.assertEqual(receipt["dimension"], 4)
        self.assertAlmostEqual(receipt["trace"], 1.0, places=6)
        self.assertGreaterEqual(receipt["purity"], 0.25)
        self.assertGreaterEqual(receipt["von_neumann_entropy"], 0.0)
        self.assertEqual(receipt["authority_effect"], "None")


if __name__ == "__main__":
    unittest.main()
