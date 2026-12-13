import unittest
from aleph_ir import llr

class TestLlrCombined(unittest.TestCase):
    def test_harness_present(self):
        for name in ["README.md","reference_sweep.py","differential_check.py",
                     "canonical_check.py","compiler_audit.py","import_audit.py",
                     "canonical_counterexamples.json"]:
            self.assertTrue((llr.LLR_DIR / name).is_file(), name)
    def test_reference_oracle(self):
        rs = llr.reference_sweep()
        # canonical form decodes back; conflicting rows detected
        self.assertFalse(rs.conflicting([(5,7),(4,7),(5,7)]))
        self.assertTrue(rs.conflicting([(5,7),(5,8)]))
if __name__ == "__main__":
    unittest.main()
