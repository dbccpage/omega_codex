"""A changed challenge label or an empirical input invalidates the source result."""
import json
import unittest

from replay import HERE, check_excerpts


class ArchiveControls(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((HERE / "source_excerpts.json").read_bytes())

    def test_relabelled_heading_fails(self):
        self.data["heading"][0] = self.data["heading"][0].replace("C053", "C055")
        with self.assertRaisesRegex(ValueError, "OWE-6376"):
            check_excerpts(self.data)

    def test_measured_hypothesis_input_fails(self):
        self.data["method"] = self.data["method"].replace("0.02)", "self.measured_accuracy)")
        with self.assertRaises(ValueError):
            check_excerpts(self.data)


if __name__ == "__main__":
    unittest.main()
