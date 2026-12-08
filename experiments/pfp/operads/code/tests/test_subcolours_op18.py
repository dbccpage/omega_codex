"""OP-18 Day-2 tests: subcolour refinement, facets, parity vectors.
Exact strings/ints only. AuthorityEffect: None."""
import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from subcolours import (CANONICAL_COLOURS, FACETS, SETTLED_SUBCOLOURS,
                        Ok, Refusal, check_exact_subcolour, check_facets,
                        check_port, erase, parse_subcolour, refines)

HERE = Path(__file__).resolve().parent.parent


class TestParse(unittest.TestCase):
    def test_settled_list_is_exactly_eight(self):
        self.assertEqual(len(SETTLED_SUBCOLOURS), 8)
        self.assertEqual(SETTLED_SUBCOLOURS[0], "Audit.hype_hits")
        self.assertEqual(SETTLED_SUBCOLOURS[-1], "Ledger.source_hashes")

    def test_base_colours_are_ten(self):
        self.assertEqual(len(CANONICAL_COLOURS), 10)

    def test_parse_ok(self):
        self.assertEqual(parse_subcolour("Audit.verdict"),
                         Ok("Audit.verdict"))

    def test_parse_rejects_base_only(self):
        bad = parse_subcolour("Audit")
        self.assertIsInstance(bad, Refusal)
        self.assertEqual(bad.code, "OI2_PORT")

    def test_parse_rejects_malformed_and_unlisted(self):
        self.assertEqual(parse_subcolour("Audit.verdict.extra").code,
                         "OI2_PORT")
        self.assertEqual(parse_subcolour("Audit.unknown").code,
                         "COLOUR_MISMATCH")
        self.assertEqual(parse_subcolour(42).code, "OI2_PORT")
        self.assertEqual(parse_subcolour("Nope.x").code, "OI2_PORT")


class TestErasureAndRefinement(unittest.TestCase):
    def test_erase(self):
        self.assertEqual(erase("Audit.hype_hits"), "Audit")
        self.assertEqual(erase("Code.purged"), "Code")
        self.assertEqual(erase("Ledger.source_hashes"), "Ledger")

    def test_refines(self):
        self.assertTrue(refines("Audit.verdict", "Audit"))
        self.assertFalse(refines("Audit.verdict", "Ledger"))
        self.assertFalse(refines("Audit.unknown", "Audit"))

    def test_check_port_wrong_base(self):
        bad = check_port("Ledger", "Audit.verdict")
        self.assertEqual(bad.code, "COLOUR_MISMATCH")
        self.assertIn("OI5_REFINES", bad.message)

    def test_swap_falsifier(self):
        # The OP-18 falsifier: swapping two distinct subcolours of
        # the same base must fail, even though erasure cannot tell
        # them apart.
        self.assertEqual(erase("Audit.hype_hits"),
                         erase("Audit.verdict"))
        bad = check_exact_subcolour("Audit.verdict", "Audit.hype_hits")
        self.assertEqual(bad.code, "COLOUR_MISMATCH")
        self.assertEqual(
            check_exact_subcolour("Audit.verdict", "Audit.verdict"),
            Ok("Audit.verdict"))


class TestFacets(unittest.TestCase):
    def test_five_facets(self):
        self.assertEqual(len(FACETS), 5)
        self.assertEqual(check_facets(FACETS), Ok("facets complete"))

    def test_facets_missing_and_duplicate(self):
        self.assertEqual(check_facets(("Declaration", "Terms")).code,
                         "FACET_MISSING")
        self.assertEqual(
            check_facets(("Declaration", "Declaration", "Terms",
                          "Validation", "SchemaBinding",
                          "ExecutorBinding")).code, "FACET_DUPLICATE")


class TestParityVectors(unittest.TestCase):
    def test_parity_vectors_match_checker(self):
        data = json.loads((HERE / "parity_vectors_op18.json").read_text())
        self.assertEqual(data["authority_effect"], "None")
        for case in data["cases"]:
            if "facets" in case:
                got = check_facets(tuple(case["facets"]))
            elif "expected_sub" in case:
                got = check_exact_subcolour(case["expected_sub"],
                                            case["actual"])
            else:
                got = check_port(case["expected_base"], case["actual"])
            code = "Ok" if isinstance(got, Ok) else got.code
            self.assertEqual(code, case["verdict"], case["id"])


if __name__ == "__main__":
    unittest.main()
