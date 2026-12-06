"""Computed checks for the shipped comparison-to-capacity chain."""

from __future__ import annotations

import re
import unittest
from pathlib import Path

import chain


HERE = Path(__file__).resolve().parent
LEAN = HERE / "jeremys_insanity.lean"
DECLARATION = re.compile(
    r"(?m)^(?:def|theorem|structure|abbrev|inductive) ([A-Za-z0-9_.]+)"
)


def declared_names():
    text = LEAN.read_text(encoding="utf-8")
    return set(DECLARATION.findall(text))


class ChainTests(unittest.TestCase):
    def test_declarations_present_for_every_matched_link(self):
        names = declared_names()
        self.assertGreater(len(chain.LINKS), 0)
        for link in chain.LINKS:
            for name in link["lean"]:
                self.assertIn(name, names)

    def test_run_chain_order_uses_earlier_results(self):
        steps = chain.run_chain()
        self.assertEqual([step["id"] for step in steps], [link["id"] for link in chain.LINKS])
        by_id = {step["id"]: step["value"] for step in steps}

        self.assertTrue(by_id["compare"]["diagonal_zero"])
        self.assertTrue(by_id["compare"]["sameness"][(0, 0)])
        self.assertTrue(by_id["compare"]["no_sameness"][(0, 1)])
        self.assertEqual(by_id["inequality"]["verdict"], "unequal")
        self.assertEqual(by_id["inequality"]["pair"], (0, 1))

        failure = by_id["diagonal_failure"]
        self.assertTrue(failure["no_sameness"])
        self.assertTrue(failure["host_equal"])
        self.assertFalse(failure["diagonal_zero"])
        self.assertEqual(failure["verdict"], "not_forced")

        quotient = by_id["quotient"]
        self.assertTrue(quotient["blocked"])
        self.assertTrue(quotient["reflexive"] and quotient["symmetric"])
        self.assertTrue(quotient["apart_0_2"])
        self.assertEqual(quotient["small_label_maps_exist"], [False, False, False])
        self.assertEqual(by_id["single_report"]["hits"], [])

        static = by_id["static"]
        self.assertNotEqual(static["pairs"], [])
        self.assertEqual(static["decoders"], [])
        self.assertTrue(by_id["dynamic"]["same_now"])
        self.assertNotEqual(by_id["dynamic"]["next_reports"][0], by_id["dynamic"]["next_reports"][1])
        self.assertEqual(by_id["dynamic"]["predictors"], [])
        self.assertEqual(by_id["triangle"]["each_edge"], [True, True, True])
        self.assertEqual(by_id["triangle"]["global_colorings"], [])

        lift = by_id["lift"]
        self.assertEqual(lift["added_glyphs"], 0)
        self.assertEqual(lift["section"], [0, 1])
        self.assertTrue(lift["preserves_prior"])
        self.assertTrue(lift["new_separates"])
        self.assertTrue(lift["zero_cost_surjective"])
        self.assertEqual(by_id["off_image"]["old"], 0)
        self.assertIsNone(by_id["off_image"]["off_image"])
        self.assertEqual(by_id["unit_bool"]["surjections"], [])
        self.assertFalse(by_id["resolves"]["resolves"])
        self.assertNotEqual(by_id["resolves"]["colliding_pairs"], [])

        pigeon = by_id["pigeonhole"]
        left, right = pigeon["pair"]
        self.assertNotEqual(left, right)
        self.assertEqual(chain.bit_report(left, pigeon["width"]), chain.bit_report(right, pigeon["width"]))
        self.assertEqual(pigeon["decoders"], 0)

        cap = by_id["capacity"]
        self.assertEqual(cap["lower_bound"], 3)
        self.assertEqual(cap["failing_capacity"], 2)
        self.assertEqual(cap["identity_code_count"], 3)
        self.assertEqual(cap["collision"], pigeon["pair"])
        cleft, cright = cap["collision"]
        self.assertEqual(chain.bit_report(cleft, cap["failing_capacity"]), chain.bit_report(cright, cap["failing_capacity"]))

        glyph = by_id["glyph_floor"]
        self.assertEqual(glyph["added_glyphs"], glyph["lower_bound"] - glyph["start_glyphs"])
        self.assertEqual(glyph["collision"], cap["collision"])
        self.assertEqual(glyph["word_fresh_glyph_types"], 0)
        self.assertEqual(len(glyph["words"]), 3)

        split = by_id["receipt_split"]
        direct = chain.verified_label_split(chain.RECEIPT_ROWS)
        self.assertEqual(split["pairs"], direct["pairs"])
        self.assertEqual(split["verified"], 13)
        self.assertEqual(split["writers"], 4)
        self.assertEqual(len(split["pairs"]), 36)
        self.assertIn(("current", "wrong_reference"), split["pairs"])
        wrote = chain.WRITE_EFFECTS
        names = {row[0]: row for row in chain.RECEIPT_ROWS}
        for left_name, right_name in split["pairs"]:
            left = names[left_name]
            right = names[right_name]
            self.assertEqual(left[1], "Verified")
            self.assertEqual(right[1], "Verified")
            self.assertNotEqual(left[2] in wrote, right[2] in wrote)

    def test_functions_from_a_clean_start(self):
        compared = chain.compare_bits()
        self.assertFalse(compared["sameness"][(1, 0)])
        self.assertEqual(chain.inequality_from_no_sameness()["verdict"], "unequal")
        self.assertEqual(chain.diag_zero_failure()["verdict"], "not_forced")
        self.assertTrue(chain.quotient_blocked()["blocked"])
        self.assertEqual(chain.no_single_report()["hits"], [])
        self.assertEqual(chain.static_obstruction()["decoders"], [])
        self.assertEqual(chain.dynamic_predictor_blocked()["predictors"], [])
        self.assertEqual(chain.triangle_gluing()["global_colorings"], [])
        self.assertEqual(chain.lawful_zero_cost_reallocation()["section"], [0, 1])
        self.assertIsNone(chain.retract_off_image()["off_image"])
        self.assertEqual(chain.zero_cost_unit_to_bool_blocked()["surjections"], [])
        self.assertFalse(chain.constant_report_does_not_resolve()["resolves"])
        pair = chain.pigeonhole_obstruction()["pair"]
        self.assertIsNotNone(pair)
        floor = chain.capacity_lower_bound()
        self.assertGreaterEqual(floor["lower_bound"], floor["failing_capacity"] + 1)
        self.assertEqual(chain.fixed_length_glyph_floor()["added_glyphs"], 2)
        self.assertEqual(len(chain.verified_label_split()["pairs"]), 36)


if __name__ == "__main__":
    unittest.main()
