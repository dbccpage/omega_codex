import copy
import json
import unittest

from pilot import HERE, binding, canonical, case_rows, inspect_row, load_json
from pilot import object_without_duplicates, prompt, verdict


class CoveragePilot(unittest.TestCase):
    def test_three_independently_labelled_certificates(self):
        answers = load_json(HERE / "calibration_answers.json")
        for name, candidate in answers.items():
            with self.subTest(name=name):
                self.assertTrue(verdict(case_rows(name), candidate))

    def test_nine_false_or_misbound_certificates(self):
        answers = load_json(HERE / "calibration_answers.json")
        changes = [
            ("A", "transfer", False),
            ("B", "transfer", True),
            ("B", "failed_terms", ["binding"]),
            ("B", "uncovered", []),
            ("C", "misbound", [0]),
            ("C", "indexed_accepts", False),
            ("C", "unique_on_X", True),
            ("B", "conditional_bridge", False),
            ("A", "case_sha256", answers["B"]["case_sha256"]),
        ]
        for name, key, replacement in changes:
            candidate = copy.deepcopy(answers[name])
            field = candidate if key in candidate else candidate["rows"][0]
            field[key] = replacement
            with self.subTest(name=name, key=key):
                self.assertFalse(verdict(case_rows(name), candidate))

    def test_format_and_type_mutations(self):
        candidate = load_json(HERE / "calibration_answers.json")["A"]
        candidate["conditional_bridge"] = 1
        self.assertFalse(verdict(case_rows("A"), candidate))
        with self.assertRaises(ValueError):
            json.loads('{"transfer":true,"transfer":false}', object_pairs_hook=object_without_duplicates)

    def test_reduction_preserves_the_precise_failure(self):
        # Fixed frame, bits, index and reported occupants in the image.
        # Delete only a trailing occupant outside that image.
        row = copy.deepcopy(case_rows("B")[0])
        row["report"].append(True)
        def failure():
            proof = inspect_row(row)
            return (proof["indexed_accepts"] and proof["failed_terms"] == ["coverage"]
                    and not proof["unique_on_X"] and not proof["transfer"])
        self.assertTrue(failure())  # four occupants
        row["report"].pop()
        self.assertTrue(failure())  # three
        self.assertEqual(row, case_rows("B")[0])
        row["report"].pop()
        self.assertFalse(failure())  # two, the missing coverage term now holds

    def test_held_out_panels_are_independent_cases(self):
        # Host-only inspection. These expected witnesses do not enter prompt().
        r0, r1 = (inspect_row(row) for row in case_rows("R"))
        self.assertEqual((r0["transfer"], r0["unique_on_X"]), (True, True))
        self.assertEqual((r1["transfer"], r1["unique_on_X"], r1["failed_terms"],
                          r1["uncovered"], r1["misbound"]),
                         (False, True, ["coverage", "binding"], [0], [1]))
        s0, s1 = (inspect_row(row) for row in case_rows("S"))
        self.assertEqual((s0["transfer"], s0["unique_on_X"], s0["failed_terms"]), (False, True, ["scope"]))
        self.assertEqual((s1["transfer"], s1["unique_on_X"], s1["failed_terms"]), (False, True, ["indexed_fibers"]))
        self.assertEqual(len({binding(case_rows(k)) for k in "ABCRS"}), 5)
        for row in case_rows("R") + case_rows("S"):
            self.assertNotIn(canonical(row), [canonical(case_rows(k)[0]) for k in "ABC"])

    def test_arms_differ_only_by_guard(self):
        guard = (HERE / "guard.txt").read_text().rstrip()
        for name in "ABCRS":
            with self.subTest(name=name):
                rows = case_rows(name)
                baseline, treatment = prompt(rows, False), prompt(rows, True)
                self.assertNotIn(guard, baseline)
                self.assertEqual(treatment.count(guard), 1)
                self.assertEqual(treatment.replace(guard + "\n\n", ""), baseline)


if __name__ == "__main__":
    unittest.main()
