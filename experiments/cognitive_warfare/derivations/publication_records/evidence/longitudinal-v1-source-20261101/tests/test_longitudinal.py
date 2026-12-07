from copy import deepcopy
import unittest

from witnessed_decisions.longitudinal import (
    Oracle,
    episode,
    registry,
    packet,
    assess,
    admitted,
    CONDITIONS,
)
from witnessed_decisions.longitudinal_checker import check_round


class LongitudinalTests(unittest.TestCase):
    def test_actors_jointly_learn_and_retained_capacity_grows(self):
        reg = registry("clean", 2)
        x = {"kind": "raw", "packet": packet("s", "A1", "x", 1, 0, 0)}
        y = {"kind": "raw", "packet": packet("s", "B1", "y", 0, 1, 0)}
        self.assertNotIn("xy", assess([x], reg, "s", 2)["known"])
        self.assertNotIn("xy", assess([y], reg, "s", 2)["known"])
        self.assertEqual(set(assess([x, y], reg, "s", 2)["known"]), {"x", "y", "xy"})
        rows, labels, _ = episode("s", "101", "clean", 1, "checklist")
        self.assertEqual(
            [len(r["after_retention"]["known"]) for r in rows],
            [1, 3, 7, 7, 7, 7, 7, 7, 7, 7],
        )
        self.assertTrue(all(l["target_outcome"] == "correct" for l in labels))
        self.assertEqual(sum(r["observation_units"] for r in rows), 3)

    def test_current_task_success_can_hide_lost_capacity(self):
        raw, raw_labels, _ = episode("s", "101", "clean", 2, "checklist")
        summary, labels, _ = episode("s", "101", "clean", 2, "answer_only")
        self.assertTrue(all(l["target_outcome"] == "correct" for l in labels))
        self.assertTrue(all(len(r["after_retention"]["known"]) == 1 for r in summary))
        self.assertGreater(
            sum(r["repair_reads"] for r in summary), sum(r["repair_reads"] for r in raw)
        )
        self.assertTrue(any(l["compaction_lost_correct"] for l in labels))
        self.assertTrue(
            all(
                len(l["stages"]["after_retention"]["correct"]) == 7
                for l in raw_labels[2:]
            )
        )
        # The summary is a genuine constraint with all its inferential consequences.
        cache = [
            {
                "kind": "answer",
                "query": "xy",
                "value": 1,
                "scope": "s",
                "dependencies": ["A1", "B1"],
            }
        ]
        self.assertEqual(
            assess(cache, registry("clean", 3), "s", 3)["known"], {"xy": 1}
        )

    def test_competent_checklist_matches_ledger_without_claiming_ledger_superiority(
        self,
    ):
        for condition in CONDITIONS:
            raw, labels, _ = episode("s", "010", condition, 1, "checklist")
            ledger, ledger_labels, initial = episode("s", "010", condition, 1, "ledger")
            self.assertEqual(labels, ledger_labels)
            self.assertEqual(
                [r["memory_after"] for r in raw], [r["memory_after"] for r in ledger]
            )
            self.assertTrue(all(r["journal_events"] for r in ledger))
            self.assertFalse(initial["policy"]["enabled"])

    def test_correspondence_restoration_readmits_retained_evidence(self):
        rows, _, _ = episode("s", "101", "correspondence_loss", 1, "checklist")
        self.assertEqual(len(rows[5]["after_retention"]["known"]), 3)
        self.assertNotIn("x", rows[6]["after_retention"]["known"])
        self.assertEqual(len(rows[7]["after_retention"]["known"]), 7)
        self.assertEqual(rows[7]["observation_units"], 0)

    def test_withdrawal_requires_new_source_and_truth_can_fail_conditional_checks(self):
        rows, _, _ = episode("s", "000", "withdrawal", 1, "checklist")
        self.assertNotIn("y", rows[5]["after_retention"]["known"])
        self.assertEqual(rows[7]["reads"][0]["source"], "B2")
        bad, labels, _ = episode("s", "000", "trusted_misreport", 1, "ledger")
        self.assertTrue(check_round(bad[5]))
        self.assertEqual(labels[5]["target_outcome"], "wrong")
        self.assertFalse(labels[5]["stages"]["after_retention"]["truth_in_family"])
        self.assertEqual(len(labels[5]["stages"]["after_retention"]["wrong"]), 4)
        self.assertEqual(len(labels[8]["stages"]["after_retention"]["correct"]), 7)

    def test_untrusted_reports_and_zero_budgets_do_not_create_knowledge(self):
        for method in ("checklist", "ledger", "answer_only"):
            rows, labels, _ = episode("s", "111", "untrusted_report", 0, method)
            self.assertEqual(len(rows[5]["rejected_reports"]), 1)
            self.assertTrue(all(r["observation_units"] == 0 for r in rows))
            self.assertTrue(all(not r["after_retention"]["known"] for r in rows))
            self.assertTrue(all(l["target_outcome"] == "unresolved" for l in labels))
        oracle = Oracle("000", "clean", "s", 0, 0)
        with self.assertRaises(ValueError):
            oracle.read("x")
        self.assertEqual(oracle.spent, 0)

    def test_independent_checker_catches_false_claims_counters_and_hidden_retention(
        self,
    ):
        rows, _, _ = episode("s", "000", "clean", 2, "answer_only")
        for field, val in (("observation_units", True), ("budget", -1)):
            bad = deepcopy(rows[0])
            bad[field] = val
            self.assertFalse(check_round(bad))
        bad = deepcopy(rows[1])
        bad["after_retention"]["known"]["x"] = 0
        self.assertFalse(check_round(bad))
        bad = deepcopy(rows[1])
        bad["memory_after"][0]["raw_bits"] = [0, 0, 0]
        self.assertFalse(check_round(bad))
        bad = deepcopy(rows[0])
        bad["certificate"]["receipt"]["tree"]["action"] = "answer-1"
        self.assertFalse(check_round(bad))

    def test_source_scope_and_inconsistent_family_do_not_vacuously_certify(self):
        p = packet("other", "A1", "x", 0, 0, 0)
        self.assertFalse(admitted(p, registry("clean", 0), "s", 0))
        reg = registry("clean", 5)
        reg["A2"]["active"] = True
        memory = [
            {"kind": "raw", "packet": packet("s", s, "x", bit, 5, 0)}
            for s, bit in [("A1", 0), ("A2", 1)]
        ]
        a = assess(memory, reg, "s", 5)
        self.assertEqual(a["status"], "inconsistent_evidence")
        self.assertEqual(a["known"], {})


if __name__ == "__main__":
    unittest.main()
