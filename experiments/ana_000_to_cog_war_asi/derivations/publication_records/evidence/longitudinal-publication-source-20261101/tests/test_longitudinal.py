from copy import deepcopy
import unittest
from unittest.mock import patch

from witnessed_decisions.longitudinal import (
    Oracle,
    episode,
    registry,
    packet,
    assess,
    admitted,
    CONDITIONS,
    encoded,
    round_step,
    score,
    design,
)
from witnessed_decisions.core import digest
from witnessed_decisions.longitudinal_checker import (
    check_round,
    check_truth,
    check_episode,
    check_coverage,
)


def recorded_episode(method="ledger", condition="clean", world="000", budget=2):
    rows, labels, initial = episode("s", world, condition, budget, method)
    header = dict(
        episode=0,
        scope="s",
        condition=condition,
        budget=budget,
        method=method,
        ledger_genesis=initial,
    )
    for row, label in zip(rows, labels):
        row.update(episode=0, condition=condition)
        label.update(episode=0, round=row["round"], world=world)
    return rows, labels, header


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

    def test_unfinished_or_omitted_certified_repair_is_rejected(self):
        rows, _, _ = episode("s", "000", "clean", 2, "answer_only")
        bad = deepcopy(rows[3])
        self.assertEqual(bad["repair"]["receipt"]["status"], "certified")
        self.assertTrue(bad["repair_reads"])
        # Construct a fully reconciled record for a policy that stopped before reading.
        bad.update(
            reads=[],
            repair_journal=[],
            observation_units=0,
            repair_reads=0,
            after_acquisition=deepcopy(bad["before_repair"]),
            certificate=None,
            memory_after=deepcopy(bad["memory_before"]),
            after_retention=deepcopy(bad["before_repair"]),
        )
        bad["retained_state_bytes"] = len(encoded(bad["memory_after"]))
        self.assertFalse(check_round(bad))
        bad["repair"] = None
        self.assertFalse(check_round(bad))

    def test_rehashed_journal_with_false_meaning_is_rejected(self):
        rows, _, _ = episode("s", "000", "clean", 2, "ledger")
        bad = deepcopy(rows[0])
        event = bad["journal_events"][-1]
        event["data"]["answer"] = 1
        event["sha256"] = digest({k: v for k, v in event.items() if k != "sha256"})
        bad["journal_head"] = event["sha256"]
        bad["journal_delta_bytes"] = sum(
            len(encoded(e)) + 1 for e in bad["journal_events"]
        )
        self.assertFalse(check_round(bad))

    def test_independent_episode_check_binds_history_and_interventions(self):
        rows, labels, header = recorded_episode(method="checklist")
        self.assertTrue(check_episode(rows, labels, header, "000"))
        # A valid isolated round cannot replace a round with a different memory history.
        forged = round_step(
            [],
            registry("clean", 3),
            "s",
            3,
            "checklist",
            2,
            Oracle("000", "clean", "s", 3, 2),
        )
        forged.update(episode=0, condition="clean")
        self.assertTrue(check_round(forged))
        changed, changed_labels = deepcopy(rows), deepcopy(labels)
        changed[3] = forged
        label = score(forged, "000", labels[2]["stages"]["after_retention"]["correct"])
        label.update(episode=0, round=3, world="000")
        changed_labels[3] = label
        self.assertFalse(check_episode(changed, changed_labels, header, "000"))
        # Re-labelling the condition cannot turn a clean history into withdrawal.
        header["condition"] = "withdrawal"
        for row in rows:
            row["condition"] = "withdrawal"
        self.assertTrue(all(check_round(row) for row in rows))
        self.assertFalse(check_episode(rows, labels, header, "000"))

    def test_independent_truth_checker_rejects_producer_and_sidecar_errors(self):
        rows, labels, header = recorded_episode(condition="trusted_misreport")
        self.assertTrue(check_episode(rows, labels, header, "000"))
        bad = deepcopy(labels[5])
        bad["target_outcome"] = "correct"
        previous = labels[4]["stages"]["after_retention"]["correct"]
        self.assertFalse(check_truth(rows[5], bad, "000", previous))
        with patch("witnessed_decisions.longitudinal.score", return_value={}):
            with self.assertRaisesRegex(RuntimeError, "truth adjudication"):
                episode("s", "000", "clean", 1, "checklist")

    def test_ledger_sequence_genesis_and_raw_envelope_are_bound(self):
        rows, labels, header = recorded_episode()
        self.assertTrue(check_episode(rows, labels, header, "000"))
        bad_header = deepcopy(header)
        bad_header["ledger_genesis"]["policy"]["enabled"] = True
        self.assertFalse(check_episode(rows, labels, bad_header, "000"))
        changed = deepcopy(rows)
        changed[1]["journal_events"][0]["sequence"] += 1
        self.assertFalse(check_episode(changed, labels, header, "000"))
        bad = deepcopy(rows[1])
        bad["memory_before"][0]["hidden_bits"] = [0, 0, 0]
        self.assertFalse(check_round(bad))
        bad = deepcopy(rows[1])
        bad["registry"]["A1"]["active"] = 1
        self.assertFalse(check_round(bad))

    def test_oracle_and_round_reject_invalid_or_mismatched_context(self):
        for t in (-1, True, 10):
            with self.assertRaises(ValueError):
                Oracle("000", "clean", "s", t, 1)
        with self.assertRaises(ValueError):
            Oracle("000", "clean", "", 0, 1)
        for scope, t in (("other", 0), ("s", 1)):
            oracle = Oracle("000", "clean", scope, t, 1)
            with self.assertRaises(ValueError):
                round_step([], registry("clean", 0), "s", 0, "checklist", 1, oracle)
        oracle = Oracle("000", "clean", "s", 0, 1)
        oracle.read("x")
        with self.assertRaises(ValueError):
            round_step([], registry("clean", 0), "s", 0, "checklist", 1, oracle)

    def test_plan_scalar_coercions_and_extra_payloads_are_rejected(self):
        rows, _, _ = episode("s", "000", "clean", 2, "answer_only")
        for field, value in (
            ("version", True),
            ("budget", False),
            ("worst_cost", False),
        ):
            bad = deepcopy(rows[0])
            bad["certificate"]["receipt"][field] = value
            self.assertFalse(check_round(bad))
        bad = deepcopy(rows[0])
        bad["certificate"]["receipt"]["tree"]["hidden_bits"] = [0, 0, 0]
        self.assertFalse(check_round(bad))

    def test_independent_coverage_rejects_duplicate_or_missing_cases(self):
        headers, worlds = [], []
        for i, (scope, world, condition, budget, method) in enumerate(design()):
            headers.append(
                dict(
                    episode=i,
                    scope=scope,
                    condition=condition,
                    budget=budget,
                    method=method,
                )
            )
            worlds.append(world)
        self.assertTrue(check_coverage(headers, worlds))
        self.assertFalse(check_coverage(headers[:-1], worlds[:-1]))
        changed = deepcopy(headers)
        changed[-1] = {**changed[-2], "episode": changed[-1]["episode"]}
        self.assertFalse(check_coverage(changed, worlds))
        changed = deepcopy(headers)
        changed[0]["budget"] = False
        self.assertFalse(check_coverage(changed, worlds))


if __name__ == "__main__":
    unittest.main()
