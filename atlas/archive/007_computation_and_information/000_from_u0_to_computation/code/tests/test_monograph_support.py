"""The support seed joins the vision verification table to the file register."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import monograph_disposition as disposition
import monograph_support as support


def _row(path: str) -> dict:
    return {
        "ledger_id": "p2",
        "section": "1",
        "declaration_or_test": "orient",
        "limit": "a supplied carrier or end",
        "path": path,
    }


class MonographSupport(unittest.TestCase):
    def test_seed_matches_the_verification_table_and_the_register(self) -> None:
        rows = support.seed_rows()
        ledger = support.load_ledger()
        accepted = {entry["id"] for entry in ledger["accepted"]}
        dropped = {entry["id"] for entry in ledger["dropped"]}
        register = {item["path"] for item in disposition.load_register()}
        self.assertEqual(support.check_rows(rows, rows, register, accepted, dropped), [])
        self.assertEqual(support.load_support(), rows)
        self.assertEqual(len(rows), 103)
        self.assertEqual(len({row["declaration_or_test"] for row in rows}), 103)
        self.assertTrue(all(set(row) == set(support.REQUIRED) for row in rows))
        seeded = {part.strip() for row in rows for part in row["ledger_id"].split(",")}
        self.assertEqual(seeded, accepted)
        self.assertTrue(seeded.isdisjoint(dropped))
        self.assertTrue(all(row["path"] in register for row in rows))
        self.assertLess(len(rows), len(register))
        self.assertLess(len({row["path"] for row in rows}), len(register))
        self.assertFalse(any("admission" in row["limit"].lower() for row in rows))
        self.assertNotIn(b"\r", (support.REPO / support.SUPPORT).read_bytes())
        support_row = disposition.classify(disposition.SUPPORT_MAP)
        self.assertEqual(support_row["class"], "FROZEN_EVIDENCE")
        self.assertFalse(support_row["needs_review"])
        self.assertIn("not the whole book", support_row["reason"])
        self.assertEqual(disposition.classify(disposition.SUPPORT_CODE)["class"], "CHECK")

    def test_open_entries_stay_open_and_the_choice_control_is_separate(self) -> None:
        rows = {row["declaration_or_test"]: row for row in support.seed_rows()}
        ledger = {entry["id"]: entry for entry in support.load_ledger()["accepted"]}
        shared = rows["p_iff"]
        self.assertEqual(shared["section"], "5, 12")
        self.assertEqual(shared["ledger_id"], "p8, p17")
        self.assertIn("OWE-51 open", shared["limit"])
        self.assertIn("The open ledger entry stays open", shared["limit"])
        control = rows["infinitely_often"]
        proved = rows["positive_circuit"]
        self.assertEqual(control["path"], proved["path"])
        self.assertIn("Axioms: [Classical.choice, Quot.sound, propext].", control["limit"])
        self.assertNotIn("sorryAx", control["limit"])
        self.assertNotIn("finite size must exist at every length", control["limit"])
        self.assertIn("finite size must exist at every length", proved["limit"])
        self.assertNotIn("Classical.choice", proved["limit"])
        self.assertIn("no device reading", rows["crossing_residuals"]["limit"])
        for row in rows.values():
            kinds = [ledger[part.strip()]["kind"] for part in row["ledger_id"].split(",")]
            if "open" in kinds and row["declaration_or_test"] != "infinitely_often":
                self.assertIn("The open ledger entry stays open", row["limit"])
            if "open" not in kinds:
                self.assertNotIn("The open ledger entry stays open", row["limit"])

    def test_item_seven_splits_the_checker_from_the_obstruction(self) -> None:
        rows = {row["declaration_or_test"]: row for row in support.seed_rows()}
        self.assertEqual(rows["checkC_cost_cubic"]["ledger_id"], "p10")
        self.assertEqual(rows["checkC_fst"]["ledger_id"], "p10")
        self.assertEqual(rows["checkC_cost_cubic"]["path"], support.VERIFICATION)
        self.assertEqual(rows["blindSearch_refusal_tries"]["ledger_id"], "p11")
        self.assertEqual(rows["of_map_needs_injective"]["ledger_id"], "p11")
        self.assertEqual(rows["not_closed_of_unbounded"]["ledger_id"], "p11")
        for name in ("blindSearch_refusal_tries", "of_map_needs_injective", "not_closed_of_unbounded"):
            self.assertEqual(rows[name]["path"], support.VERIFICATION)
            self.assertNotIn("complexity.py", rows[name]["path"])
        blind = rows["blindSearch_refusal_tries"]["limit"]
        letter_map = rows["of_map_needs_injective"]["limit"]
        self.assertNotIn("injective", blind)
        self.assertNotIn("only when that map is injective", rows["not_closed_of_unbounded"]["limit"])
        self.assertIn("Reach.map_reach", letter_map)
        self.assertIn("every letter map", letter_map)
        self.assertIn("Reach.of_map", letter_map)
        self.assertIn("[true] does not reach [false]", letter_map)
        self.assertNotIn("only when that map is injective", letter_map)
        self.assertFalse(any("only when that map is injective" in row["limit"] for row in rows.values()))
        self.assertEqual(rows["halts_iff"]["path"], support.VERIFICATION)
        bridge = "atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean"
        self.assertEqual(rows["signed_and_gi_cancellation_break_support"]["path"], bridge)
        self.assertEqual(rows["signed_and_gi_cancellation_break_support"]["ledger_id"], "p31")
        swap2 = rows["swap2_schedule_vs_history_class_counts"]
        self.assertEqual(swap2["ledger_id"], "p32")
        self.assertEqual(swap2["section"], "24")
        self.assertEqual(swap2["path"], bridge)
        self.assertEqual(swap2["limit"], "HOST; RULES; COST")
        self.assertNotIn("The open ledger entry stays open", swap2["limit"])
        fibre = rows["fibre_descent_vs_fibre_aggregation"]
        self.assertEqual(fibre["ledger_id"], "p33")
        self.assertEqual(fibre["section"], "25")
        self.assertEqual(fibre["path"], bridge)
        self.assertEqual(fibre["limit"], "HOST; ALGEBRA")
        self.assertNotIn("The open ledger entry stays open", fibre["limit"])
        self.assertNotEqual(fibre["ledger_id"], swap2["ledger_id"])
        self.assertEqual(list(rows)[-1], "fibre_descent_vs_fibre_aggregation")
        self.assertEqual(rows["leftover_with_still_picture"]["path"], support.VERIFICATION)
        self.assertEqual(rows["residual_does_not_entail_authorization"]["path"], support.VERIFICATION)

    def test_evidence_names_the_module_with_the_declaration(self) -> None:
        rows = {row["declaration_or_test"]: row for row in support.seed_rows()}
        for name in (
            "backlog_bounded_iff",
            "threshold_trichotomy",
            "syntactic_halt_does_not_select_terminal_policy",
            "syntactic_halt_does_not_select_direct_machine_policy",
            "inspect",
        ):
            self.assertEqual(rows[name]["path"], support.VERIFICATION)
            self.assertNotIn("computation_proofs.md", rows[name]["path"])
        self.assertEqual(rows["p_iff"]["path"], "atlas/archive/007_computation_and_information/000_from_u0_to_computation/dag/derivations/tape_classes.md")
        self.assertEqual(rows["telescope"]["path"], "atlas/archive/007_computation_and_information/000_from_u0_to_computation/papers/from_u0_to_computation_paper.md")
        wrong = "Lean: `fm/lean/Math/Computation/QcRepairQueue.lean::backlog_bounded_iff`,"
        host = "lean4/Computation/FaultToleranceRecurrences.lean"
        module = "Computation.FaultToleranceRecurrences"
        self.assertFalse(support.line_identifies(wrong, module, "backlog_bounded_iff", host))
        self.assertFalse(
            support.line_identifies(
                "`fm/lean/Math/Computation/QcConcatenation.lean::threshold_trichotomy`",
                module,
                "threshold_trichotomy",
                host,
            )
        )
        self.assertTrue(
            support.line_identifies(
                "`Computation.FaultToleranceRecurrences.backlog_bounded_iff`",
                module,
                "backlog_bounded_iff",
                host,
            )
        )
        english = "A clean decider can inspect its output. This establishes `StandardTapeClasses.p_iff`."
        tape_host = "lean4/Computation/StandardTapeClasses.lean"
        tape_module = "Computation.StandardTapeClasses"
        self.assertFalse(support.line_identifies(english, tape_module, "inspect", tape_host))
        self.assertTrue(support.line_identifies(english, tape_module, "p_iff", tape_host))

    def test_two_slot_counterexample_is_not_the_positive_theorem(self) -> None:
        rows = {row["declaration_or_test"]: row for row in support.seed_rows()}
        positive = rows["toBool_counterpart"]["limit"]
        counter = rows["toBool_counterpart_needs_two_slot"]["limit"]
        self.assertIn("two-slot coverage", positive)
        self.assertIn("fixed-point-free involution", positive)
        self.assertNotIn("fixed-point-free involution", counter)
        self.assertIn("Successor on Nat", counter)
        self.assertIn("not an involution", counter)
        self.assertIn("no two-slot coverage", counter)
        self.assertIn("reference 0", counter)
        self.assertIn("readings of 1 and 2 coincide", counter)
        self.assertNotEqual(positive, counter)

    def test_control_axioms_must_equal_the_verification_cell(self) -> None:
        text = (support.REPO / support.VERIFICATION).read_text(encoding="utf-8")
        needle = "[Classical.choice, Quot.sound, propext]"
        self.assertEqual(text.count(needle), 1)
        self.assertEqual(support.parse_axioms(needle), support.CONTROL_AXIOMS)
        self.assertEqual(support.control_limit(needle), support.control_limit("`" + needle + "`"))
        mutated = text.replace(needle, "[Classical.choice, Quot.sound, propext, sorryAx]", 1)
        with self.assertRaises(ValueError) as caught:
            support.seed_rows(verification_text=mutated)
        self.assertIn("sorryAx", str(caught.exception))
        self.assertIn("infinitely_often", str(caught.exception))
        with self.assertRaises(ValueError):
            support.control_limit("[Classical.choice]")
        original = support.seed_rows
        def fail_axioms(*_args, **_kwargs):
            raise ValueError(str(caught.exception))
        support.seed_rows = fail_axioms
        try:
            errors = support.check()
        finally:
            support.seed_rows = original
        self.assertEqual(errors, [str(caught.exception)])

    def test_class_and_chapter_fails(self) -> None:
        errors = support.check_rows(
            [{"class": "CHECK", "chapter": 6}],
            expected=[],
            register_paths=set(),
            accepted_ids=set(),
            dropped_ids=set(),
        )
        self.assertTrue(any("only a class and a chapter" in error for error in errors))

    def test_path_absent_from_the_register_fails(self) -> None:
        row = _row("atlas/archive/007_computation_and_information/000_from_u0_to_computation/missing.md")
        errors = support.check_rows(
            [row],
            expected=[row],
            register_paths={"atlas/archive/007_computation_and_information/000_from_u0_to_computation/paper.md"},
            accepted_ids={"p2"},
            dropped_ids=set(),
        )
        self.assertTrue(any("not in the register" in error for error in errors))

    def test_dropped_ledger_id_fails(self) -> None:
        row = _row("atlas/archive/007_computation_and_information/000_from_u0_to_computation/paper.md")
        row["ledger_id"] = "p0"
        errors = support.check_rows(
            [row],
            expected=[row],
            register_paths={row["path"]},
            accepted_ids={"p2"},
            dropped_ids={"p0"},
        )
        self.assertTrue(any("dropped ledger id p0" in error for error in errors))

    def test_section_mismatch_fails(self) -> None:
        rows = support.seed_rows()
        changed = dict(rows[0])
        changed["section"] = "0"
        errors = support.check_rows(
            [changed, *rows[1:]],
            expected=rows,
            register_paths={row["path"] for row in rows},
            accepted_ids={part.strip() for row in rows for part in row["ledger_id"].split(",")},
            dropped_ids=set(),
        )
        self.assertTrue(any("section does not match the verification table" in error for error in errors))

    def test_an_unused_register_file_does_not_fail(self) -> None:
        row = _row("atlas/archive/007_computation_and_information/000_from_u0_to_computation/paper.md")
        errors = support.check_rows(
            [row],
            expected=[row],
            register_paths={row["path"], "atlas/archive/007_computation_and_information/000_from_u0_to_computation/README.md"},
            accepted_ids={"p2"},
            dropped_ids=set(),
        )
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
