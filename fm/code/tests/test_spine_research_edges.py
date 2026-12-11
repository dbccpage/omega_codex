"""Controls for the reviewed research links and their mathematical terms."""
import copy
import json
import unittest

from audit_lean_sources import PACKAGE, check_reviewed_inferences


class ResearchEdgeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.baseline = json.loads((PACKAGE / "flat_sources.json").read_bytes())["research_spine"]
        check_reviewed_inferences(cls.baseline)

    def setUp(self):
        self.spine = copy.deepcopy(self.baseline)

    def edge(self, kind, dst):
        return next(e for e in self.spine["edges"] if e["kind"] == kind and e["to"] == dst)

    def test_integer_readout_cannot_supply_the_relation_premises(self):
        self.edge("bridge", "apart")["from"] = "reading"
        with self.assertRaisesRegex(ValueError, "Unreviewed inference"):
            check_reviewed_inferences(self.spine)

    def test_rebinding_both_witness_and_conclusion_does_not_create_a_bridge(self):
        theorem = self.spine["nodes"]["reading"]["declaration"]
        self.spine["nodes"]["apart"]["declaration"] = theorem
        self.edge("bridge", "apart")["witness"] = theorem
        with self.assertRaisesRegex(ValueError, "declaration endpoints"):
            check_reviewed_inferences(self.spine)

    def test_nonzero_comparison_requires_diagonal_zero(self):
        edges = self.spine["edges"]
        edges.remove(self.edge("holds_on_terms", "terms/diagonal"))
        with self.assertRaisesRegex(ValueError, "reviewed terms for nonzero"):
            check_reviewed_inferences(self.spine)

    def test_diagonal_zero_cannot_replace_zero_reflection(self):
        self.edge("holds_on_terms", "terms/pairZeroReflectsEquality")["to"] = "terms/diagonal"
        with self.assertRaisesRegex(ValueError, "reviewed terms for witnessNonzero"):
            check_reviewed_inferences(self.spine)

    def test_standard_ray_arguments_and_lean_application_must_agree(self):
        instance = self.edge("instance", "sphere")
        for changes in (
            {"arguments": ["0", "0", "0"]},
            {"checked_application": "False.elim"},
            {"arguments": ["0", "0", "0"],
             "checked_application": instance["checked_application"].replace("1 0 0", "0 0 0")},
        ):
            with self.subTest(changes=changes):
                original = instance.copy()
                instance.update(changes)
                with self.assertRaisesRegex(ValueError, "instance arguments or application"):
                    check_reviewed_inferences(self.spine)
                instance.update(original)

    def test_recorded_rejection_cannot_quietly_become_open_again(self):
        self.edge("counterexample_to", "universalProgress")["kind"] = "proposed_open"
        with self.assertRaisesRegex(ValueError, "Missing reviewed inferences"):
            check_reviewed_inferences(self.spine)

    def test_counterexample_binds_the_claim_it_refutes(self):
        self.spine["nodes"]["universalProgress"]["question"] = "Some funded live response resolves the obstruction."
        with self.assertRaisesRegex(ValueError, "Unreviewed inference"):
            check_reviewed_inferences(self.spine)
