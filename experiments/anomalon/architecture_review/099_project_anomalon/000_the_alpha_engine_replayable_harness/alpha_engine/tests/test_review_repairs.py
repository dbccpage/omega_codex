"""Regression tests for the repairs made after the GAP-007 PR #349 review."""

from __future__ import annotations

import dataclasses
import tempfile
import unittest
from pathlib import Path

from alpha_engine.branch import ExploreSubset, explore
from alpha_engine.candidates import Bounds
from alpha_engine.claim_gate import assess
from alpha_engine.custody import CustodyChain, Pin, sha256_file
from alpha_engine.dcnf import DCNFViolation, check_kind_and_grade
from alpha_engine.engine import License, apply_authorized, attach_branches, evaluate, genesis_l_node
from alpha_engine.grades import Grade
from alpha_engine.refusal import GUARDED_FORMS, GUARDED_WORDS, guarded_word_ok


def _child():
    return attach_branches(evaluate(genesis_l_node(), "mu1", Bounds(max_arity=2))).children[0]


class TestApplyAuthorizedTrustsOnlyItsOwnEvaluation(unittest.TestCase):
    def setUp(self) -> None:
        self.child = _child()
        self.lic = License(True, "operator", "unary", 0)

    def test_honest_evaluation_applies(self) -> None:
        self.assertIsNotNone(apply_authorized(self.child, self.lic))

    def test_forged_classes_are_refused(self) -> None:
        er = self.child.eval_result
        assert er is not None
        other = attach_branches(evaluate(genesis_l_node(), "mu2", Bounds(max_arity=2))).children[-1]
        forged = dataclasses.replace(er, classes=er.classes + ((other.proposals[-1].delta,),))
        node = dataclasses.replace(self.child, eval_result=forged)
        self.assertIsNone(apply_authorized(node, self.lic))

    def test_evaluation_without_bounds_is_refused(self) -> None:
        er = self.child.eval_result
        assert er is not None
        node = dataclasses.replace(self.child, eval_result=dataclasses.replace(er, bounds=None))
        self.assertIsNone(apply_authorized(node, self.lic))

    def test_unevaluated_node_is_refused(self) -> None:
        self.assertIsNone(
            apply_authorized(dataclasses.replace(self.child, eval_result=None), self.lic)
        )

    def test_non_string_granter_or_scope_is_refused_not_raised(self) -> None:
        for granter, scope in ((None, "unary"), ("operator", None), (7, "unary")):
            self.assertIsNone(apply_authorized(self.child, License(True, granter, scope, 0)))  # type: ignore[arg-type]


class TestGuardedWords(unittest.TestCase):
    def test_one_table_serves_both_checkers(self) -> None:
        self.assertEqual(set(GUARDED_FORMS), set(GUARDED_WORDS))
        for forms in GUARDED_FORMS.values():
            for word in forms:
                self.assertFalse(guarded_word_ok(word, False), word)
                with self.assertRaises(DCNFViolation):
                    check_kind_and_grade("chosen", Grade.REPRESENTATION, f"the {word} choice", "")

    def test_different_claims_are_not_guarded(self) -> None:
        for text in (
            "tied minima retained",
            "the minimum cost",
            "task completed",
            "degrees of freedom",
        ):
            check_kind_and_grade("chosen", Grade.REPRESENTATION, text, "")

    def test_invisible_word_splitters_are_removed(self) -> None:
        for splitter in (
            "\u0336",
            "\u0301",
            "\x00",
            "\x1f",
            "\u2028",
            "\u2029",
            "\u200b",
            "\u0085",
        ):
            with self.assertRaises(DCNFViolation, msg=repr(splitter)):
                check_kind_and_grade("chosen", Grade.REPRESENTATION, f"fo{splitter}rced", "")

    def test_ascii_whitespace_still_separates_words(self) -> None:
        with self.assertRaises(DCNFViolation):
            check_kind_and_grade("chosen", Grade.REPRESENTATION, "semi\nfree", "")


class TestClaimGateComparesTypesAtEveryDepth(unittest.TestCase):
    def test_nested_bool_is_not_int(self) -> None:
        for left, right in (
            ([1], [True]),
            ({"a": 1}, {"a": True}),
            ([[0]], [[False]]),
            ({"a": 1}, {"b": 1}),
        ):
            got = assess({"kind": "replay_equality", "replayed": left, "claimed": right})
            self.assertEqual(got["status"], "REFUSED", (left, right))
        got = assess(
            {"kind": "replay_equality", "replayed": {"a": [1, "x"]}, "claimed": {"a": [1, "x"]}}
        )
        self.assertEqual(got["status"], "CERTIFIED")


class TestCustodyAliases(unittest.TestCase):
    def test_path_aliases_are_one_pin(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "a.txt").write_bytes(b"x")
            digest = sha256_file(root / "a.txt")
            bad = CustodyChain(root, (Pin("a.txt", digest), Pin("./a.txt", digest))).verify()
            self.assertEqual(bad, ["duplicate:./a.txt"])
            self.assertEqual(CustodyChain(root, (Pin("a.txt", digest),)).verify(), [])


class TestExploreJustification(unittest.TestCase):
    def test_blank_justification_is_a_violation_not_a_prune(self) -> None:
        for blank in ("", "   "):
            with self.assertRaises(DCNFViolation):
                explore(
                    genesis_l_node(),
                    ExploreSubset((0,), justification=blank),
                    "mu1",
                    Bounds(max_arity=2),
                )


if __name__ == "__main__":
    unittest.main()
