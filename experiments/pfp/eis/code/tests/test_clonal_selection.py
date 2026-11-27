"""Finite behavior, hostile input and custody checks; no native parity substitution."""
from __future__ import annotations

from dataclasses import asdict, FrozenInstanceError, replace
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from pfp_eis.clonal_selection import (
    ClonalCandidate, KillConditionReceipt, KillConditionRefusal, check_kill_condition,
)
from pfp_eis.self_panel import SelfPanel, SelfPanelEntry


def cases() -> dict:
    parent = ClonalCandidate("RULE-PARENT-001", "UNRESTRICTED_SOLVER_CLAIM", "outside")
    panel = SelfPanel.from_strings([
        "AuthorityEffect: None", "exact rational duality gap is zero", "clean fixture",
    ])
    rows = {}
    for key, pattern in (("invalid_regex", "broken_pattern([a-z"),
                         ("benign_match", r"duality\s+gap\s+is\s+zero"),
                         ("clean_nonmatch", "hallucinated_sign_free_meron_solution")):
        clone = ClonalCandidate("CLONE-" + key, parent.target_epitope, pattern, parent.rule_id)
        killed, record = check_kill_condition(clone, parent, panel)
        rows[key] = {"killed": killed, "record": asdict(record) if record is not None else None}
    return rows


class TestFiniteRuleMaintenance(unittest.TestCase):
    def setUp(self):
        self.parent = ClonalCandidate("parent", "external-defect", "outside")
        self.panel = SelfPanel.from_strings(["AuthorityEffect: None", "exact duality gap is zero"])
        self.clone = ClonalCandidate("clone", "external-defect", "duality", "parent")

    def test_invalid_regex_is_typed_refusal_and_parent_unchanged(self):
        before = asdict(self.parent)
        clone = replace(self.clone, match_pattern="broken([")
        killed, refusal = check_kill_condition(clone, self.parent, self.panel)
        self.assertFalse(killed)
        self.assertIs(type(refusal), KillConditionRefusal)
        self.assertEqual(refusal.code, "INVALID_MATCH_PATTERN")
        self.assertEqual((refusal.clone_id, refusal.parent_id), ("clone", "parent"))
        self.assertEqual((refusal.authority_effect, refusal.genesis_effect), ("None", "None"))
        self.assertIn("Invalid regular expression syntax", refusal.reason)
        self.assertEqual(asdict(self.parent), before)

    def test_benign_match_emits_record_without_retiring_either_candidate(self):
        before = (asdict(self.clone), asdict(self.parent))
        killed, receipt = check_kill_condition(self.clone, self.parent, self.panel)
        self.assertTrue(killed)
        self.assertIs(type(receipt), KillConditionReceipt)
        self.assertEqual(receipt.status, "PURGED_SELF_REACTIVE")
        self.assertEqual(receipt.violating_sample_id, "SP-MOCK-0002")
        self.assertEqual(receipt.violating_sample_digest,
                         hashlib.sha256(b"exact duality gap is zero").hexdigest())
        self.assertTrue(receipt.matches_inputs(self.clone, self.parent, self.panel))
        self.assertEqual((asdict(self.clone), asdict(self.parent)), before)
        with self.assertRaises(FrozenInstanceError):
            self.parent.rule_id = "retired"

    def test_clean_pattern_returns_no_record(self):
        killed, receipt = check_kill_condition(replace(self.clone, match_pattern="absent"),
                                               self.parent, self.panel)
        self.assertFalse(killed)
        self.assertIsNone(receipt)

    def test_incompatible_regex_flags_are_typed_refusal(self):
        clone = replace(self.clone, match_pattern="(?a)(?u)a")
        before = asdict(self.parent)
        killed, refusal = check_kill_condition(clone, self.parent, SelfPanel.from_strings(["a"]))
        self.assertFalse(killed)
        self.assertIs(type(refusal), KillConditionRefusal)
        self.assertEqual(refusal.code, "INVALID_MATCH_PATTERN")
        self.assertEqual(asdict(self.parent), before)

    def test_repeat_overflow_is_typed_refusal(self):
        clone = replace(self.clone, match_pattern="a{4294967295}")
        before = asdict(self.parent)
        killed, refusal = check_kill_condition(clone, self.parent, SelfPanel.from_strings(["a"]))
        self.assertFalse(killed)
        self.assertIs(type(refusal), KillConditionRefusal)
        self.assertEqual(refusal.code, "INVALID_MATCH_PATTERN")
        self.assertEqual(asdict(self.parent), before)

    def test_surrogate_text_is_rejected_before_candidate_hashing(self):
        valid = replace(self.clone, match_pattern="\U0001f600")
        panel = SelfPanel.from_strings(["\U0001f600"])
        killed, receipt = check_kill_condition(valid, self.parent, panel)
        self.assertTrue(killed)
        self.assertTrue(receipt.matches_inputs(valid, self.parent, panel))
        for value in ("\ud83d\ude00", "\ud800", "\udfff"):
            for field in ("rule_id", "target_epitope", "match_pattern", "parent_id"):
                with self.subTest(field=field, value=repr(value)), self.assertRaises(ValueError):
                    replace(valid, **{field: value})

    def test_first_match_and_ignorecase_follow_the_source_contract(self):
        panel = SelfPanel.from_strings(["DUALITY", "duality"])
        _, receipt = check_kill_condition(self.clone, self.parent, panel)
        self.assertEqual(receipt.violating_sample_id, "SP-MOCK-0001")

    def test_receipt_digest_matches_independent_canonical_body(self):
        _, receipt = check_kill_condition(self.clone, self.parent, self.panel)
        body = asdict(receipt)
        sealed = body.pop("canonical_hash")
        encoded = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
        self.assertEqual(sealed, hashlib.sha256(encoded).hexdigest())
        self.assertEqual((body["authority_effect"], body["genesis_effect"]), ("None", "None"))
        self.assertEqual(KillConditionReceipt(**json.loads(json.dumps(asdict(receipt)))), receipt)

    def test_one_byte_changes_break_all_input_bindings(self):
        _, receipt = check_kill_condition(self.clone, self.parent, self.panel)
        panel = SelfPanel.from_strings(["AuthorityEffect: None", "exact duality gap is zerO"])
        self.assertFalse(receipt.matches_inputs(self.clone, self.parent, panel))
        self.assertFalse(receipt.matches_inputs(replace(self.clone, match_pattern="Duality"),
                                                self.parent, self.panel))
        self.assertFalse(receipt.matches_inputs(self.clone,
                                                replace(self.parent, match_pattern="Outside"),
                                                self.panel))
        _, changed = check_kill_condition(self.clone, self.parent, panel)
        self.assertNotEqual(receipt.canonical_hash, changed.canonical_hash)

    def test_changed_receipt_fields_fail_even_after_serialization(self):
        _, receipt = check_kill_condition(self.clone, self.parent, self.panel)
        for key, value in (("clone_id", "forged"), ("violating_sample_digest", "0" * 64),
                           ("self_panel_digest", "0" * 64), ("status", "PROMOTED"),
                           ("authority_effect", "Gate"), ("genesis_effect", "Derived")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                KillConditionReceipt(**{**asdict(receipt), key: value})
        for key in asdict(receipt):
            if key in {"status", "authority_effect", "genesis_effect"}:
                continue
            payload = asdict(receipt)
            del payload[key]
            with self.subTest(missing=key), self.assertRaises(TypeError):
                KillConditionReceipt(**payload)
        with self.assertRaises(TypeError):
            KillConditionReceipt(**{**asdict(receipt), "verified": True})

    def test_panel_rejects_forged_content_seals_counts_and_duplicate_ids(self):
        entry = self.panel.entries[0]
        for change in ({"content": entry.content + "!"}, {"content_sha256": "z" * 64}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                replace(entry, **change)
        for change in ({"sealed_sha256": "0" * 64}, {"fixture_count": True},
                       {"entries": (entry, entry)}, {"authority_effect": "Gate"},
                       {"genesis_effect": "Derived"}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                replace(self.panel, **change)

    def test_empty_or_wrong_panel_input_is_refused(self):
        for value in ([], (), "one fixture", None):
            with self.subTest(value=value), self.assertRaises(ValueError):
                SelfPanel.from_strings(value)
        with self.assertRaises(TypeError):
            SelfPanel.from_strings([True])
        with self.assertRaises(TypeError):
            check_kill_condition(self.clone, self.parent, ["duality"])
        with self.assertRaises(TypeError):
            SelfPanelEntry(entry_id="missing", content="digest")

    def test_exact_types_and_parent_binding_are_required(self):
        for value in (True, 1, "", None):
            with self.subTest(value=value), self.assertRaises(ValueError):
                replace(self.clone, match_pattern=value)
        for clone in (replace(self.clone, parent_id="foreign"),
                      replace(self.clone, rule_id=self.parent.rule_id)):
            with self.subTest(clone=clone), self.assertRaises(ValueError):
                check_kill_condition(clone, self.parent, self.panel)
        class OtherCandidate(ClonalCandidate):
            pass
        with self.assertRaises(TypeError):
            check_kill_condition(OtherCandidate("c", "e", "duality", "parent"),
                                 self.parent, self.panel)
        with self.assertRaises(TypeError):
            ClonalCandidate(rule_id="missing", target_epitope="pattern")

    def test_effect_tags_require_exact_strings(self):
        class PretendNone:
            def __eq__(self, other):
                return True
        with self.assertRaises(ValueError):
            KillConditionRefusal("clone", "parent", "broken([", "syntax", code=PretendNone())
        for field in ("authority_effect", "genesis_effect"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                replace(self.panel, **{field: PretendNone()})
            with self.subTest(refusal=field), self.assertRaises(ValueError):
                KillConditionRefusal("clone", "parent", "broken([", "syntax", **{field: PretendNone()})

    def test_deterministic_replay_outcomes_and_digest(self):
        first, second = cases(), cases()
        self.assertEqual(first, second)
        self.assertFalse(first["invalid_regex"]["killed"])
        self.assertEqual(first["invalid_regex"]["record"]["code"], "INVALID_MATCH_PATTERN")
        self.assertTrue(first["benign_match"]["killed"])
        self.assertIsNone(first["clean_nonmatch"]["record"])

    def test_crosswalk_keeps_native_narrows_and_stale_link(self):
        crosswalk = json.loads((Path(__file__).resolve().parents[2] /
                                "docs/source_crosswalk.json").read_text(encoding="utf-8"))
        relations = {(r["from"], r["to"]): r["relation"] for r in crosswalk["evidence_relations"]}
        self.assertEqual(relations[("AUDIT-P006-009", "ATL-P006-009")], "states_same_claim_as")
        self.assertEqual(relations[("NATIVE-EIS-001", "ATL-P006-009")], "narrows")
        self.assertEqual(crosswalk["source_revision"],
                         "23af7a1bce7c45ff40931be7a227fbcfcce420d7")
        self.assertFalse(crosswalk["stale_locator"]["exists_at_source_pin"])
        self.assertEqual(crosswalk["authority_effect"], "None")
        self.assertEqual(crosswalk["genesis_effect"], "None")


if __name__ == "__main__":
    if sys.argv[1:] == ["--replay"]:
        print(json.dumps(cases(), sort_keys=True, separators=(",", ":")))
    else:
        unittest.main()
