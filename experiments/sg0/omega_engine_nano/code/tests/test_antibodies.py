"""Executable checks for candidate antibodies (R09) and verification audit scope (R05)."""
from __future__ import annotations

import json
import unittest
from pathlib import Path

from omega_engine_nano.code.verification import CHECKER_VERSION, audit_verification

ANTIBODY_PATH = Path(__file__).resolve().parents[3] / "operad_walk_2027" / "candidate_antibodies.json"


def _triggers(case: dict) -> bool:
    kind = case["kind"]
    if kind == "middle_port_erasure":
        dom = case["domain"]
        reports, demands = case["reports"], case["demands"]
        return any(
            reports[a] == reports[b] and demands[a] != demands[b]
            for i, a in enumerate(dom) for b in dom[i + 1:]
        ) and case["admitted_by_name_only"]
    if kind == "syntactic_promotion":
        return case["well_typed"] and not case["demand_checked"] and case["claimed_semantic_valid"]
    if kind == "schema_proliferation":
        return case["action"] == "add_field" and case["field_count_argument_only"] and not case["expressivity_proof"]
    if kind == "absence_claim":
        return case["claimed_status"] == "absent" and not case["obstruction_observed"] and not case["exhaustion_certificate"]
    if kind == "absence_requires_witness":
        return case["evidence_kind"] == "absence_certificate" and case["requires_obstruction_pair"]
    if kind == "budget_compose":
        return (case["cost_first"] + case["cost_second"] > case["budget"]) or not case["global_checked"]
    if kind == "coherence_claim":
        return case["associator_declared"] and not (case["parenthesizations_checked"] and case["demand_preserved"])
    if kind == "claim_resurrection":
        return case["superseded"] and case["reasserted"] and not case["new_justification"]
    if kind == "host_check_promotion":
        return case["evidence_class"] != "kernel_proof" and case["claimed_general_proof"]
    if kind == "refusal_control":
        return case["has_target_failure"] and not case["has_admissible_control"]
    raise ValueError(f"unknown antibody fixture kind: {kind}")


class AntibodyAndAuditTests(unittest.TestCase):
    def test_all_candidate_antibodies_separate_fail_and_control(self) -> None:
        data = json.loads(ANTIBODY_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["schema"], "nano.candidate-antibodies/v1")
        self.assertEqual(data["authority_effect"], "None")
        self.assertEqual(len(data["antibodies"]), 10)
        for ab in data["antibodies"]:
            self.assertEqual(ab["status"], "candidate")
            self.assertFalse(ab["admitted"])
            self.assertTrue(_triggers(ab["failing_case"]), f"{ab['id']} failed to trigger on failing_case")
            self.assertFalse(_triggers(ab["admissible_case"]), f"{ab['id']} falsely triggered on admissible_case")

    def test_audit_verification_never_promotes_checked_to_proof(self) -> None:
        check = {"kind": "compose", "payload": {"before": {"a": "0"}, "middle": {"b": "0"}, "after": {"c": "0"}, "first": {"a": "b"}, "second": {"b": "c"}}}
        verification = {"status": "checked", "scope": "two finite rewrites and their composite"}
        receipt = audit_verification(check, verification, claim_statement="Test claim.")
        self.assertEqual(receipt["checker_version"], CHECKER_VERSION)
        self.assertEqual(receipt["evidence_class"], "finite_fixture_check")
        self.assertFalse(receipt["is_general_proof"])
        self.assertFalse(receipt["promotes_to_theorem"])
        self.assertFalse(receipt["operational_admission"])
        self.assertIsNotNone(receipt["claim_sha256"])
        self.assertIsNotNone(receipt["payload_sha256"])


if __name__ == "__main__":
    unittest.main()
