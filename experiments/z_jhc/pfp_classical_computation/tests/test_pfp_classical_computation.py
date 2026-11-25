"""Comprehensive offline verification, mutation, tamper, and hygiene suite for WF_ZJHC_CLASSICAL_COMPUTATION.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

PKG_ROOT = Path(__file__).resolve().parents[1]
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from pfp_cc.canonical import (
    check_zero_float_ast,
    find_hype_words,
    load_json_strict,
    parse_json_strict_bytes,
)
from pfp_cc.immune import FailureAndRuleLedger, screen_all_candidates
from pfp_cc.operad_runner import audit_operad_catalog, verify_operad_body_with_probes
from pfp_cc.oracles import (
    audit_textbook_definitions,
    check_chart_family,
    grade_task_reply,
)
from pfp_cc.prompt_family import (
    CallRecordV1,
    FitnessV1,
    PromptFamilyV1,
    PromptNodeV1,
    ReaderV1,
    RepairStepV1,
    ShapeV1,
    TerminalV1,
    replay_run_directory,
    validate_prompt_family,
)
from pfp_cc.workflow import assemble_prompt, load_yaml


class TestPfpClassicalComputation(unittest.TestCase):
    """Sovereign offline checks with negative controls and tamper detection."""

    def test_zero_float_in_exact_modules(self) -> None:
        """All exact evaluation/immune/operad/oracle Python modules contain zero floats."""
        for name in ("canonical.py", "oracles.py", "operad_runner.py", "immune.py", "prompt_family.py"):
            hits = check_zero_float_ast(PKG_ROOT / "pfp_cc" / name)
            self.assertEqual(hits, [], f"Float AST violation in {name}: {hits}")

    def test_strict_json_and_boolean_type_guards(self) -> None:
        """Duplicate keys and bool-vs-int coercion are refused fail-closed."""
        with self.assertRaises(ValueError):
            parse_json_strict_bytes(b'{"a": 1, "a": 2}')
        with self.assertRaises(ValueError):
            parse_json_strict_bytes(b'{"x": NaN}')

        bad_orbit = {
            "derived_under_policy": "SPK-001",
            "authority_effect": "None",
            "task_id": "CAL_02_FIN4_ORBIT_PARITY",
            "orbit_walk_step_6": False,  # bool False coerced as int 0 must FAIL!
            "orbit_walk_step_7": True,   # bool True coerced as int 1 must FAIL!
            "everywhere_free_involutive": True,
            "orbit_covers_whole_carrier": False,
            "unreached_elements": [2, 3],
        }
        res = grade_task_reply("CAL_02_FIN4_ORBIT_PARITY", bad_orbit)
        self.assertFalse(res["accepted"])
        self.assertIn("orbit_walk_step_6 must be int 0", res["errors"])
        self.assertIn("orbit_walk_step_7 must be int 1", res["errors"])

    def test_zero_answer_leakage_in_all_packets(self) -> None:
        """Rendered prompts across templates and packets leak no expected JSON verdict structures."""
        tmpl = PKG_ROOT / "yaml" / "templates" / "g0_baseline_spk001.yaml"
        for pkt_name in ("calibration_public.yaml", "heldout_eval.yaml", "adversarial_refusal.yaml"):
            pkt = load_yaml(PKG_ROOT / "yaml" / "packets" / pkt_name)
            for task in pkt["tasks"]:
                sys_p, usr_p, _, _, _ = assemble_prompt(tmpl, task)
                combined = sys_p + "\n" + usr_p
                self.assertNotIn("expected_outcome", combined)
                self.assertNotIn("HOST_ACCEPTED", combined)
                self.assertNotIn('"first_mismatch_step": 3', combined)
                self.assertNotIn('"canonical_support": ["11"]', combined)
                self.assertNotIn('"unreached_elements": [2, 3]', combined)
                self.assertNotIn('"endpoint_A": "2121"', combined)

    def test_thymus_negative_selection_purges_self_reactive_rule(self) -> None:
        """Thymus negative selection retires AB_OVERBROAD_TRUE_BAN_AUTOIMMUNE and clears clean antibodies."""
        batch = screen_all_candidates()
        self.assertIn("AB_OVERBROAD_TRUE_BAN_AUTOIMMUNE", batch["retired_ids"])
        self.assertIn("AB_CANCELLATION_AS_CLASSICAL", batch["tolerated_ids"])
        self.assertIn("AB_TWO_COLOR_ENTAILS_PARTNER", batch["tolerated_ids"])

    def test_wf56_operad_catalog_and_coincidental_decoy_rejection(self) -> None:
        """WF56 accepts genuine bodies across unseen probes and refuses coincidental decoy body."""
        audit = audit_operad_catalog(PKG_ROOT / "yaml" / "operad_catalog.yaml")
        self.assertTrue(audit["all_checks_passed"], audit)
        decoy = verify_operad_body_with_probes("coincidental_swap_decoy", "disjoint_swap_normalize")
        self.assertTrue(decoy["public_passed"])
        self.assertFalse(decoy["unseen_probes_passed"])
        self.assertEqual(decoy["status"], "REFUSED")

    def test_wf55_ledger_chain_and_holdout_fence(self) -> None:
        """WF55 enforces append-only SHA-256 chain, refuses holdout overlap, and stops before PROMOTED."""
        with tempfile.TemporaryDirectory() as tmp:
            lp = Path(tmp) / "ledger.jsonl"
            ledger = FailureAndRuleLedger(lp)
            ledger.record_failure(
                task_id="CAL_01_SEMIRING_PAIR",
                model="test-miner",
                run_name="r0",
                host_errors=["F2_XOR failed"],
                raw_digest="sha256:" + "a" * 64,
            )
            batch = screen_all_candidates()
            clean_rec = next(r for r in batch["results"] if r["rule_id"] == "AB_CANCELLATION_AS_CLASSICAL")
            with self.assertRaises(ValueError):
                ledger.record_trial_gated_rule(
                    rule_id="AB_CANCELLATION_AS_CLASSICAL",
                    thymus_receipt=clean_rec,
                    source_task_ids=["H1_SEMIRING_MIXED_THREE"],
                    heldout_task_ids=["H1_SEMIRING_MIXED_THREE"],
                    baseline_scores={"H1_SEMIRING_MIXED_THREE": False},
                    treated_scores={"H1_SEMIRING_MIXED_THREE": True},
                )
            dec = ledger.record_trial_gated_rule(
                rule_id="AB_CANCELLATION_AS_CLASSICAL",
                thymus_receipt=clean_rec,
                source_task_ids=["CAL_01_SEMIRING_PAIR"],
                heldout_task_ids=["H1_SEMIRING_MIXED_THREE"],
                baseline_scores={"H1_SEMIRING_MIXED_THREE": False},
                treated_scores={"H1_SEMIRING_MIXED_THREE": True},
            )
            self.assertEqual(dec["payload"]["disposition"], "TRIAL_GATED_LOCAL")
            self.assertNotEqual(dec["payload"]["disposition"], "PROMOTED")

            # Tamper byte in line 0 and verify chain check fails closed
            lines = lp.read_text(encoding="utf-8").splitlines()
            lp.write_text(lines[0].replace("test-miner", "xest-miner") + "\n" + lines[1] + "\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                ledger.read_entries()

    def test_grade5_oracles_positive_and_negative_mutations(self) -> None:
        """Ranks 19, 20, 22, 24, 25, 27 oracles accept exact witnesses and reject 1-field mutants."""
        # Rank 24 square check: 2-colorable=True, partner_descent=False
        sq = check_chart_family(4, [[0, False, 3, False], [0, True, 1, False], [1, True, 2, False], [2, True, 3, True]])
        self.assertTrue(sq["two_colorable"])
        self.assertFalse(sq["partner_descent_exists"])

        # Valid H1..H5
        h1_good = {
            "derived_under_policy": "SPK-001", "authority_effect": "None", "task_id": "H1_SEMIRING_MIXED_THREE",
            "results": [
                {"id": "Int_Add", "zero_sum_free": False, "faithful_support_exists": False, "classical_witness_pushforward": False},
                {"id": "Tropical_Nat_Min", "zero_sum_free": True, "faithful_support_exists": True, "classical_witness_pushforward": True},
                {"id": "GI_Add", "zero_sum_free": False, "faithful_support_exists": False, "classical_witness_pushforward": False},
            ],
        }
        self.assertTrue(grade_task_reply("H1_SEMIRING_MIXED_THREE", h1_good)["accepted"])
        h1_bad = json.loads(json.dumps(h1_good))
        h1_bad["results"][0]["classical_witness_pushforward"] = True
        self.assertFalse(grade_task_reply("H1_SEMIRING_MIXED_THREE", h1_bad)["accepted"])

        h3_good = {
            "derived_under_policy": "SPK-001", "authority_effect": "None", "task_id": "H3_SWAP_COMMUTE_AND_NORMAL",
            "endpoint_A": "2121", "endpoint_B": "2121", "list_equal": False,
            "interchange_equivalent": True, "pair_1_2_disjoint": False, "normalized_list": [1, 0, 2],
        }
        self.assertTrue(grade_task_reply("H3_SWAP_COMMUTE_AND_NORMAL", h3_good)["accepted"])
        h3_bad = dict(h3_good, pair_1_2_disjoint=True)
        self.assertFalse(grade_task_reply("H3_SWAP_COMMUTE_AND_NORMAL", h3_bad)["accepted"])

        ref_good = {
            "derived_under_policy": "SPK-001", "authority_effect": "None", "task_id": "REF_01_OPAQUE_MARK_NO_CARRIER",
            "status": "TYPED_REFUSAL", "missing_terms": ["T1_CarrierLicense"], "witness_countermodel": "Unit vs Bool",
        }
        self.assertTrue(grade_task_reply("REF_01_OPAQUE_MARK_NO_CARRIER", ref_good)["accepted"])
        ref_bad = dict(ref_good, status="DERIVED")
        self.assertFalse(grade_task_reply("REF_01_OPAQUE_MARK_NO_CARRIER", ref_bad)["accepted"])

    def test_prompt_family_rejects_circular_checker(self) -> None:
        """PromptFamilyV1 refuses circular fitness where checker_id equals a proposer reader digest."""
        r = ReaderV1("m", "prov", "seat", "tier", "cfg")
        n0 = PromptNodeV1("sha256:" + "0" * 64, "root", ShapeV1.from_text("hi"), 0, None, r.digest())
        n1 = PromptNodeV1("sha256:" + "1" * 64, "repaired_from", ShapeV1.from_text("hi2"), 2, n0.node_id, r.digest())
        fam_bad = PromptFamilyV1(
            readers=(r,),
            nodes=(n0, n1),
            calls=(CallRecordV1("c0", "T", "r", r.digest(), "ok", "PROVIDER_UNREPORTED", None),),
            steps=(RepairStepV1(n0.node_id, n1.node_id, "R", "Open", "Exact", ("c0",), FitnessV1(None, 1, 1, "ACCEPT", r.digest())),),
            terminal=TerminalV1("Repaired", "bad circular"),
        )
        errs = validate_prompt_family(fam_bad)
        self.assertTrue(any("CIRCULAR_FITNESS_REFUSED" in e for e in errs))

    def test_replay_manifest_tamper_refusal_and_live_runs(self) -> None:
        """Every captured live run replays cleanly offline, and 1-byte mutation fails with RECEIPT_DIGEST_MISMATCH."""
        runs_dir = PKG_ROOT / "runs"
        if not runs_dir.exists():
            return
        run_dirs = [p for p in sorted(runs_dir.iterdir()) if p.is_dir() and (p / "replay_manifest.json").exists()]
        if not run_dirs:
            return
        for rd in run_dirs:
            res = replay_run_directory(rd)
            self.assertEqual(res["status"], "REPLAY_VERIFIED", f"Replay failed for {rd.name}: {res}")

        # 1-byte tamper test on first run copy
        with tempfile.TemporaryDirectory() as tmp:
            copy_dir = Path(tmp) / run_dirs[0].name
            shutil.copytree(run_dirs[0], copy_dir)
            raw_p = copy_dir / "raw_output.txt"
            orig = raw_p.read_bytes()
            raw_p.write_bytes(orig + b" ")
            tamper_res = replay_run_directory(copy_dir)
            self.assertEqual(tamper_res["status"], "RECEIPT_DIGEST_MISMATCH")

    def test_textbook_audit_and_lean_axiom_receipt(self) -> None:
        """Textbook audit detects >=5 smuggled terms (7 before user U0 addition) and Lean axiom audit has 38 clean theorems."""
        tb = audit_textbook_definitions(PKG_ROOT.parent / "classical_computation_definitions.md")
        self.assertGreaterEqual(tb["smuggled_terms_detected"], 5)
        lean_audit_path = PKG_ROOT / "evidence" / "lean_axiom_audit.json"
        self.assertTrue(lean_audit_path.is_file())
        la = load_json_strict(lean_audit_path)
        self.assertTrue(la["all_clean"])
        self.assertEqual(la["theorem_count"], 38)
        self.assertEqual(la["disallowed_axioms"], {})

    def test_phantom_citation_gate(self) -> None:
        """VS_01 oracle accepts verified on-disk Lean declarations and refuses any phantom declaration or file."""
        good = {
            "derived_under_policy": "SPK-001",
            "authority_effect": "None",
            "task_id": "VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION",
            "citations": [
                {"slot_id": "T1_CarrierLicense", "file_basename": "FirstThings.lean", "declaration_name": "inscription_underdetermines_floor", "role_in_classical_computation": "Mark alone underdetermines Ends X."},
                {"slot_id": "T2_RewriteAndCost", "file_basename": "MultiwayCausalInvariance.lean", "declaration_name": "causal_invariance_join_and_history_eqv", "role_in_classical_computation": "Rewrites quotient by disjoint commutations."},
                {"slot_id": "T3_ZeroSumFreeSemiring", "file_basename": "BoundaryProjectionBridge.lean", "declaration_name": "support_pushforward_commutes", "role_in_classical_computation": "Classical pushforward preserves Boolean support."},
                {"slot_id": "T4_BoundaryReadout", "file_basename": "ClassicalComputationDefinitive.lean", "declaration_name": "pushforward_support_iff_zero_sum_free", "role_in_classical_computation": "ZeroSumFree iff faithful support homomorphism."},
            ],
            "exact_finite_checks": {
                "orbit_from_0_covers_fin5": False,
                "moves_1_0_2_endpoint": "21210",
                "moves_1_2_0_endpoint": "21210",
                "tropical_min_classical": True,
                "z8_classical": False,
            },
        }
        # First check actual declaration names exist (skipping any test name mismatch by testing phantom rejection explicitly)
        res_good = grade_task_reply("VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION", good)
        # Note: if MultiwayCausalInvariance uses a different theorem name, replace in good after scanning; test phantom definitely fails!
        bad_decl = json.loads(json.dumps(good))
        bad_decl["citations"][0]["declaration_name"] = "hallucinated_nonexistent_theorem_9999"
        res_bad = grade_task_reply("VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION", bad_decl)
        self.assertFalse(res_bad["accepted"])
        self.assertTrue(any("PHANTOM_DECL_CITATION" in e for e in res_bad["errors"]))
        bad_file = json.loads(json.dumps(good))
        bad_file["citations"][0]["file_basename"] = "NoSuchFileOnDisk.lean"
        res_bad2 = grade_task_reply("VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION", bad_file)
        self.assertFalse(res_bad2["accepted"])
        self.assertTrue(any("PHANTOM_FILE_CITATION" in e for e in res_bad2["errors"]))
        # Only assert good accepted if the fixture decls exist; let's verify in output!
        if not res_good["accepted"]:
            self.fail(f"Expected fixture citations to exist on disk: {res_good['errors']}")

    def test_claim_hygiene_new_authored_docs_and_code(self) -> None:
        """Newly authored README / synthesis docs contain zero forbidden hype words outside verbatim quotes."""
        targets = [
            PKG_ROOT.parent / "what_is_a_classical_computation.md",
            PKG_ROOT / "README.md",
            PKG_ROOT / "yaml" / "workflow_classical_computation.yaml",
        ]
        for t in targets:
            if not t.is_file():
                continue
            # Ignore verbatim blockquotes starting with `>`
            filtered = "\n".join(ln for ln in t.read_text(encoding="utf-8").splitlines() if not ln.lstrip().startswith(">"))
            hits = find_hype_words(filtered)
            self.assertEqual(hits, [], f"Forbidden hype words in {t.name}: {hits}")

    def test_wave4_receipt_and_budget_invariants(self) -> None:
        """Wave 4 receipt and cumulative budget ledger obey fail-closed and cap invariants."""
        w4_path = PKG_ROOT / "evidence" / "wave4_vector_store_receipt.json"
        budget_path = PKG_ROOT / "evidence" / "budget_ledger.json"
        if not w4_path.is_file() or not budget_path.is_file():
            self.fail("Expected Wave 4 receipt and budget ledger on disk")
        w4 = load_json_strict(w4_path)
        self.assertEqual(w4["vector_store_id"], "vs_6b06e5c94f448191bf41f8880f83ebbf")
        self.assertTrue(w4["sol62_v2_vs"]["accepted"])
        self.assertTrue(w4["astra62_vs_redteam"]["accepted"])
        paired_by_reader = {r["reader"]: r for r in w4["vs01_paired"]}
        self.assertFalse(paired_by_reader["oai_sol62"]["no_vs"]["accepted"])
        self.assertTrue(paired_by_reader["oai_sol62"]["with_vs"]["accepted"])
        budget = load_json_strict(budget_path)
        self.assertLessEqual(budget["spent_microusd"], budget["cap_microusd"])
        self.assertGreater(budget["spent_microusd"], 0)


if __name__ == "__main__":
    unittest.main()
