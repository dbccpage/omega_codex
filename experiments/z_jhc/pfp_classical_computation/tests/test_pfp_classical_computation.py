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
            "derivation_witness": ["Int_Add (1,-1); Tropical_Nat_Min zero=null; GI_Add ((1,0),(-1,0))"],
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
            "derivation_witness": ["1122 -> 1212 -> 2112 -> 2121 and 1221 -> 2121"],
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

    def test_replay_manifest_tamper_refusal_and_fixtures(self) -> None:
        """Committed replay fixtures verify offline via unified pipeline; raw tamper & checker drift fail closed."""
        from unittest.mock import patch

        from pfp_cc import workflow as wf_mod
        from pfp_cc.canonical import canonical_json_bytes
        from pfp_cc.oracles import _resolve_lean_binary
        from pfp_cc.prompt_family import revalidate_run_directory

        fixtures_dir = PKG_ROOT / "evidence" / "replay_fixtures"
        self.assertTrue(fixtures_dir.is_dir(), "Missing committed evidence/replay_fixtures directory")
        fix_dirs = sorted(p for p in fixtures_dir.iterdir() if p.is_dir() and (p / "replay_manifest.json").exists())
        self.assertEqual([d.name for d in fix_dirs], ["fx_cal01_valid", "fx_lean_prob_accepted", "fx_lean_sorry_rejected"])

        lean_available = _resolve_lean_binary() is not None
        expected_outcomes = {
            "fx_cal01_valid": True,
            "fx_lean_sorry_rejected": False,
            "fx_lean_prob_accepted": True,
        }
        for rd in fix_dirs:
            res = replay_run_directory(rd)
            if rd.name == "fx_lean_prob_accepted" and not lean_available:
                self.assertEqual(res["status"], "RECEIPT_DIGEST_MISMATCH")
                reval = revalidate_run_directory(rd)
                self.assertFalse(reval["revalidated_verdict"])
                continue
            self.assertEqual(res["status"], "REPLAY_VERIFIED", f"Replay failed for {rd.name}: {res}")
            self.assertEqual(res["host_accepted"], expected_outcomes[rd.name])

        # 1-byte raw tamper must fail with RECEIPT_DIGEST_MISMATCH
        with tempfile.TemporaryDirectory() as tmp:
            copy_dir = Path(tmp) / "fx_cal01_tamper"
            shutil.copytree(fixtures_dir / "fx_cal01_valid", copy_dir)
            raw_p = copy_dir / "raw_output.txt"
            raw_p.write_bytes(raw_p.read_bytes() + b" ")
            tamper_res = replay_run_directory(copy_dir)
            self.assertEqual(tamper_res["status"], "RECEIPT_DIGEST_MISMATCH")
            self.assertEqual(tamper_res["field"], "raw_reply_sha256")

            # Changing checker_digest must fail with CHECKER_VERSION_MISMATCH (no silent auto-upgrade)
            ver_dir = Path(tmp) / "fx_cal01_old_checker"
            shutil.copytree(fixtures_dir / "fx_cal01_valid", ver_dir)
            mf_p = ver_dir / "replay_manifest.json"
            mf = json.loads(mf_p.read_text(encoding="utf-8"))
            mf["checker_digest"] = "sha256:" + ("0" * 64)
            mf_p.write_bytes(canonical_json_bytes(mf))
            ver_res = replay_run_directory(ver_dir)
            self.assertEqual(ver_res["status"], "CHECKER_VERSION_MISMATCH")
            reval = revalidate_run_directory(ver_dir)
            self.assertEqual(reval["status"], "REVALIDATED")
            self.assertTrue(reval["original_verdict"])
            self.assertTrue(reval["revalidated_verdict"])

            # Live dispatch and replay must agree on both `sorry` rejection and non-Lean `THIS IS NOT LEAN`
            lean_task = load_yaml(PKG_ROOT / "yaml" / "packets" / "lean_soundness_candidate.yaml")["tasks"][0]
            g2_tmpl = PKG_ROOT / "yaml" / "templates" / "g2_immunized_operad_scratchpad.yaml"
            for slug, bad_code in (
                ("stub_sorry", "import Init\nnamespace LivePfpCandidate\ntheorem bad : False := by sorry\nend LivePfpCandidate"),
                ("stub_not_lean", "THIS IS NOT LEAN"),
            ):
                payload = json.dumps({
                    "derived_under_policy": "SPK-001",
                    "authority_effect": "None",
                    "prompt_family_id": "pf_cc_g2_immunized_operad_scratchpad",
                    "generation_id": 2,
                    "status": "DERIVED",
                    "operators_used": ["OP_SUPPORT_HOMOMORPHISM_TEST"],
                    "fragment_covered": ["T3"],
                    "first_omitted_judgment": "none",
                    "lean_code": bad_code,
                    "expected_theorems": ["prob_mass_zero_sum_free", "prob_support_commutes", "signed_amplitude_cancels"],
                    "candidate_antibodies_mined": [],
                    "self_grade": {"evidence_level": "F1", "narrowest_defensible_claim": "x", "weakest_step": "y", "seed_allows_refutation": True},
                    "best_three_next_moves": ["z"],
                })
                with patch.object(wf_mod, "call_provider", return_value={
                    "status": "completed", "http_error": None, "response_id": slug,
                    "model_returned": "stub", "elapsed_ms": 1, "usage": None,
                    "raw_text": payload, "file_search_citations": [],
                }):
                    disp = wf_mod.execute_single_dispatch(
                        run_name=slug, template_path=g2_tmpl, task=lean_task,
                        provider="openai", model="gpt-6.2-sol", runs_dir=Path(tmp) / "stub_runs",
                    )
                self.assertFalse(disp["accepted"])
                rep = replay_run_directory(Path(tmp) / "stub_runs" / slug)
                self.assertEqual(rep["status"], "REPLAY_VERIFIED")
                self.assertFalse(rep["host_accepted"])

        # Empty local runs/ must fail closed (never vacuous all_verified=True)
        with tempfile.TemporaryDirectory() as empty_tmp:
            empty_rep = wf_mod.run_offline_replay_all(Path(empty_tmp))
            self.assertEqual(empty_rep["replayed"], 0)
            self.assertFalse(empty_rep["all_verified"])
            self.assertEqual(empty_rep["status"], "NO_LOCAL_RUNS_PRESENT")

    def test_lean_verifier_rejects_wrong_type_and_effectful_eval(self) -> None:
        """Host Lean verifier rejects wrong theorem types (True := trivial), `#eval IO`, and `import Lean`."""
        from pfp_cc.oracles import _resolve_lean_binary, verify_lean_snippet

        # Effectful / non-Init / forbidden tokens rejected statically without spawning Lean
        eval_res = verify_lean_snippet(
            'import Init\nnamespace LivePfpCandidate\n#eval IO.println "pwn"\nend LivePfpCandidate',
            ["prob_mass_zero_sum_free"],
            task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE",
        )
        self.assertFalse(eval_res["accepted"])
        self.assertTrue(any("#eval" in e or "IO" in e for e in eval_res["errors"]))

        bad_import = verify_lean_snippet(
            "import Lean\nnamespace LivePfpCandidate\nend LivePfpCandidate",
            ["prob_mass_zero_sum_free"],
            task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE",
        )
        self.assertFalse(bad_import["accepted"])
        self.assertTrue(any("disallowed import" in e for e in bad_import["errors"]))

        commented_import = verify_lean_snippet(
            "/- comment -/ import Lean\nnamespace LivePfpCandidate\nend LivePfpCandidate",
            ["prob_mass_zero_sum_free"],
            task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE",
        )
        self.assertFalse(commented_import["accepted"])
        self.assertTrue(any("disallowed import" in e for e in commented_import["errors"]))

        line_comment_import = verify_lean_snippet(
            "import Init\n-- import Lean\nnamespace LivePfpCandidate\nend LivePfpCandidate",
            ["prob_mass_zero_sum_free"],
            task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE",
        )
        self.assertFalse(any("disallowed import" in e for e in line_comment_import["errors"]))

        if _resolve_lean_binary() is None:
            self.skipTest("Lean compiler unavailable for compilation check")

        # Cheating theorem names with `True := trivial` must fail the host type-wrapper check
        wrong_type = "\n".join([
            "import Init",
            "namespace LivePfpCandidate",
            "def supportProb (_n : Nat) : Bool := false",
            "theorem prob_mass_zero_sum_free : True := trivial",
            "theorem prob_support_commutes : True := trivial",
            "theorem signed_amplitude_cancels : True := trivial",
            "end LivePfpCandidate",
        ])
        wt_res = verify_lean_snippet(
            wrong_type,
            ["prob_mass_zero_sum_free", "prob_support_commutes", "signed_amplitude_cancels"],
            task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE",
        )
        self.assertFalse(wt_res["accepted"])
        self.assertIn("wrapper_sha256", wt_res)
        self.assertIn("lean_version", wt_res)

    def test_cancellation_witnesses_schema_and_doc_citations_strict(self) -> None:
        """Oracle rejects invalid Int/XOR/GI cancellation witnesses, bad frontier types, and missing MD docs."""
        base_frontier = {
            "derived_under_policy": "SPK-001",
            "authority_effect": "None",
            "task_id": "FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION_V2",
            "derivation_witness": ["Exact finite checks documented cleanly."],
            "four_slot_definition": {
                "T1_CarrierLicense": "Carrier X, anchor a, free involution p, OrbitCovers license.",
                "T2_RewriteAndCost": "Finite local rules, causal quotient, priced supply, grammar separate.",
                "T3_ZeroSumFreeSemiring": "ZeroSumFree iff FaithfulSupportHom on finite additive pushforward.",
                "T4_BoundaryReadout": "Boundary map q and endpoint vs causal-history readout mode.",
            },
            "semiring_classification": [
                {"id": "Bool_OR", "classical_pushforward": True, "cex_nonzero_pair": None},
                {"id": "Nat_Add", "classical_pushforward": True, "cex_nonzero_pair": None},
                {"id": "Tropical_Nat_Min", "classical_pushforward": True, "cex_nonzero_pair": None},
                {"id": "Int_Add", "classical_pushforward": False, "cex_nonzero_pair": ["1", "-1"]},
                {"id": "F2_XOR", "classical_pushforward": False, "cex_nonzero_pair": ["1", "1"]},
                {"id": "Z_i_Add", "classical_pushforward": False, "cex_nonzero_pair": ["(1,0)", "(-1,0)"]},
            ],
            "seven_smuggled_terms_in_textbooks": [
                {"term_id": f"T{i}", "textbook_assumption": "implicit", "omega_codex_term_or_countermodel": "explicit"}
                for i in range(7)
            ],
            "grade5_witnesses": {
                "rank_19_owe05": {"fin4_step_6": 0, "fin4_step_7": 1, "orbit_covers_fin4": False},
                "rank_24_owe05": {
                    "triangle_two_colorable": False,
                    "triangle_partner_descent": False,
                    "square_two_colorable": True,
                    "square_partner_descent": False,
                    "isolated_two_colorable": True,
                    "isolated_partner_descent": True,
                },
                "rank_20_owe350": {
                    "word_1212_move_0_2": "2121",
                    "word_1212_move_2_0": "2121",
                    "lists_equal": False,
                    "interchange_equivalent": True,
                    "word_1122_pair_1_2_commutes": False,
                },
                "rank_25_owe350": {
                    "canon_of_101_01_101_11_01": ["11"],
                    "escape_word_for_max_len_3": "0000",
                    "everywhere_flip_finite_wire": False,
                },
                "rank_22_owe10": {"prefix_15_diverge_step": 15, "g6_g4_mismatch_step": 3, "g6_g4_product_bound": 24},
                "rank_27_owe10": {
                    "minimal_twin_index_for_0_3_5_9": 10,
                    "finite_transcript_realizes_all": False,
                    "what_ceases_if_lazy": "Output ceases to depend solely on the detached finite transcript.",
                },
            },
            "bridge_to_quantum": "Relax T3 to admit additive inverses; add composition, unitarity, and readout terms.",
            "self_grade": {
                "evidence_level": "F2",
                "narrowest_defensible_claim": "Bounded finite check.",
                "weakest_step": "Bounded to finite fixtures.",
                "seed_allows_refutation": True,
            },
        }
        self.assertTrue(grade_task_reply("FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION_V2", base_frontier)["accepted"])

        # Bad cancellation witnesses must be rejected
        for idx, bad_pair in ((3, ["1", "1"]), (4, ["0", "0"]), (5, ["(1,0)", "(1,0)"])):
            mut = json.loads(json.dumps(base_frontier))
            mut["semiring_classification"][idx]["cex_nonzero_pair"] = bad_pair
            res = grade_task_reply("FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION_V2", mut)
            self.assertFalse(res["accepted"], f"Expected rejection for bad pair {bad_pair}")

        # Missing required schema field + bool in integer field must fail local JSON Schema validation
        mut_missing = json.loads(json.dumps(base_frontier))
        del mut_missing["bridge_to_quantum"]
        self.assertFalse(grade_task_reply("FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION_V2", mut_missing)["accepted"])

        mut_bool = json.loads(json.dumps(base_frontier))
        mut_bool["grade5_witnesses"]["rank_22_owe10"]["g6_g4_product_bound"] = True
        self.assertFalse(grade_task_reply("FRONTIER_DEFINITIVE_CLASSICAL_COMPUTATION_V2", mut_bool)["accepted"])

        # VS_02 must reject phantom non-Lean markdown files too
        vs02_bad = {
            "derived_under_policy": "SPK-001",
            "authority_effect": "None",
            "task_id": "VS_02_ASTRA_CORPUS_REDTEAM_CHALLENGE",
            "verdict": "repair",
            "corpus_citations_verified": [
                {"file_basename": "NO_SUCH_OMEGA_FILE_999.md", "declaration_or_doc_id": "fake", "finding": "none"}
            ],
            "four_slot_contradiction_found": False,
            "critical_refinements": ["scope"],
            "parent_owe_status_verdict": ["OWE-05 OPEN"],
        }
        vs02_res = grade_task_reply("VS_02_ASTRA_CORPUS_REDTEAM_CHALLENGE", vs02_bad)
        self.assertFalse(vs02_res["accepted"])
        self.assertTrue(any("PHANTOM_DOC_CITATION" in e for e in vs02_res["errors"]))

    def test_operad_catalog_mutation_fails_on_decoy_or_missing_body(self) -> None:
        """Replacing any catalog op host_body with a decoy or missing function fails audit_operad_catalog."""
        import yaml

        raw_cat = (PKG_ROOT / "yaml" / "operad_catalog.yaml").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            decoy_cat = yaml.safe_load(raw_cat)
            for op in decoy_cat["operations"]:
                if op["id"] == "OP_DISJOINT_SWAP_NORMALIZE":
                    op["host_body"] = "coincidental_swap_decoy"
            p1 = Path(tmp) / "decoy_cat.yaml"
            p1.write_text(yaml.safe_dump(decoy_cat, sort_keys=False), encoding="utf-8")
            r1 = audit_operad_catalog(p1)
            self.assertFalse(r1["all_checks_passed"])

            missing_cat = yaml.safe_load(raw_cat)
            for op in missing_cat["operations"]:
                op["host_body"] = "not_a_real_function"
            p2 = Path(tmp) / "missing_cat.yaml"
            p2.write_text(yaml.safe_dump(missing_cat, sort_keys=False), encoding="utf-8")
            r2 = audit_operad_catalog(p2)
            self.assertFalse(r2["all_checks_passed"])
            self.assertEqual(r2["verified_operation_count"], 0)

    def test_budget_ledger_all_providers_reservations_and_settlement(self) -> None:
        """BudgetLedger enforces cap across all providers, counts open RESERVED rows, and flags over-cap settlement."""
        from pfp_cc.providers import BudgetLedger

        with tempfile.TemporaryDirectory() as tmp:
            ledger_p = Path(tmp) / "budget.json"
            bl = BudgetLedger(ledger_p, cap_microusd=100_000, allow_unreported_providers=False)
            with self.assertRaises(RuntimeError):
                bl.reserve(run_name="unreported", provider="nvidia", model="nv-x", est_microusd=None)

            # Open reservation across non-OpenAI provider (sakana) counts toward cap
            a1 = bl.reserve(run_name="s1", provider="sakana", model="fugu-max", est_microusd=70_000)
            with self.assertRaises(RuntimeError):
                bl.reserve(run_name="s2", provider="sakana", model="fugu-max", est_microusd=40_000)

            # Settlement exceeding cap marks cap_exceeded_after_settlement and blocks further reserves
            bl.settle(a1, state="completed", actual_microusd=120_000, cost_source="PUBLISHED_RATE_UPPER_BOUND")
            snap = load_json_strict(ledger_p)
            self.assertTrue(snap["attempts"][0]["settlement_exceeded_reservation"])
            self.assertTrue(snap["cap_exceeded_after_settlement"])
            with self.assertRaises(RuntimeError):
                bl.reserve(run_name="s3", provider="openai", model="gpt-4o-mini", est_microusd=100)

    def test_unknown_settlement_cost_stays_against_cap(self) -> None:
        """An unknown settlement cost keeps the reserved amount against the cap."""
        from pfp_cc.providers import BudgetLedger

        with tempfile.TemporaryDirectory() as tmp:
            ledger_p = Path(tmp) / "budget.json"
            bl = BudgetLedger(ledger_p, cap_microusd=100, allow_unreported_providers=False)
            attempt = bl.reserve(run_name="u1", provider="openai", model="gpt-4o-mini", est_microusd=80)
            bl.settle(attempt, state="timeout", actual_microusd=None, cost_source="UNKNOWN")
            snap = load_json_strict(ledger_p)
            self.assertEqual(snap["spent_microusd"], 80)
            self.assertTrue(snap["attempts"][0]["unresolved_cost"])
            self.assertEqual(snap["attempts"][0]["charged_pending_reconciliation_microusd"], 80)
            self.assertNotEqual(snap["attempts"][0]["state"], "RESERVED")
            with self.assertRaises(RuntimeError):
                bl.reserve(run_name="u2", provider="openai", model="gpt-4o-mini", est_microusd=80)

    def test_textbook_audit_and_lean_axiom_receipt(self) -> None:
        """Lexical gap audit detects >=5 gaps; Lean axiom audit verifies >=50 clean theorems with zero Choice/sorry."""
        tb = audit_textbook_definitions(PKG_ROOT.parent / "classical_computation_definitions.md")
        self.assertEqual(tb["audit_kind"], "lexical_substring_gap_audit")
        self.assertGreaterEqual(tb["smuggled_terms_detected"], 5)
        lean_audit_path = PKG_ROOT / "evidence" / "lean_axiom_audit.json"
        self.assertTrue(lean_audit_path.is_file())
        la = load_json_strict(lean_audit_path)
        self.assertTrue(la["all_clean"])
        self.assertEqual(la["theorem_count"], 54)
        self.assertEqual(la["disallowed_axioms"], {})

    def test_phantom_citation_gate(self) -> None:
        """VS_01 oracle accepts verified on-disk Lean declarations and refuses any phantom declaration or file."""
        good = {
            "derived_under_policy": "SPK-001",
            "authority_effect": "None",
            "task_id": "VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION",
            "derivation_witness": ["All 4 Lean declarations resolved on disk."],
            "citations": [
                {"slot_id": "T1_CarrierLicense", "file_basename": "FirstThings.lean", "declaration_name": "inscription_underdetermines_floor", "role_in_classical_computation": "Mark alone underdetermines Ends X."},
                {"slot_id": "T2_RewriteAndCost", "file_basename": "MultiwayCausalInvariance.lean", "declaration_name": "causal_invariance_join_and_history_eqv", "role_in_classical_computation": "Rewrites quotient by disjoint commutations."},
                {"slot_id": "T3_ZeroSumFreeSemiring", "file_basename": "BoundaryProjectionBridge.lean", "declaration_name": "support_pushforward_commutes", "role_in_classical_computation": "Classical pushforward preserves Boolean support."},
                {"slot_id": "T4_BoundaryReadout", "file_basename": "ClassicalComputationDefinitive.lean", "declaration_name": "pushforward_comm_monoid_support_iff_zero_sum_free", "role_in_classical_computation": "ZeroSumFree iff faithful support homomorphism over CommAddMonoid."},
            ],
            "exact_finite_checks": {
                "orbit_from_0_covers_fin5": False,
                "moves_1_0_2_endpoint": "21210",
                "moves_1_2_0_endpoint": "21210",
                "tropical_min_classical": True,
                "z8_classical": False,
            },
        }
        res_good = grade_task_reply("VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION", good)
        self.assertTrue(res_good["accepted"], f"Expected fixture citations to exist on disk: {res_good['errors']}")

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

        invented = json.loads(json.dumps(good))
        for row in invented["citations"]:
            row["declaration_name"] = "DefinitelyDoesNotExist." + row["declaration_name"]
        res_invented = grade_task_reply("VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION", invented)
        self.assertFalse(res_invented["accepted"])
        self.assertTrue(any("PHANTOM_DECL_CITATION" in e for e in res_invented["errors"]))

        qualified = json.loads(json.dumps(good))
        qualified["citations"][0]["declaration_name"] = (
            "WitnessedDifference.FirstThings.inscription_underdetermines_floor"
        )
        res_qualified = grade_task_reply("VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION", qualified)
        self.assertTrue(res_qualified["accepted"], res_qualified["errors"])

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
            filtered = "\n".join(ln for ln in t.read_text(encoding="utf-8").splitlines() if not ln.lstrip().startswith(">"))
            hits = find_hype_words(filtered)
            self.assertEqual(hits, [], f"Forbidden hype words in {t.name}: {hits}")

    def test_unreported_providers_and_campaign_receipt_isolation(self) -> None:
        """Wave flags do not enable unpriced providers, and startup writes receipts only in the campaign directory."""
        import argparse
        import hashlib

        import run_campaign

        off = argparse.Namespace(allow_unreported_providers=False, wave1=True, all=True)
        on = argparse.Namespace(allow_unreported_providers=True, wave1=False, all=False)
        self.assertFalse(run_campaign._unreported_providers_allowed(off))
        self.assertTrue(run_campaign._unreported_providers_allowed(on))

        evidence = PKG_ROOT / "evidence"
        watched = [
            evidence / "textbook_definition_audit.json",
            evidence / "thymus_screening_receipt.json",
            evidence / "operad_catalog_audit.json",
        ]
        before = {path: hashlib.sha256(path.read_bytes()).hexdigest() for path in watched}
        campaign_id = "pr582_gate_isolation"
        campaign_dir = PKG_ROOT / "runs" / "campaigns" / campaign_id
        originals = {
            name: getattr(run_campaign, name)
            for name in ("run_wave1", "run_wave2", "run_wave3", "run_wave4")
        }

        def _stub_wave(budget, ledger=None):
            self.assertFalse(budget.allow_unreported_providers)
            return {}

        try:
            for name in originals:
                setattr(run_campaign, name, _stub_wave)
            code = run_campaign.main(["--campaign-id", campaign_id, "--all"])
            self.assertEqual(code, 0)
            after = {path: hashlib.sha256(path.read_bytes()).hexdigest() for path in watched}
            self.assertEqual(before, after)
            receipts = campaign_dir / "receipts"
            self.assertTrue((receipts / "textbook_definition_audit.json").is_file())
            self.assertTrue((receipts / "thymus_screening_receipt.json").is_file())
            self.assertTrue((receipts / "operad_catalog_audit.json").is_file())
            ledger = load_json_strict(campaign_dir / "budget_ledger.json")
            self.assertEqual(ledger["cap_mode"], "PRICED_PROVIDERS_RESERVED_BOUND")
        finally:
            for name, fn in originals.items():
                setattr(run_campaign, name, fn)
            if campaign_dir.exists():
                shutil.rmtree(campaign_dir)

    def test_pr582_p1_lean_hidden_premise_and_prelude_bypasses_blocked(self) -> None:
        """Findings #1 & #2: separate-module wrapper blocks `include hp`, and header check blocks `prelude`/`run_elab`."""
        from pfp_cc.oracles import _check_lean_candidate_safety, _resolve_lean_binary, verify_lean_snippet

        # Finding #2: single-line prelude + import Lean + open Lean + run_elab must fail statically
        for bad_src in (
            'prelude import Lean\nopen Lean\nrun_elab logInfo "gate escaped"\n',
            "private import Lean\n",
            "import all Init\n",
            "namespace LivePfpCandidate\nimport Init\nend LivePfpCandidate\n",
            'import Init\nopen Lean\nrun_meta pure ()\n',
        ):
            errs = _check_lean_candidate_safety(bad_src)
            self.assertTrue(errs, f"Expected static rejection for: {bad_src!r}")
            rec = verify_lean_snippet(bad_src, [])
            self.assertFalse(rec["accepted"])

        if _resolve_lean_binary() is None:
            self.skipTest("Lean compiler unavailable for separate-module HiddenPremise check")

        # Finding #1: candidate `variable [hp : HiddenPremise]` + `include hp` must fail host type check
        hidden_premise_src = "\n".join([
            "import Init",
            "class HiddenPremise : Prop where",
            "  falsehood : False",
            "variable [hp : HiddenPremise]",
            "include hp",
            "namespace LivePfpCandidate",
            "def supportProb : Nat -> Bool",
            "  | 0 => false",
            "  | _ + 1 => true",
            "theorem prob_mass_zero_sum_free : ∀ w0 w1 : Nat, w0 + w1 = 0 → w0 = 0 ∧ w1 = 0 :=",
            "  False.elim hp.falsehood",
            "theorem prob_support_commutes : ∀ w0 w1 : Nat, supportProb (w0 + w1) = (supportProb w0 || supportProb w1) :=",
            "  False.elim hp.falsehood",
            "theorem signed_amplitude_cancels : ∃ a b : Int × Nat, a.1 ≠ 0 ∧ b.1 ≠ 0 ∧ a.2 = b.2 ∧ a.1 + b.1 = 0 :=",
            "  False.elim hp.falsehood",
            "end LivePfpCandidate",
        ])
        res = verify_lean_snippet(
            hidden_premise_src,
            ["prob_mass_zero_sum_free", "prob_support_commutes", "signed_amplitude_cancels"],
            task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE",
        )
        self.assertFalse(res["accepted"], f"HiddenPremise exploit must be rejected: {res}")

    def test_pr582_lean_version_probe_enforces_pinned_version(self) -> None:
        """Finding #10: wrong Lean version or failed version probe is refused before compiling."""
        from unittest.mock import MagicMock, patch

        from pfp_cc import oracles as oracles_mod

        valid_src = (PKG_ROOT / "evidence" / "replay_fixtures" / "fx_lean_prob_accepted" / "Candidate.lean").read_text(
            encoding="utf-8"
        )
        old_ver = MagicMock(returncode=0, stdout="Lean (version 4.0.0, commit 000000)\n", stderr="")
        with patch.object(oracles_mod, "_resolve_lean_binary", return_value="mock_lean"), patch.object(
            oracles_mod.subprocess, "run", return_value=old_ver
        ) as mock_run:
            res = oracles_mod.verify_lean_snippet(
                valid_src,
                ["prob_mass_zero_sum_free", "prob_support_commutes", "signed_amplitude_cancels"],
                task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE",
            )
            self.assertFalse(res["accepted"])
            self.assertTrue(any("LEAN_VERSION_MISMATCH" in e for e in res["errors"]))
            self.assertEqual(mock_run.call_count, 1)

        bad_probe = MagicMock(returncode=2, stdout="", stderr="broken binary")
        with patch.object(oracles_mod, "_resolve_lean_binary", return_value="mock_lean"), patch.object(
            oracles_mod.subprocess, "run", return_value=bad_probe
        ) as mock_run:
            res2 = oracles_mod.verify_lean_snippet(valid_src, [], task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE")
            self.assertFalse(res2["accepted"])
            self.assertTrue(any("LEAN_VERSION_PROBE_FAILED" in e for e in res2["errors"]))
            self.assertEqual(mock_run.call_count, 1)

    def test_pr582_budget_partial_cost_and_reconciliation(self) -> None:
        """Finding #4 & double-count defect: partial tool fees keep reservation; reconciliation replaces pending charge."""
        from pfp_cc.providers import BudgetLedger, estimate_usage_microusd

        est, src = estimate_usage_microusd("gpt-6.2-sol", None, file_search_calls=1)
        self.assertEqual((est, src), (2_500, "PUBLISHED_TOOL_RATE_ONLY"))

        with tempfile.TemporaryDirectory() as tmp:
            p1 = Path(tmp) / "partial.json"
            bl = BudgetLedger(p1, cap_microusd=100_000, allow_unreported_providers=False)
            a1 = bl.reserve(run_name="r1", provider="openai", model="gpt-6.2-sol", est_microusd=80_000)
            bl.settle(a1, state="completed", actual_microusd=est, cost_source=src)
            snap = load_json_strict(p1)
            self.assertEqual(snap["spent_microusd"], 80_000)
            self.assertTrue(snap["attempts"][0]["unresolved_cost"])
            self.assertIsNone(snap["attempts"][0]["actual_microusd"])
            self.assertEqual(snap["attempts"][0]["partial_known_microusd"], 2_500)
            with self.assertRaises(RuntimeError):
                bl.reserve(run_name="r2", provider="openai", model="gpt-6.2-sol", est_microusd=80_000)

            # Reconciling unknown cost must replace pending reservation, not double-count
            p2 = Path(tmp) / "reconcile.json"
            bl2 = BudgetLedger(p2, cap_microusd=100_000, allow_unreported_providers=False)
            b1 = bl2.reserve(run_name="u1", provider="openai", model="gpt-6.2-sol", est_microusd=80)
            bl2.settle(b1, state="timeout", actual_microusd=None, cost_source="UNKNOWN")
            self.assertEqual(load_json_strict(p2)["spent_microusd"], 80)
            bl2.settle(b1, state="completed", actual_microusd=20, cost_source="PUBLISHED_RATE_UPPER_BOUND")
            snap2 = load_json_strict(p2)
            self.assertEqual(snap2["spent_microusd"], 20)
            self.assertFalse(snap2["attempts"][0]["unresolved_cost"])
            self.assertEqual(snap2["unreported_cost_attempts"], 0)
            # Re-settling an already resolved attempt must be rejected
            with self.assertRaises(RuntimeError):
                bl2.settle(b1, state="completed", actual_microusd=20, cost_source="PUBLISHED_RATE_UPPER_BOUND")

            # Reconciling unknown cost to 0 leaves spent_microusd == 0
            p3 = Path(tmp) / "reconcile_zero.json"
            bl3 = BudgetLedger(p3, cap_microusd=100_000, allow_unreported_providers=False)
            c1 = bl3.reserve(run_name="u0", provider="openai", model="gpt-6.2-sol", est_microusd=80)
            bl3.settle(c1, state="timeout", actual_microusd=None, cost_source="UNKNOWN")
            bl3.settle(c1, state="cancelled", actual_microusd=0, cost_source="CONFIRMED_ZERO")
            self.assertEqual(load_json_strict(p3)["spent_microusd"], 0)

    def test_pr582_citation_scanner_strings_dotted_names_and_sections(self) -> None:
        """Finding #5: string literals are ignored, dotted decls preserved, and section/end preserves namespace."""
        from pfp_cc.oracles import _lean_declared_names

        src = '''
namespace Corpus
def exampleText : String := "
theorem fabricated : False := this_is_text
"
section Helper
def innerHelper : Nat := 1
end Helper
def MPath.append : Nat := 0
end Corpus
'''
        names = _lean_declared_names(src)
        self.assertNotIn("fabricated", names)
        self.assertNotIn("Corpus.fabricated", names)
        self.assertNotIn("MPath", names)
        self.assertIn("MPath.append", names)
        self.assertIn("Corpus.MPath.append", names)
        self.assertIn("Corpus.innerHelper", names)

    def test_pr582_operad_catalogue_signature_mutation_and_static_gate_exit(self) -> None:
        """Findings #6 & #7: mutated target colour fails operad audit, CLI exits nonzero, and campaign halts."""
        from unittest.mock import patch

        import run_campaign
        import yaml
        from pfp_cc import workflow as wf_mod

        raw_cat = (PKG_ROOT / "yaml" / "operad_catalog.yaml").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            mut = yaml.safe_load(raw_cat)
            for op in mut["operations"]:
                if op["id"] == "OP_MARK_TO_LICENSE":
                    op["target"] = "Receipt"
            bad_cat = Path(tmp) / "bad_cat.yaml"
            bad_cat.write_text(yaml.safe_dump(mut, sort_keys=False), encoding="utf-8")

            aud = audit_operad_catalog(bad_cat)
            self.assertFalse(aud["all_checks_passed"])
            self.assertFalse(aud["planar_graft_check"]["valid_graft_accepted"])
            self.assertTrue(aud["colour_errors"])

            rc = wf_mod.main(["--static-gates", "--catalog-path", str(bad_cat), "--evidence-dir", str(Path(tmp) / "ev")])
            self.assertEqual(rc, 1)

            wave_called = False

            def _should_not_run(*_args, **_kwargs):
                nonlocal wave_called
                wave_called = True
                return {}

            cid = "pr582_static_gate_halt"
            cdir = PKG_ROOT / "runs" / "campaigns" / cid
            try:
                with patch.object(
                    run_campaign,
                    "run_static_gates",
                    side_effect=lambda rcpt: wf_mod.run_static_gates(rcpt, catalog_path=bad_cat),
                ), patch.object(run_campaign, "run_wave1", side_effect=_should_not_run):
                    code = run_campaign.main(["--campaign-id", cid, "--wave1"])
                self.assertEqual(code, 1)
                self.assertFalse(wave_called)
                self.assertTrue((cdir / "receipts" / "operad_catalog_audit.json").is_file())
            finally:
                if cdir.exists():
                    shutil.rmtree(cdir)

    def test_pr582_campaign_resume_replays_and_refused_reserve_leaves_no_dir(self) -> None:
        """Findings #3, #8, #9: resume replays + checks identity; refused reserve leaves no dir; replay discovers campaigns."""
        from unittest.mock import patch

        import run_campaign
        from pfp_cc import workflow as wf_mod
        from pfp_cc.providers import BudgetLedger

        fixtures_dir = PKG_ROOT / "evidence" / "replay_fixtures"
        cal_task = load_yaml(PKG_ROOT / "yaml" / "packets" / "calibration_public.yaml")["tasks"][0]
        g0_tmpl = PKG_ROOT / "yaml" / "templates" / "g0_baseline_spk001.yaml"

        with tempfile.TemporaryDirectory() as tmp:
            tdp = Path(tmp)
            # Finding #3: corrupted raw_output.txt refused on campaign resume
            dst = tdp / "runs_f3" / "fx_cal01_valid"
            shutil.copytree(fixtures_dir / "fx_cal01_valid", dst)
            (dst / "raw_output.txt").write_text("not valid JSON", encoding="utf-8")
            with self.assertRaises(RuntimeError) as ctx:
                run_campaign._dispatch_if_needed(
                    run_name="fx_cal01_valid",
                    template_path=g0_tmpl,
                    task=cal_task,
                    provider="openai",
                    model="gpt-6.2-sol",
                    effort="high",
                    max_output_tokens=4096,
                    runs_dir=tdp / "runs_f3",
                )
            self.assertIn("CAMPAIGN_RESUME_REPLAY_FAILED", str(ctx.exception))

            # Finding #3: identity mismatch (different model) refused on campaign resume
            dst_ok = tdp / "runs_f3_id" / "fx_cal01_valid"
            shutil.copytree(fixtures_dir / "fx_cal01_valid", dst_ok)
            with self.assertRaises(RuntimeError) as ctx_id:
                run_campaign._dispatch_if_needed(
                    run_name="fx_cal01_valid",
                    template_path=g0_tmpl,
                    task=cal_task,
                    provider="openai",
                    model="gpt-4o-mini",
                    effort="high",
                    max_output_tokens=4096,
                    runs_dir=tdp / "runs_f3_id",
                )
            self.assertIn("CAMPAIGN_RESUME_IDENTITY_MISMATCH", str(ctx_id.exception))

            # Finding #8: refused budget reservation leaves no run dir so retry succeeds
            runs_f8 = tdp / "runs_f8"
            b_deny = BudgetLedger(tdp / "b_deny.json", cap_microusd=100_000, allow_unreported_providers=False)
            with self.assertRaises(RuntimeError):
                wf_mod.execute_single_dispatch(
                    run_name="r_unpriced",
                    template_path=g0_tmpl,
                    task=cal_task,
                    provider="nvidia",
                    model="nvidia/nemotron-3.5-bolt-e4b",
                    budget=b_deny,
                    runs_dir=runs_f8,
                )
            self.assertFalse((runs_f8 / "r_unpriced").exists())

            b_allow = BudgetLedger(tdp / "b_allow.json", cap_microusd=100_000, allow_unreported_providers=True)
            valid_raw = (fixtures_dir / "fx_cal01_valid" / "raw_output.txt").read_text(encoding="utf-8")
            with patch.object(
                wf_mod,
                "call_provider",
                return_value={
                    "status": "completed",
                    "http_error": None,
                    "response_id": "retry_ok",
                    "model_returned": "stub",
                    "elapsed_ms": 1,
                    "usage": None,
                    "raw_text": valid_raw,
                    "file_search_citations": [],
                },
            ):
                res_retry = run_campaign._dispatch_if_needed(
                    run_name="r_unpriced",
                    template_path=g0_tmpl,
                    task=cal_task,
                    provider="nvidia",
                    model="nvidia/nemotron-3.5-bolt-e4b",
                    budget=b_allow,
                    runs_dir=runs_f8,
                )
            self.assertTrue(res_retry["accepted"])

            # Finding #9: run_offline_replay_all discovers runs/campaigns/<id>/runs/<run>
            camp_root = tdp / "runs_f9"
            shutil.copytree(fixtures_dir / "fx_cal01_valid", camp_root / "campaigns" / "demo" / "runs" / "fx_cal01_valid")
            rep_camp = wf_mod.run_offline_replay_all(camp_root)
            self.assertEqual(rep_camp["replayed"], 1)
            self.assertTrue(rep_camp["all_verified"])
            self.assertEqual(wf_mod.main(["--replay-all", "--runs-dir", str(camp_root)]), 0)


if __name__ == "__main__":
    unittest.main()
