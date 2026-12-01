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

_HERE = Path(__file__).resolve()
REPO_ROOT = _HERE.parents[4]
PKG_ROOT = REPO_ROOT / "experiments" / "computation" / "intake" / "z_jhc" / "pfp_classical_computation"
CODE_ROOT = REPO_ROOT / "experiments" / "computation" / "code"
if str(CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(CODE_ROOT))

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
        for name in ("canonical.py", "oracles.py", "transition_verifier.py", "operad_runner.py", "immune.py", "prompt_family.py"):
            hits = check_zero_float_ast(CODE_ROOT / "pfp_cc" / name)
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
        for pkt_name in ("calibration_public.yaml", "heldout_eval.yaml", "adversarial_refusal.yaml", "witnessed_internal_transition.yaml"):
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
        self.assertEqual(
            [d.name for d in fix_dirs],
            ["fx_cal01_valid", "fx_lean_prob_accepted", "fx_lean_sorry_rejected", "fx_wit_fugu_construction"],
        )

        lean_available = _resolve_lean_binary() is not None
        expected_outcomes = {
            "fx_cal01_valid": True,
            "fx_lean_sorry_rejected": False,
            "fx_lean_prob_accepted": True,
            "fx_wit_fugu_construction": True,
        }
        for rd in fix_dirs:
            res = replay_run_directory(rd)
            if res["status"] == "CHECKER_VERSION_MISMATCH":
                reval = revalidate_run_directory(rd)
                self.assertEqual(reval["status"], "REVALIDATED")
                expected = expected_outcomes[rd.name] and (lean_available or rd.name != "fx_lean_prob_accepted")
                self.assertEqual(reval["revalidated_verdict"], expected)
                continue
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

        for obfuscated in (
            "/- leading comment -/ import Lean\n",
            "/- outer /- inner -/ outer -/ import Lean\n",
            "import Init import Lean\n",
            "/- unterminated comment\nimport Init\n",
        ):
            bad_obf = verify_lean_snippet(
                obfuscated,
                ["prob_mass_zero_sum_free"],
                task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE",
            )
            self.assertFalse(bad_obf["accepted"], f"Expected rejection for {obfuscated!r}")
        from pfp_cc.oracles import _check_lean_candidate_safety

        self.assertEqual(
            _check_lean_candidate_safety("/- safe comment -/\nimport Init\ntheorem ok : True := trivial\n"),
            [],
        )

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

        # Ambient candidate section/typeclass hypothesis contamination must fail closed end-to-end (Finding 1)
        from pfp_cc.oracles import evaluate_raw_reply

        ambient_attack = "\n".join([
            "import Init",
            "class AssumedFalse : Prop where out : False",
            "variable [h : AssumedFalse]",
            "include h",
            "namespace LivePfpCandidate",
            "def supportProb (n : Nat) : Bool := match n with | 0 => false | _ + 1 => true",
            "theorem prob_mass_zero_sum_free : ∀ w0 w1 : Nat, w0 + w1 = 0 → w0 = 0 ∧ w1 = 0 := False.elim h.out",
            "theorem prob_support_commutes : ∀ w0 w1 : Nat, supportProb (w0 + w1) = (supportProb w0 || supportProb w1) := False.elim h.out",
            "theorem signed_amplitude_cancels : ∃ a b : Int × Nat, a.1 ≠ 0 ∧ b.1 ≠ 0 ∧ a.2 = b.2 ∧ a.1 + b.1 = 0 := False.elim h.out",
            "end LivePfpCandidate",
        ])
        amb_res = verify_lean_snippet(
            ambient_attack,
            ["prob_mass_zero_sum_free", "prob_support_commutes", "signed_amplitude_cancels"],
            task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE",
        )
        self.assertFalse(amb_res["accepted"])
        self.assertNotEqual(amb_res["exit_code"], 0)
        self.assertTrue(any("LEAN_HARNESS_COMPILE_FAILED" in e for e in amb_res["errors"]))

        attack_envelope = json.dumps({
            "derived_under_policy": "SPK-001",
            "authority_effect": "None",
            "prompt_family_id": "pf_cc_g2_immunized_operad_scratchpad",
            "generation_id": 2,
            "status": "DERIVED",
            "operators_used": ["OP_SUPPORT_HOMOMORPHISM_TEST"],
            "fragment_covered": ["T3"],
            "first_omitted_judgment": "none",
            "lean_code": ambient_attack,
            "expected_theorems": ["prob_mass_zero_sum_free", "prob_support_commutes", "signed_amplitude_cancels"],
            "candidate_antibodies_mined": [],
            "self_grade": {"evidence_level": "F1", "narrowest_defensible_claim": "x", "weakest_step": "y", "seed_allows_refutation": True},
            "best_three_next_moves": ["z"],
        })
        ev_attack = evaluate_raw_reply("LEAN_PROB_WEIGHT_ZERO_SUM_FREE", attack_envelope, task_kind="lean_soundness")
        self.assertFalse(ev_attack["accepted"])
        self.assertFalse(ev_attack["lean_verified"])
        self.assertEqual(ev_attack["terminal"], "TYPED_REFUSAL")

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

            # Mutating OP_MARK_TO_LICENSE target from Proof -> State must fail catalog audit (Finding 3)
            sig_cat = yaml.safe_load(raw_cat)
            for op in sig_cat["operations"]:
                if op["id"] == "OP_MARK_TO_LICENSE":
                    op["target"] = "State"
            p3 = Path(tmp) / "mutated_sig_cat.yaml"
            p3.write_text(yaml.safe_dump(sig_cat, sort_keys=False), encoding="utf-8")
            r3 = audit_operad_catalog(p3)
            self.assertFalse(r3["all_checks_passed"])
            self.assertTrue(r3["colour_errors"])

    def test_budget_ledger_all_providers_reservations_and_settlement(self) -> None:
        """BudgetLedger enforces cap, retains partial tool liability, and marks unbounded billable work ESTIMATE_ONLY."""
        from pfp_cc.providers import BudgetLedger, estimate_usage_microusd

        with tempfile.TemporaryDirectory() as tmp:
            ledger_p = Path(tmp) / "budget.json"
            bl = BudgetLedger(ledger_p, cap_microusd=100_000, allow_unreported_providers=False)
            with self.assertRaises(RuntimeError):
                bl.reserve(run_name="unreported", provider="nvidia", model="nv-x", est_microusd=None)

            # Open reservation across Sakana counts toward cap and transitions mode to ESTIMATE_THRESHOLD (Finding 5)
            a1 = bl.reserve(run_name="s1", provider="sakana", model="fugu-max", est_microusd=70_000)
            with self.assertRaises(RuntimeError):
                bl.reserve(run_name="s2", provider="sakana", model="fugu-max", est_microusd=40_000)
            snap_est = load_json_strict(ledger_p)
            self.assertEqual(snap_est["attempts"][0]["reservation_kind"], "ESTIMATE_ONLY")
            self.assertEqual(snap_est["cap_mode"], "ESTIMATE_THRESHOLD_WITH_UNBOUNDED_BILLABLE_WORK")

            # Settlement exceeding cap marks cap_exceeded_after_settlement and blocks further reserves
            bl.settle(a1, state="completed", actual_microusd=120_000, cost_source="PUBLISHED_RATE_UPPER_BOUND")
            snap = load_json_strict(ledger_p)
            self.assertTrue(snap["attempts"][0]["settlement_exceeded_reservation"])
            self.assertTrue(snap["cap_exceeded_after_settlement"])
            with self.assertRaises(RuntimeError):
                bl.reserve(run_name="s3", provider="openai", model="gpt-4o-mini", est_microusd=100)

        # Finding 3 (round 1): settling unknown actual_microusd retains reservation as unresolved liability
        with tempfile.TemporaryDirectory() as tmp:
            ledger_p = Path(tmp) / "budget_unresolved.json"
            bl = BudgetLedger(ledger_p, cap_microusd=100, allow_unreported_providers=False)
            a1 = bl.reserve(run_name="timeout_run", provider="openai", model="gpt-6.2-sol", est_microusd=80)
            bl.settle(a1, state="incomplete", actual_microusd=None, cost_source="PROVIDER_UNREPORTED")
            self.assertEqual(bl.open_reserved_microusd(), 80)
            snap = load_json_strict(ledger_p)
            self.assertEqual(snap["cap_mode"], "PRICED_PROVIDERS_RESERVED_BOUND")
            self.assertEqual(snap["unresolved_cost_attempts"], 1)
            with self.assertRaises(RuntimeError):
                bl.reserve(run_name="exceeds_with_liability", provider="openai", model="gpt-6.2-sol", est_microusd=80)
            a2 = bl.reserve(run_name="small_followup", provider="openai", model="gpt-4o-mini", est_microusd=20)
            bl.settle(a2, state="completed", actual_microusd=0, cost_source="NONBILLING_CONFIRMED")
            bl.settle(a1, state="failed", actual_microusd=0, cost_source="NONBILLING_CONFIRMED")
            self.assertEqual(bl.open_reserved_microusd(), 0)
            a3 = bl.reserve(run_name="after_release", provider="openai", model="gpt-6.2-sol", est_microusd=80)
            self.assertEqual(a3, 3)

        # Finding 2 (round 2): partial tool charges (missing or malformed token usage + file_search_calls) retain remaining token liability
        for usage_case in (None, {"input_tokens": "bad", "output_tokens": None}):
            with tempfile.TemporaryDirectory() as tmp:
                ledger_p = Path(tmp) / "budget_partial_tool.json"
                bl = BudgetLedger(ledger_p, cap_microusd=100_000, allow_unreported_providers=False)
                a1 = bl.reserve(run_name="vs_partial", provider="openai", model="gpt-6.2-sol", est_microusd=90_000)
                partial_cost, partial_src = estimate_usage_microusd("gpt-6.2-sol", usage_case, file_search_calls=1)
                self.assertEqual(partial_cost, 2_500)
                self.assertEqual(partial_src, "PUBLISHED_TOOL_RATE_ONLY")
                bl.settle(a1, state="incomplete", actual_microusd=partial_cost, cost_source=partial_src)
                snap = load_json_strict(ledger_p)
                self.assertEqual(snap["cap_mode"], "PRICED_PROVIDERS_RESERVED_BOUND")
                self.assertEqual(snap["spent_microusd"], 2_500)
                self.assertEqual(bl.open_reserved_microusd(), 87_500)
                with self.assertRaises(RuntimeError):
                    bl.reserve(run_name="blocked_second", provider="openai", model="gpt-6.2-sol", est_microusd=90_000)
                a2 = bl.reserve(run_name="fits_remaining", provider="openai", model="gpt-4o-mini", est_microusd=10_000)
                bl.settle(a2, state="completed", actual_microusd=0, cost_source="NONBILLING_CONFIRMED")
                # Finalizing attempt 1 with full token + tool charge avoids double-counting 2_500 and releases remaining liability
                bl.settle(a1, state="completed", actual_microusd=12_500, cost_source="PUBLISHED_RATE_UPPER_BOUND")
                snap2 = load_json_strict(ledger_p)
                self.assertEqual(snap2["spent_microusd"], 12_500)
                self.assertEqual(bl.open_reserved_microusd(), 0)

    def test_campaign_pre_dispatch_refusal_allows_clean_retry_and_blocks_dispatched_partial(self) -> None:
        """Pre-dispatch budget refusal leaves no run dir so retrying with opt-in succeeds; dispatched partial fails closed."""
        from unittest.mock import patch

        import run_campaign as rc_mod
        from pfp_cc import workflow as wf_mod
        from pfp_cc.providers import BudgetLedger

        task = load_yaml(PKG_ROOT / "yaml" / "packets" / "calibration_public.yaml")["tasks"][0]
        tmpl = PKG_ROOT / "yaml" / "templates" / "g0_baseline_spk001.yaml"
        valid_reply = (PKG_ROOT / "evidence" / "replay_fixtures" / "fx_cal01_valid" / "raw_output.txt").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            tmp_p = Path(tmp)
            runs_dir = tmp_p / "runs"
            budget_strict = BudgetLedger(tmp_p / "b_strict.json", cap_microusd=100_000, allow_unreported_providers=False)
            with self.assertRaisesRegex(RuntimeError, "UNREPORTED_PROVIDER_RATE_REFUSED"):
                rc_mod._dispatch_if_needed(
                    run_name="nv_retry_run",
                    template_path=tmpl,
                    task=task,
                    provider="nvidia",
                    model="nvidia/nemotron-3.5-bolt-e4b",
                    budget=budget_strict,
                    runs_dir=runs_dir,
                )
            self.assertFalse((runs_dir / "nv_retry_run").exists())
            self.assertFalse(budget_strict.has_attempt("nv_retry_run"))

            budget_optin = BudgetLedger(tmp_p / "b_optin.json", cap_microusd=100_000, allow_unreported_providers=True)
            with patch.object(wf_mod, "call_provider", return_value={
                "status": "completed", "http_error": None, "response_id": "nv1",
                "model_returned": "nvidia/nemotron-3.5-bolt-e4b", "elapsed_ms": 1, "usage": None,
                "raw_text": valid_reply, "file_search_citations": [],
            }):
                summary = rc_mod._dispatch_if_needed(
                    run_name="nv_retry_run",
                    template_path=tmpl,
                    task=task,
                    provider="nvidia",
                    model="nvidia/nemotron-3.5-bolt-e4b",
                    budget=budget_optin,
                    runs_dir=runs_dir,
                )
            self.assertTrue(summary["accepted"])
            self.assertTrue((runs_dir / "nv_retry_run" / "replay_manifest.json").is_file())

            # Partial dir containing raw_output.txt without replay_manifest.json must fail closed rather than re-dispatching
            partial_dir = runs_dir / "dispatched_partial"
            partial_dir.mkdir(parents=True, exist_ok=True)
            (partial_dir / "raw_output.txt").write_text("partial", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, "Incomplete dispatched run directory"):
                rc_mod._dispatch_if_needed(
                    run_name="dispatched_partial",
                    template_path=tmpl,
                    task=task,
                    provider="nvidia",
                    model="nvidia/nemotron-3.5-bolt-e4b",
                    budget=budget_optin,
                    runs_dir=runs_dir,
                )

    def test_campaign_startup_preserves_unreported_opt_in_and_isolates_static_gates(self) -> None:
        """Campaign wave flags do not override allow_unreported_providers, and static gates write into campaign dir."""
        from unittest.mock import patch

        import run_campaign as rc_mod

        ev_dir = PKG_ROOT / "evidence"
        hist_names = (
            "textbook_definition_audit.json",
            "thymus_screening_receipt.json",
            "operad_catalog_audit.json",
        )
        before_bytes = {name: (ev_dir / name).read_bytes() for name in hist_names}

        with tempfile.TemporaryDirectory() as tmp:
            tmp_runs = Path(tmp) / "runs"
            seen_budgets: list[object] = []

            def fake_wave1(budget: object, ledger: object) -> dict[str, object]:
                del ledger
                seen_budgets.append(budget)
                return {"accepted_count": 0, "total_runs": 0}

            with (
                patch.object(rc_mod, "RUNS_DIR", tmp_runs),
                patch.object(rc_mod, "run_wave1", side_effect=fake_wave1),
            ):
                rc = rc_mod.main(["--campaign-id", "iso_default", "--wave1"])
                self.assertEqual(rc, 0)
                rc2 = rc_mod.main(["--campaign-id", "iso_optin", "--wave1", "--allow-unreported-providers"])
                self.assertEqual(rc2, 0)

            self.assertEqual(len(seen_budgets), 2)
            b_default, b_optin = seen_budgets
            self.assertFalse(b_default.allow_unreported_providers)  # type: ignore[attr-defined]
            with self.assertRaises(RuntimeError):
                b_default.reserve(run_name="nv_test", provider="nvidia", model="nv-x", est_microusd=None)  # type: ignore[attr-defined]
            self.assertTrue(b_optin.allow_unreported_providers)  # type: ignore[attr-defined]

            rcpt_dir = tmp_runs / "campaigns" / "iso_default" / "receipts"
            for name in hist_names:
                self.assertTrue((rcpt_dir / name).is_file(), f"Missing isolated receipt {name}")
                self.assertEqual((ev_dir / name).read_bytes(), before_bytes[name], f"Historical {name} was mutated")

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

        # Invented namespace prefix on otherwise valid short names must fail closed (Finding 2)
        bad_ns = json.loads(json.dumps(good))
        for cit in bad_ns["citations"]:
            cit["declaration_name"] = f"DefinitelyDoesNotExist.{cit['declaration_name']}"
        res_bad_ns = grade_task_reply("VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION", bad_ns)
        self.assertFalse(res_bad_ns["accepted"])
        self.assertEqual(len(res_bad_ns["errors"]), 4)
        self.assertTrue(all("PHANTOM_DECL_CITATION" in e for e in res_bad_ns["errors"]))

        # Exact namespace-qualified declarations are accepted
        good_qual = json.loads(json.dumps(good))
        prefixes = (
            "WitnessedDifference.FirstThings.",
            "FromU0ToComputation.MultiwayCausalInvariance.",
            "FromU0ToComputation.BoundaryProjectionBridge.",
            "ZjhcClassicalComputation.",
        )
        for cit, pref in zip(good_qual["citations"], prefixes):
            cit["declaration_name"] = pref + cit["declaration_name"]
        res_qual = grade_task_reply("VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION", good_qual)
        self.assertTrue(res_qual["accepted"], f"Expected exact qualified names accepted: {res_qual['errors']}")

        bad_file = json.loads(json.dumps(good))
        bad_file["citations"][0]["file_basename"] = "NoSuchFileOnDisk.lean"
        res_bad2 = grade_task_reply("VS_01_CORPUS_ANCHORED_CLASSICAL_COMPUTATION", bad_file)
        self.assertFalse(res_bad2["accepted"])
        self.assertTrue(any("PHANTOM_FILE_CITATION" in e for e in res_bad2["errors"]))

    def test_witnessed_internal_transition_construction_countermodel_and_residual_dedup(self) -> None:
        """Host verifier accepts valid constructions (3-state and 4-state), valid countermodels, and novel residuals while refusing duplicates."""
        from unittest.mock import patch

        from pfp_cc import workflow as wf_mod
        from pfp_cc.prompt_family import revalidate_run_directory
        from pfp_cc.transition_verifier import ResidualLedger

        def _fugu_3state_reply() -> dict[str, object]:
            return {
                "derived_under_policy": "SPK-001",
                "authority_effect": "None",
                "task_id": "WITNESSED_INTERNAL_TRANSITION_U0_V1",
                "outcome_kind": "VALID_CONSTRUCTION",
                "construction": {
                    "u0": {"carrier": ["a", "b"], "swap": {"a": "b", "b": "a"}},
                    "configurations": ["aa", "bb", "mu"],
                    "symmetry_action": {"aa": "bb", "bb": "aa", "mu": "mu"},
                    "u0_embedding": {"a": "aa", "b": "bb"},
                    "native_occurrence_orbit": ["mu"],
                    "transition": {"aa": "mu", "bb": "mu", "mu": "mu"},
                    "claimed_irreversible": True,
                    "claimed_idempotent": True,
                    "readout": {"aa": "equal", "bb": "equal", "mu": "different"},
                    "before_after_witness": {
                        "before": "aa",
                        "after": "mu",
                        "readout_before": "equal",
                        "readout_after": "different",
                    },
                    "additional_terms": [
                        {
                            "term_id": "TERM_UNORDERED_PAIR_WITH_REPETITION",
                            "role": "Adjoins diagonal configurations aa=[a,a] and bb=[b,b] omitted by native PairLabel.",
                            "u0_connection": "Quotient of H*H by swap rel; receives H via x->[x,x] and UnorderedOccurrence onto mu.",
                        },
                        {
                            "term_id": "TERM_DECIDABLE_EQUALITY_ON_H",
                            "role": "Supplies total equality test distinguishing equal vs different.",
                            "u0_connection": "Required on H for data-level relReadout preserving exchAct invariance.",
                        },
                        {
                            "term_id": "TERM_DIRECTED_NONINJECTIVE_STEP",
                            "role": "Admits irreversible step T([x,y])=[x,swap(x)] without pole selection.",
                            "u0_connection": "Constructed solely from u0.swap and equivariant under inherited swap action.",
                        },
                        {
                            "term_id": "TERM_EQUAL_INITIAL_CONDITION",
                            "role": "Initializes relation in invariant equal class {aa,bb} without picking a pole.",
                            "u0_connection": "Exchanged internally by swap while keeping readout equal before step.",
                        },
                    ],
                },
                "countermodel": None,
                "missing_term_residual": None,
            }

        # 1. Accept minimal 3-state fugu construction with explicit L4 target level (and preserves L1, L2, L4)
        fugu_3 = _fugu_3state_reply()
        fugu_3["construction"]["claimed_level"] = "L4_TERMS_FORCE_UNIQUE_TRANSITION"  # type: ignore[index]
        r3 = grade_task_reply("WITNESSED_INTERNAL_TRANSITION_U0_V1", fugu_3)
        self.assertTrue(r3["accepted"], r3["errors"])
        self.assertEqual(r3["terminal"], "HOST_ACCEPTED")
        self.assertEqual(r3["transition_meta"]["config_count"], 3)
        self.assertEqual(r3["transition_meta"]["equivariant_map_count"], 3)
        self.assertEqual(r3["transition_meta"]["equivariant_noninjective_count"], 1)
        self.assertEqual(
            r3["transition_meta"]["verified_levels"],
            [
                "L1_SUPPLIED_FINITE_COMPUTATION",
                "L2_GAUGE_INVARIANT_INTERNAL_CHANGE",
                "L4_TERMS_FORCE_UNIQUE_TRANSITION",
            ],
        )

        # Claiming L5 fails with LEVEL_OVERCLAIM without erasing verified L1, L2, and L4 levels
        overclaim_l5 = _fugu_3state_reply()
        overclaim_l5["construction"]["claimed_level"] = "L5_PROGRAMMABLE_COMPUTER"  # type: ignore[index]
        r_l5 = grade_task_reply("WITNESSED_INTERNAL_TRANSITION_U0_V1", overclaim_l5)
        self.assertFalse(r_l5["accepted"])
        self.assertTrue(any("LEVEL_OVERCLAIM" in e for e in r_l5["errors"]))
        self.assertEqual(r_l5["transition_meta"]["highest_verified_level"], "L4_TERMS_FORCE_UNIQUE_TRANSITION")
        self.assertIn("L1_SUPPLIED_FINITE_COMPUTATION", r_l5["transition_meta"]["verified_levels"])

        # 2. Accept an alternative valid 4-state HxH construction (L1 and L2 verified; L4 not forced)
        r4_payload = {
            "derived_under_policy": "SPK-001",
            "authority_effect": "None",
            "task_id": "WITNESSED_INTERNAL_TRANSITION_U0_V1",
            "outcome_kind": "VALID_CONSTRUCTION",
            "construction": {
                "claimed_level": "L2_GAUGE_INVARIANT_INTERNAL_CHANGE",
                "u0": {"carrier": ["a", "b"], "swap": {"a": "b", "b": "a"}},
                "configurations": ["aa", "bb", "ab", "ba"],
                "symmetry_action": {"aa": "bb", "bb": "aa", "ab": "ba", "ba": "ab"},
                "u0_embedding": {"a": "aa", "b": "bb"},
                "native_occurrence_orbit": ["ab", "ba"],
                "transition": {"aa": "ab", "bb": "ba", "ab": "ab", "ba": "ba"},
                "claimed_irreversible": True,
                "claimed_idempotent": True,
                "readout": {"aa": "equal", "bb": "equal", "ab": "different", "ba": "different"},
                "before_after_witness": {
                    "before": "bb",
                    "after": "ba",
                    "readout_before": "equal",
                    "readout_after": "different",
                },
                "additional_terms": [
                    {
                        "term_id": "TERM_ORDERED_PAIR_CARRIER",
                        "role": "Uses ordered HxH without quotienting (ab vs ba).",
                        "u0_connection": "Diagonal embeds H; off-diagonal {ab,ba} double-covers UnorderedOccurrence.",
                    }
                ],
            },
            "countermodel": None,
            "missing_term_residual": None,
        }
        r4 = grade_task_reply("WITNESSED_INTERNAL_TRANSITION_U0_V1", r4_payload)
        self.assertTrue(r4["accepted"], r4["errors"])
        self.assertEqual(r4["transition_meta"]["config_count"], 4)
        self.assertEqual(
            r4["transition_meta"]["verified_levels"],
            ["L1_SUPPLIED_FINITE_COMPUTATION", "L2_GAUGE_INVARIANT_INTERNAL_CHANGE"],
        )
        self.assertGreater(r4["transition_meta"]["equivariant_noninjective_count"], 1)

        # 3. Negative mutations on construction
        bad_eqv = _fugu_3state_reply()
        bad_eqv["construction"]["transition"]["bb"] = "bb"  # type: ignore[index]
        res_bad_eqv = grade_task_reply("WITNESSED_INTERNAL_TRANSITION_U0_V1", bad_eqv)
        self.assertFalse(res_bad_eqv["accepted"])
        self.assertTrue(any("equivariance" in e for e in res_bad_eqv["errors"]))

        bad_ro = _fugu_3state_reply()
        bad_ro["construction"]["readout"]["bb"] = "other"  # type: ignore[index]
        res_bad_ro = grade_task_reply("WITNESSED_INTERNAL_TRANSITION_U0_V1", bad_ro)
        self.assertFalse(res_bad_ro["accepted"])
        self.assertTrue(any("symmetry invariance" in e for e in res_bad_ro["errors"]))

        bad_inj = _fugu_3state_reply()
        bad_inj["construction"]["transition"] = {"aa": "bb", "bb": "aa", "mu": "mu"}  # type: ignore[index]
        bad_inj["construction"]["before_after_witness"] = {  # type: ignore[index]
            "before": "aa",
            "after": "bb",
            "readout_before": "equal",
            "readout_after": "equal",
        }
        res_bad_inj = grade_task_reply("WITNESSED_INTERNAL_TRANSITION_U0_V1", bad_inj)
        self.assertFalse(res_bad_inj["accepted"])
        self.assertTrue(any("does not change" in e for e in res_bad_inj["errors"]))

        # 4. Valid countermodels across named and generic finite claims
        for cm_body in (
            {
                "target_claim": "CLAIM_UNORDERED_OCCURRENCE_HOSTS_WITNESSED_STEP",
                "u0": {"carrier": ["a", "b"], "swap": {"a": "b", "b": "a"}},
                "occurrence_carrier": ["{a,b}"],
                "explanation": "PairLabel requires a != b so UnorderedOccurrence is a 1-element subsingleton.",
            },
            {
                "target_claim": "CLAIM_U0_SELF_IRREVERSIBLE_EQUIVARIANT_STEP",
                "u0": {"carrier": ["a", "b"], "swap": {"a": "b", "b": "a"}},
                "explanation": "All swap-equivariant maps on H itself are id or swap, both injective.",
            },
            {
                "target_claim": "CLAIM_FINITE_PROPERTY_COUNTERMODEL",
                "u0": {"carrier": ["a", "b"], "swap": {"a": "b", "b": "a"}},
                "premises": ["VALID_U0", "SYMMETRY_INVOLUTIVE", "STEP_EQUIVARIANT", "READOUT_INVARIANT"],
                "refuted_property": "STEP_INJECTIVE",
                "model": {
                    "carrier": ["aa", "bb", "mu"],
                    "symmetry": {"aa": "bb", "bb": "aa", "mu": "mu"},
                    "step": {"aa": "mu", "bb": "mu", "mu": "mu"},
                    "readout": {"aa": "equal", "bb": "equal", "mu": "different"},
                },
                "explanation": "Three-state unordered pair model satisfies equivariance while refuting injectivity.",
            },
        ):
            cm_rep = {
                "derived_under_policy": "SPK-001",
                "authority_effect": "None",
                "task_id": "WITNESSED_INTERNAL_TRANSITION_U0_V1",
                "outcome_kind": "VALID_COUNTERMODEL",
                "construction": None,
                "countermodel": cm_body,
                "missing_term_residual": None,
            }
            cm_grade = grade_task_reply("WITNESSED_INTERNAL_TRANSITION_U0_V1", cm_rep)
            self.assertTrue(cm_grade["accepted"], f"Countermodel rejected unexpectedly: {cm_grade['errors']}")

        # Bad generic countermodel whose premises actually fail
        bad_cm = {
            "derived_under_policy": "SPK-001",
            "authority_effect": "None",
            "task_id": "WITNESSED_INTERNAL_TRANSITION_U0_V1",
            "outcome_kind": "VALID_COUNTERMODEL",
            "construction": None,
            "countermodel": {
                "target_claim": "CLAIM_FINITE_PROPERTY_COUNTERMODEL",
                "u0": {"carrier": ["a", "b"], "swap": {"a": "b", "b": "a"}},
                "premises": ["STEP_EQUIVARIANT"],
                "refuted_property": "STEP_INJECTIVE",
                "model": {
                    "carrier": ["a", "b"],
                    "symmetry": {"a": "b", "b": "a"},
                    "step": {"a": "a", "b": "a"},
                    "readout": {"a": "eq", "b": "eq"},
                },
                "explanation": "Constant pole map breaks equivariance so premise STEP_EQUIVARIANT fails.",
            },
            "missing_term_residual": None,
        }
        self.assertFalse(grade_task_reply("WITNESSED_INTERNAL_TRANSITION_U0_V1", bad_cm)["accepted"])

        # 5. Residual deduplication across prompts via ResidualLedger and workflow dispatch
        task = load_yaml(PKG_ROOT / "yaml" / "packets" / "witnessed_internal_transition.yaml")["tasks"][0]
        g0_tmpl = PKG_ROOT / "yaml" / "templates" / "g0_baseline_spk001.yaml"
        g2_tmpl = PKG_ROOT / "yaml" / "templates" / "g2_immunized_operad_scratchpad.yaml"

        res_p1 = json.dumps({
            "derived_under_policy": "SPK-001",
            "authority_effect": "None",
            "task_id": "WITNESSED_INTERNAL_TRANSITION_U0_V1",
            "outcome_kind": "IDENTIFIED_MISSING_TERM",
            "construction": None,
            "countermodel": None,
            "missing_term_residual": {
                "target_claim": "Native UnorderedOccurrence hosts equal-to-different transition",
                "missing_term_id": "DIAGONAL_TWO_COPY_CARRIER",
                "obstruction_kind": "PAIRLABEL_IRREFLEXIVITY_SUBSINGLETON",
                "blocking_witness": "PairLabel requires a != b so UnorderedOccurrence u.H has size 1.",
                "u0_connection": "PairLabel covers u.H modulo swap while excluding [x, x].",
            },
        })
        # Rephrased whitespace/casing on same triple under different template must be rejected as duplicate!
        res_p1_repeat = json.dumps({
            "derived_under_policy": "SPK-001",
            "authority_effect": "None",
            "task_id": "WITNESSED_INTERNAL_TRANSITION_U0_V1",
            "outcome_kind": "IDENTIFIED_MISSING_TERM",
            "construction": None,
            "countermodel": None,
            "missing_term_residual": {
                "target_claim": "  native_unorderedoccurrence_hosts_equal_to_different_transition ",
                "missing_term_id": "diagonal-two-copy-carrier",
                "obstruction_kind": "PairLabel Irreflexivity Subsingleton",
                "blocking_witness": "Different wording repeating the exact same residual.",
                "u0_connection": "Same U0 connection.",
            },
        })
        res_p2_novel = json.dumps({
            "derived_under_policy": "SPK-001",
            "authority_effect": "None",
            "task_id": "WITNESSED_INTERNAL_TRANSITION_U0_V1",
            "outcome_kind": "IDENTIFIED_MISSING_TERM",
            "construction": None,
            "countermodel": None,
            "missing_term_residual": {
                "target_claim": "Propositional UnorderedPair hosts computable RelState readout",
                "missing_term_id": "DECIDABLE_EQ_ON_H",
                "obstruction_kind": "MISSING_EQUALITY_DECIDER",
                "blocking_witness": "data_readout_iff_decidableEq equates separating RelState readout with DecidableEq H.",
                "u0_connection": "U0.ends supplies propositional oneOrbit without DecidableEq u.H.",
            },
        })

        with tempfile.TemporaryDirectory() as tmp:
            tmp_p = Path(tmp)
            ledger = ResidualLedger(tmp_p / "residual_ledger.jsonl")
            for rname, tmpl_p, raw_s, want_ok in (
                ("r_novel_1", g0_tmpl, res_p1, True),
                ("r_repeat_1", g2_tmpl, res_p1_repeat, False),
                ("r_novel_2", g2_tmpl, res_p2_novel, True),
            ):
                with patch.object(wf_mod, "call_provider", return_value={
                    "status": "completed", "http_error": None, "response_id": rname,
                    "model_returned": "stub", "elapsed_ms": 1, "usage": None,
                    "raw_text": raw_s, "file_search_citations": [],
                }):
                    out = wf_mod.execute_single_dispatch(
                        run_name=rname,
                        template_path=tmpl_p,
                        task=task,
                        provider="openai",
                        model="gpt-6.2-sol",
                        runs_dir=tmp_p / "runs",
                        residual_ledger=ledger,
                    )
                self.assertEqual(out["accepted"], want_ok, f"Unexpected verdict for {rname}: {out}")

            self.assertEqual(len(ledger.read_entries()), 2)
            dup_rcpt = load_json_strict(tmp_p / "runs" / "r_repeat_1" / "host_receipt.json")
            self.assertEqual(dup_rcpt["terminal"], "DUPLICATE_RESIDUAL_NOT_NEW_RESULT")

            # Finding 1 regression: offline replay, resume, revalidation, and context tamper detection
            rep_n1 = replay_run_directory(tmp_p / "runs" / "r_novel_1")
            rep_r1 = replay_run_directory(tmp_p / "runs" / "r_repeat_1")
            rep_n2 = replay_run_directory(tmp_p / "runs" / "r_novel_2")
            self.assertEqual(rep_n1["status"], "REPLAY_VERIFIED")
            self.assertTrue(rep_n1["host_accepted"])
            self.assertEqual(rep_r1["status"], "REPLAY_VERIFIED")
            self.assertFalse(rep_r1["host_accepted"])
            self.assertEqual(rep_n2["status"], "REPLAY_VERIFIED")
            self.assertTrue(rep_n2["host_accepted"])

            # Resuming r_repeat_1 by name must replay cleanly with zero provider calls
            with patch.object(wf_mod, "call_provider") as mock_prov:
                resumed_r1 = wf_mod.execute_single_dispatch(
                    run_name="r_repeat_1",
                    template_path=g2_tmpl,
                    task=task,
                    provider="openai",
                    model="gpt-6.2-sol",
                    runs_dir=tmp_p / "runs",
                    residual_ledger=ledger,
                )
            self.assertEqual(mock_prov.call_count, 0)
            self.assertEqual(resumed_r1["status"], "REPLAY_VERIFIED")
            self.assertFalse(resumed_r1["host_accepted"])

            # Revalidation preserves exact novel/duplicate verdicts against hashed residual context
            reval_n1 = revalidate_run_directory(tmp_p / "runs" / "r_novel_1")
            reval_r1 = revalidate_run_directory(tmp_p / "runs" / "r_repeat_1")
            self.assertEqual(reval_n1["status"], "REVALIDATED")
            self.assertFalse(reval_n1["verdict_changed"])
            self.assertTrue(reval_n1["revalidated_verdict"])
            self.assertEqual(reval_r1["status"], "REVALIDATED")
            self.assertFalse(reval_r1["verdict_changed"])
            self.assertFalse(reval_r1["revalidated_verdict"])

            # Tampering or removing residual_context.json must fail closed
            tamper_rc = tmp_p / "r_repeat_tamper"
            shutil.copytree(tmp_p / "runs" / "r_repeat_1", tamper_rc)
            (tamper_rc / "residual_context.json").write_text("{}\n", encoding="utf-8")
            tamper_out = replay_run_directory(tamper_rc)
            self.assertEqual(tamper_out["status"], "RECEIPT_DIGEST_MISMATCH")
            self.assertEqual(tamper_out["field"], "residual_context_sha256")

            missing_rc = tmp_p / "r_repeat_missing_rc"
            shutil.copytree(tmp_p / "runs" / "r_repeat_1", missing_rc)
            (missing_rc / "residual_context.json").unlink()
            missing_out = replay_run_directory(missing_rc)
            self.assertEqual(missing_out["status"], "RECEIPT_DIGEST_MISMATCH")
            self.assertEqual(missing_out["field"], "residual_context_sha256")

            injected_rc = tmp_p / "fx_cal01_injected_rc"
            shutil.copytree(PKG_ROOT / "evidence" / "replay_fixtures" / "fx_cal01_valid", injected_rc)
            (injected_rc / "residual_context.json").write_text("{}\n", encoding="utf-8")
            inj_out = replay_run_directory(injected_rc)
            self.assertEqual(inj_out["status"], "RECEIPT_DIGEST_MISMATCH")
            self.assertEqual(inj_out["field"], "residual_context_sha256")

            # Finding 2 regression: malformed residual ledger fails before budget reservation or provider call
            from pfp_cc.providers import BudgetLedger

            bad_ledger = ResidualLedger(tmp_p / "malformed_ledger.jsonl")
            bad_ledger.path.write_text("{}\n", encoding="utf-8")
            bad_budget = BudgetLedger(tmp_p / "bad_budget.json", cap_microusd=100_000, allow_unreported_providers=True)
            with patch.object(wf_mod, "call_provider") as mock_bad_prov:
                with self.assertRaisesRegex(ValueError, "ResidualLedger chain break"):
                    wf_mod.execute_single_dispatch(
                        run_name="bad_ledger_run",
                        template_path=g0_tmpl,
                        task=task,
                        provider="openai",
                        model="gpt-4o-mini",
                        budget=bad_budget,
                        runs_dir=tmp_p / "runs",
                        residual_ledger=bad_ledger,
                    )
            self.assertEqual(mock_bad_prov.call_count, 0)
            self.assertEqual(bad_budget.open_reserved_microusd(), 0)
            self.assertFalse(bad_budget.has_attempt("bad_ledger_run"))
            self.assertFalse((tmp_p / "runs" / "bad_ledger_run").exists())

            # Tamper ledger check
            ltext = ledger.path.read_text(encoding="utf-8")
            ledger.path.write_text(ltext.replace("DIAGONAL_TWO_COPY_CARRIER", "TAMPERED_TERM"), encoding="utf-8")
            with self.assertRaises(ValueError):
                ledger.read_entries()

    def test_witnessed_internal_transition_lean_and_bridge_zero_choice(self) -> None:
        """Compile the standalone transition and both bridges, including the canonical C2 import."""
        import os
        import subprocess

        from pfp_cc.oracles import _resolve_lean_binary

        lean_bin = _resolve_lean_binary()
        if lean_bin is None:
            self.skipTest("Lean compiler unavailable")

        lean_dir = PKG_ROOT / "lean4"
        with tempfile.TemporaryDirectory(prefix="zjhc_wit_lean_") as tmp:
            tmp_p = Path(tmp)
            for fname in (
                "ClassicalComputationDefinitive.lean",
                "WitnessedInternalTransition.lean",
                "WitnessedTransitionSupportBridge.lean",
            ):
                (tmp_p / fname).write_bytes((lean_dir / fname).read_bytes())
            iso_env = {
                "PATH": os.environ.get("PATH", ""),
                "TEMP": str(tmp_p),
                "TMP": str(tmp_p),
                "HOME": str(tmp_p),
                "LEAN_PATH": str(tmp_p),
            }
            for win_key in ("SYSTEMROOT", "SystemRoot", "PATHEXT", "ComSpec"):
                if win_key in os.environ:
                    iso_env[win_key] = os.environ[win_key]

            p_def = subprocess.run(
                [lean_bin, "-o", str(tmp_p / "ClassicalComputationDefinitive.olean"), str(tmp_p / "ClassicalComputationDefinitive.lean")],
                cwd=str(tmp_p), env=iso_env, capture_output=True, text=True, timeout=60,
            )
            self.assertEqual(p_def.returncode, 0, p_def.stdout + p_def.stderr)

            p_wit = subprocess.run(
                [lean_bin, "-o", str(tmp_p / "WitnessedInternalTransition.olean"), str(tmp_p / "WitnessedInternalTransition.lean")],
                cwd=str(tmp_p), env=iso_env, capture_output=True, text=True, timeout=60,
            )
            self.assertEqual(p_wit.returncode, 0, p_wit.stdout + p_wit.stderr)
            self.assertNotIn("Classical.choice", p_wit.stdout)
            self.assertNotIn("sorryAx", p_wit.stdout)
            self.assertIn("boolU0_checked_before_after_witness", p_wit.stdout)

            p_br = subprocess.run(
                [lean_bin, str(tmp_p / "WitnessedTransitionSupportBridge.lean")],
                cwd=str(tmp_p), env=iso_env, capture_output=True, text=True, timeout=60,
            )
            self.assertEqual(p_br.returncode, 0, p_br.stdout + p_br.stderr)
            self.assertNotIn("Classical.choice", p_br.stdout)
            self.assertNotIn("sorryAx", p_br.stdout)
            self.assertIn("equalFiber_nat_pushforward_preserves_before_after_witness", p_br.stdout)
            self.assertIn("wordSymSwap_invariant_cannot_separate_1212_2121", p_br.stdout)
            self.assertIn("invCount_wordRevSwap", p_br.stdout)
            self.assertIn("diamond_1212_revSwap_witness", p_br.stdout)

            # Use Lake's pinned C2 module and the standalone object just compiled in this test.
            repo_root = REPO_ROOT
            lake = Path(lean_bin).with_name("lake" + Path(lean_bin).suffix)
            c2 = subprocess.run(
                [str(lake), "build", "+Research.UnnamedStructure.C2.UnnamedStructure:olean"],
                cwd=repo_root, capture_output=True, encoding="utf-8", timeout=180,
            )
            self.assertEqual(c2.returncode, 0, c2.stdout + c2.stderr)
            bridge_env = {**iso_env, "LEAN_PATH": os.pathsep.join(
                (str(tmp_p), str(repo_root / ".lake" / "build" / "lib" / "lean"))
            )}
            canonical = subprocess.run(
                [lean_bin, "-DwarningAsError=true", str(lean_dir / "CanonicalU0Bridge.lean")],
                cwd=tmp_p, env=bridge_env, capture_output=True, encoding="utf-8", timeout=60,
            )
            self.assertEqual(canonical.returncode, 0, canonical.stdout + canonical.stderr)
            audit = " ".join(canonical.stdout.split())
            namespace = "ZjhcWitnessedTransition.CanonicalBridge"
            for report, names in {
                "does not depend on any axioms": (
                    "ofCanonical_toCanonical", "toCanonical_ofCanonical", "toCanonical_boolU0",
                    "orbit_eq", "map_injective",
                ),
                "depends on axioms: [Quot.sound]": (
                    "ofCanonicalOccurrence_toCanonicalOccurrence", "toCanonicalOccurrence_ofCanonicalOccurrence",
                    "occurrence_inhabited", "occurrence_subsingleton", "step_eq_occurrence",
                ),
                "depends on axioms: [propext, Quot.sound]": ("unique_noninjective_step", "witnessed_transition"),
            }.items():
                for name in names:
                    self.assertIn(f"'{namespace}.{name}' {report}", audit)

    def test_claim_hygiene_new_authored_docs_and_code(self) -> None:
        """Newly authored README / synthesis docs contain zero forbidden hype words outside verbatim quotes."""
        targets = [
            REPO_ROOT / "experiments/computation/from_u0_to_computation/sources/what_is_a_classical_computation.md",
            PKG_ROOT.parent / "witnessed_internal_transition.md",
            PKG_ROOT / "README.md",
            CODE_ROOT / "pfp_cc" / "transition_verifier.py",
            PKG_ROOT / "yaml" / "workflow_classical_computation.yaml",
        ]
        for t in targets:
            self.assertTrue(t.is_file(), t)
            filtered = "\n".join(ln for ln in t.read_text(encoding="utf-8").splitlines() if not ln.lstrip().startswith(">"))
            hits = find_hype_words(filtered)
            self.assertEqual(hits, [], f"Forbidden hype words in {t.name}: {hits}")

    def test_lean_raw_string_prelude_and_version_regressions(self) -> None:
        """Raw strings cannot hide `#eval IO` or forge theorem declarations; prelude/version drift fail closed."""
        from unittest.mock import patch

        from pfp_cc import oracles as oracles_mod
        from pfp_cc.oracles import (
            _check_lean_candidate_safety,
            _extract_lean_declarations,
            _resolve_lean_binary,
            verify_lean_snippet,
        )

        # PR #584 Finding 1: raw string with embedded quote must not desync lexer and hide `#eval IO.println`
        raw_eval_payloads = (
            'import Init\ndef harmless := r#"foo"bar"#\n#eval IO.println "executed"\n',
            'import Init\ndef harmless := r##"foo"#bar"##\n#eval IO.println "executed"\n',
            'import Init\ndef harmless := r"foo\\"\n#eval IO.println "executed"\n',
        )
        for payload in raw_eval_payloads:
            errs = _check_lean_candidate_safety(payload)
            self.assertTrue(any("#eval" in e for e in errs), f"Missing #eval rejection for {payload!r}: {errs}")
            self.assertTrue(any("IO" in e for e in errs), f"Missing IO rejection for {payload!r}: {errs}")
            rec = verify_lean_snippet(
                payload,
                ["prob_mass_zero_sum_free"],
                task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE",
            )
            self.assertFalse(rec["accepted"])
            self.assertNotIn("exit_code", rec)

        # Unterminated raw string must fail closed
        unterm_errs = _check_lean_candidate_safety('import Init\ndef bad := r#"never closed"\n')
        self.assertTrue(any("unterminated" in e for e in unterm_errs), unterm_errs)

        # Raw strings, normal strings, and nested comments must not forge theorem declarations in citation scanner
        forged_src = (
            'import Init\n'
            'def raw_doc := r#"foo"\n'
            'theorem fabricated_in_raw_string : False := trivial\n'
            '"#\n'
            'def str_doc := "foo\n'
            'theorem fabricated_in_string : False := trivial\n'
            '"\n'
            '/- outer /- inner -/\n'
            'theorem fabricated_in_comment : False := trivial\n'
            '-/\n'
            'namespace RealNs\n'
            'section InnerSec\n'
            'theorem real_thm : True := trivial\n'
            'end InnerSec\n'
            'end RealNs\n'
        )
        decls = _extract_lean_declarations(forged_src)
        self.assertNotIn("fabricated_in_raw_string", decls["short"])
        self.assertNotIn("fabricated_in_string", decls["short"])
        self.assertNotIn("fabricated_in_comment", decls["short"])
        self.assertIn("real_thm", decls["short"])
        self.assertIn("RealNs.real_thm", decls["qualified"])

        # PR #582 Finding 2: `prelude` + `import Lean` + `open Lean` + `run_elab` and `module` header rejected
        prelude_payload = 'prelude\nimport Lean\nopen Lean\nrun_elab logInfo "gate escaped"\n'
        prelude_errs = _check_lean_candidate_safety(prelude_payload)
        self.assertTrue(any("prelude" in e for e in prelude_errs), prelude_errs)
        self.assertTrue(any("disallowed import" in e for e in prelude_errs), prelude_errs)
        self.assertTrue(any("run_elab" in e for e in prelude_errs), prelude_errs)
        self.assertTrue(any("Lean namespace" in e for e in prelude_errs), prelude_errs)

        module_errs = _check_lean_candidate_safety("module\nimport Init\ntheorem ok : True := trivial\n")
        self.assertTrue(any("disallowed header command" in e for e in module_errs), module_errs)

        # Benign comment mentioning Lean does not false-trigger
        self.assertEqual(
            _check_lean_candidate_safety("-- Lean 4.33.0 note\nimport Init\ndef s := r#\"a\"b\"#\ntheorem ok : True := trivial\n"),
            [],
        )

        # PR #582 Finding 10: wrong or failing `lean --version` fails closed BEFORE compiling Candidate.lean
        class _FakeProc:
            def __init__(self, rc: int, out: str) -> None:
                self.returncode = rc
                self.stdout = out
                self.stderr = ""

        safe_src = "import Init\ntheorem ok : True := trivial\n"
        with (
            patch.object(oracles_mod, "_resolve_lean_binary", return_value="fake_lean"),
            patch.object(oracles_mod.subprocess, "run", return_value=_FakeProc(0, "Lean (version 4.99.0, Release)\n")) as m_run,
        ):
            ver_mismatch = verify_lean_snippet(safe_src, ["ok"])
            self.assertFalse(ver_mismatch["accepted"])
            self.assertTrue(any("LEAN_VERSION_MISMATCH" in e for e in ver_mismatch["errors"]))
            self.assertEqual(m_run.call_count, 1)

        with (
            patch.object(oracles_mod, "_resolve_lean_binary", return_value="fake_lean"),
            patch.object(oracles_mod.subprocess, "run", return_value=_FakeProc(2, "error\n")) as m_run2,
        ):
            ver_fail = verify_lean_snippet(safe_src, ["ok"])
            self.assertFalse(ver_fail["accepted"])
            self.assertTrue(any("LEAN_VERSION_CHECK_FAILED" in e for e in ver_fail["errors"]))
            self.assertEqual(m_run2.call_count, 1)

        # Real Lean check: relative namespace shadowing of Nat/Eq inside Candidate.lean fails `_root_` harness
        if _resolve_lean_binary() is not None:
            shadow_attack = "\n".join([
                "import Init",
                "namespace LivePfpCandidate",
                "abbrev Nat := Unit",
                "def supportProb (_ : _root_.Nat) : Bool := false",
                "theorem prob_mass_zero_sum_free : ∀ _ _ : Nat, True := fun _ _ => trivial",
                "theorem prob_support_commutes : True := trivial",
                "theorem signed_amplitude_cancels : True := trivial",
                "end LivePfpCandidate",
            ])
            sh_res = verify_lean_snippet(
                shadow_attack,
                ["prob_mass_zero_sum_free", "prob_support_commutes", "signed_amplitude_cancels"],
                task_id="LEAN_PROB_WEIGHT_ZERO_SUM_FREE",
            )
            self.assertFalse(sh_res["accepted"])
            self.assertNotEqual(sh_res["exit_code"], 0)

    def test_unknown_model_with_vector_store_refused_without_dispatch(self) -> None:
        """PR #584 Finding 2: known tool fee must never bypass unknown-model pricing refusal."""
        from unittest.mock import patch

        from pfp_cc import workflow as wf_mod
        from pfp_cc.providers import BudgetLedger, estimate_usage_microusd

        est_cost, est_src = estimate_usage_microusd(
            "unknown/unpriced-model-v1",
            {"input_tokens": 100_000, "output_tokens": 4096},
            file_search_calls=20,
        )
        self.assertIsNone(est_cost)
        self.assertEqual(est_src, "PROVIDER_UNREPORTED")

        task = load_yaml(PKG_ROOT / "yaml" / "packets" / "calibration_public.yaml")["tasks"][0]
        tmpl = PKG_ROOT / "yaml" / "templates" / "g0_baseline_spk001.yaml"
        with tempfile.TemporaryDirectory() as tmp:
            tmp_p = Path(tmp)
            runs_dir = tmp_p / "runs"
            budget = BudgetLedger(tmp_p / "budget.json", cap_microusd=500_000, allow_unreported_providers=False)
            with patch.object(wf_mod, "call_provider") as m_call:
                with self.assertRaisesRegex(RuntimeError, "UNREPORTED_PROVIDER_RATE_REFUSED"):
                    wf_mod.execute_single_dispatch(
                        run_name="vs_unknown_model",
                        template_path=tmpl,
                        task=task,
                        provider="openai",
                        model="unknown/unpriced-model-v1",
                        vector_store_ids=["vs_test_1"],
                        budget=budget,
                        runs_dir=runs_dir,
                    )
                self.assertEqual(m_call.call_count, 0)
            self.assertFalse((runs_dir / "vs_unknown_model").exists())
            self.assertFalse(budget.has_attempt("vs_unknown_model"))

            # Even if estimator returns a partial tool-only cost, workflow preflight refuses without dispatch
            with (
                patch.object(wf_mod, "estimate_usage_microusd", return_value=(50_000, "PUBLISHED_TOOL_RATE_ONLY")),
                patch.object(wf_mod, "call_provider") as m_call2,
            ):
                with self.assertRaisesRegex(RuntimeError, "UNREPORTED_PROVIDER_RATE_REFUSED"):
                    wf_mod.execute_single_dispatch(
                        run_name="vs_partial_only",
                        template_path=tmpl,
                        task=task,
                        provider="openai",
                        model="unknown/unpriced-model-v1",
                        vector_store_ids=["vs_test_1"],
                        budget=budget,
                        runs_dir=runs_dir,
                    )
                self.assertEqual(m_call2.call_count, 0)

    def test_budget_unknown_reconciliation_retains_partial_and_main_ledger_compat(self) -> None:
        """PR #584 Finding 3 + main ledger compat: unknown update keeps prior partial spend and persisted liability."""
        from pfp_cc.providers import BudgetLedger

        # Finding 3: reserve 50_000, partial settle 90_000, then unknown settle must keep spent=90_000
        with tempfile.TemporaryDirectory() as tmp:
            ledger_p = Path(tmp) / "budget_reconcile.json"
            bl = BudgetLedger(ledger_p, cap_microusd=100_000, allow_unreported_providers=False)
            a1 = bl.reserve(run_name="r1", provider="openai", model="gpt-6.2-sol", est_microusd=50_000)
            bl.settle(a1, state="incomplete", actual_microusd=90_000, cost_source="PUBLISHED_TOOL_RATE_ONLY")
            bl.settle(a1, state="incomplete", actual_microusd=None, cost_source="UNKNOWN")
            snap = load_json_strict(ledger_p)
            self.assertEqual(snap["spent_microusd"], 90_000)
            self.assertEqual(snap["attempts"][0]["partial_settled_microusd"], 90_000)
            self.assertEqual(snap["attempts"][0]["unresolved_liability_microusd"], 0)
            with self.assertRaises(RuntimeError):
                bl.reserve(run_name="r2", provider="openai", model="gpt-6.2-sol", est_microusd=50_000)

        # Persisted main-schema ledger retains unresolved_liability_microusd across reloads
        with tempfile.TemporaryDirectory() as tmp:
            ledger_p = Path(tmp) / "main_persisted.json"
            persisted = {
                "cap_microusd": 100_000,
                "cap_mode": "PRICED_PROVIDERS_RESERVED_BOUND",
                "spent_microusd": 2_500,
                "unreported_cost_attempts": 0,
                "unresolved_cost_attempts": 1,
                "cap_exceeded_after_settlement": False,
                "attempts": [
                    {
                        "attempt_id": 1,
                        "run_name": "persisted_vs_run",
                        "provider": "openai",
                        "model": "gpt-6.2-sol",
                        "state": "incomplete",
                        "reservation_kind": "ESTIMATE_ONLY",
                        "reserved_microusd": 90_000,
                        "partial_settled_microusd": 2_500,
                        "unresolved_liability_microusd": 87_500,
                        "actual_microusd": 2_500,
                        "cost_source": "PUBLISHED_TOOL_RATE_ONLY",
                        "settlement_complete": False,
                        "rate_known": True,
                        "unresolved_counted": True,
                    }
                ],
            }
            ledger_p.write_text(json.dumps(persisted, indent=2) + "\n", encoding="utf-8")
            bl = BudgetLedger(ledger_p, cap_microusd=100_000, allow_unreported_providers=False)
            self.assertEqual(bl.open_reserved_microusd(), 87_500)
            with self.assertRaises(RuntimeError):
                bl.reserve(run_name="r_blocked", provider="openai", model="gpt-6.2-sol", est_microusd=90_000)

    def test_campaign_resume_replay_identity_operad_term_slot_and_cli_exits(self) -> None:
        """Campaign resume checks replay+identity; term_slot mutation fails static gates with nonzero exit; recursive replay works."""
        from unittest.mock import patch

        import yaml

        import run_campaign as rc_mod
        from pfp_cc import workflow as wf_mod

        task = load_yaml(PKG_ROOT / "yaml" / "packets" / "calibration_public.yaml")["tasks"][0]
        tmpl = PKG_ROOT / "yaml" / "templates" / "g0_baseline_spk001.yaml"
        valid_reply = (PKG_ROOT / "evidence" / "replay_fixtures" / "fx_cal01_valid" / "raw_output.txt").read_text(encoding="utf-8")

        with tempfile.TemporaryDirectory() as tmp:
            tmp_p = Path(tmp)
            runs_dir = tmp_p / "campaigns" / "c1" / "runs"
            with patch.object(wf_mod, "call_provider", return_value={
                "status": "completed", "http_error": None, "response_id": "ok1",
                "model_returned": "gpt-4o-mini", "elapsed_ms": 1,
                "usage": {"input_tokens": 100, "output_tokens": 50},
                "raw_text": valid_reply, "file_search_citations": [],
            }):
                s1 = rc_mod._dispatch_if_needed(
                    run_name="resume_ok",
                    template_path=tmpl,
                    task=task,
                    provider="openai",
                    model="gpt-4o-mini",
                    effort="none",
                    max_output_tokens=2048,
                    runs_dir=runs_dir,
                )
            self.assertTrue(s1["accepted"])

            # Resuming with identical dispatch identity succeeds offline without calling provider
            with patch.object(wf_mod, "call_provider") as m_no_call:
                s2 = rc_mod._dispatch_if_needed(
                    run_name="resume_ok",
                    template_path=tmpl,
                    task=task,
                    provider="openai",
                    model="gpt-4o-mini",
                    effort="none",
                    max_output_tokens=2048,
                    runs_dir=runs_dir,
                )
                self.assertEqual(m_no_call.call_count, 0)
            self.assertTrue(s2["accepted"])

            # Resuming with a different requested model fails closed with identity mismatch
            with self.assertRaisesRegex(RuntimeError, "CAMPAIGN_RESUME_IDENTITY_MISMATCH"):
                rc_mod._dispatch_if_needed(
                    run_name="resume_ok",
                    template_path=tmpl,
                    task=task,
                    provider="openai",
                    model="gpt-6.2-sol",
                    effort="none",
                    max_output_tokens=2048,
                    runs_dir=runs_dir,
                )

            # Recursive replay discovers nested campaigns/<id>/runs/<run_name>
            rec_rep = wf_mod.run_offline_replay_all(tmp_p)
            self.assertEqual(rec_rep["replayed"], 1)
            self.assertTrue(rec_rep["all_verified"])
            with patch.object(wf_mod, "RUNS_DIR", tmp_p):
                self.assertEqual(wf_mod.main(["--replay-all", "--campaign-id", "c1"]), 0)
            self.assertEqual(wf_mod.main(["--replay-all", "--runs-dir", str(runs_dir)]), 0)

            # Tampering raw_output.txt fails campaign resume closed
            (runs_dir / "resume_ok" / "raw_output.txt").write_text("not valid JSON", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, "failed replay verification"):
                rc_mod._dispatch_if_needed(
                    run_name="resume_ok",
                    template_path=tmpl,
                    task=task,
                    provider="openai",
                    model="gpt-4o-mini",
                    effort="none",
                    max_output_tokens=2048,
                    runs_dir=runs_dir,
                )

            # Mutating term_slot fails audit_operad_catalog and makes --static-gates exit 1
            raw_cat = yaml.safe_load((PKG_ROOT / "yaml" / "operad_catalog.yaml").read_text(encoding="utf-8"))
            raw_cat["operations"][0]["term_slot"] = "T4_BoundaryReadout"
            bad_cat_p = tmp_p / "bad_term_cat.yaml"
            bad_cat_p.write_text(yaml.safe_dump(raw_cat, sort_keys=False), encoding="utf-8")
            bad_audit = audit_operad_catalog(bad_cat_p)
            self.assertFalse(bad_audit["all_checks_passed"])
            self.assertTrue(any("term_slot mismatch" in e for e in bad_audit["colour_errors"]))
            rc_bad = wf_mod.main(["--static-gates", "--catalog-path", str(bad_cat_p), "--evidence-dir", str(tmp_p / "ev_bad")])
            self.assertEqual(rc_bad, 1)

            # run_campaign.main halts before waves with exit code 1 if static gates fail
            with (
                patch.object(rc_mod, "RUNS_DIR", tmp_p / "rc_runs"),
                patch.object(rc_mod, "run_static_gates", return_value={"all_static_gates_passed": False, "operad_catalog": {"all_checks_passed": False}, "thymus": {"retired_ids": []}}),
                patch.object(rc_mod, "run_wave1") as m_w1,
            ):
                self.assertEqual(rc_mod.main(["--campaign-id", "blocked", "--wave1"]), 1)
                self.assertEqual(m_w1.call_count, 0)

    def test_reader_e_source_pin_manifest_digests_and_counts(self) -> None:
        """All supplemental Reader E pins in source_pin_manifest.json match on-disk bytes, SHA-256, and counts."""
        import hashlib

        manifest_path = PKG_ROOT.parent / "_encyclopedia_intake" / "source_pin_manifest.json"
        data = load_json_strict(manifest_path)
        entries = data["entries"]
        counts = data["counts"]
        self.assertEqual(counts["intake_paths"], len(entries))
        self.assertEqual(counts["absent"], 0)
        self.assertEqual(counts["pull_request"], 0)
        self.assertEqual(
            counts["pin"],
            sum(1 for e in entries if e.get("located") == "pin"),
        )
        supp = [e for e in entries if e.get("located") == "supplemental_pin"]
        self.assertEqual(counts["supplemental_pin"], len(supp))
        self.assertEqual(
            {e["intake_name"] for e in supp},
            {
                "chatgpt_vs_jeremy_what_is_a_computation.md",
                "classical_computation_definitions.md",
                "deepseek.md",
                "fugu.md",
                "gemini_carbon_high.md",
            },
        )
        pin_sha = data["reader_e_supplemental_pin_commit"]
        for entry in supp:
            self.assertEqual(entry["pin_commit"], pin_sha)
            rel = entry["canonical_path"]
            self.assertTrue(rel.startswith("experiments/z_jhc/"), rel)
            self.assertIn(f"/blob/{pin_sha}/{rel}", entry["blob"])
            p = REPO_ROOT / "experiments/computation/intake/z_jhc" / rel.removeprefix("experiments/z_jhc/")
            self.assertTrue(p.is_file(), f"Missing pinned file {rel}")
            raw = p.read_bytes()
            self.assertEqual(entry["byte_length"], len(raw))
            self.assertEqual(entry["line_count"], len(raw.splitlines()))
            self.assertEqual(entry["sha256"], "sha256:" + hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    unittest.main()
