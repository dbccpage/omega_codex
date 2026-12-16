#!/usr/bin/env python3
"""Offline zero-float preflight gate for PR #524 review remediations & pre-M3 readiness.

Verifies with zero network/API calls and with git-ignored runs/ absent:
  1. Both P1 tabletop schedule exploits (8x cloned first condition on M-ORB-PAD;
     empty schedule rows across M-ORB-PAD, C-RIM-FRESH, and SD-04B) fail closed.
  2. Strict run_chalmers_derivation_swarm.py --mode verify exits 0 on all 3 Wave-1
     swarm receipts (15, 21, 18 = 54 artifacts resolved from wave1_swarm_runs_bundle.tar.gz
     when experiments/ana_000_to_chalmers/runs/ is absent).
  3. m3_unified_carrier_pi_manifest.json passes preflight: all 4 Lean-bearing packets
     allow ChalmersCore, compile downstream snippets referencing Chalmers.Core.EnactedCarrierPi
     through check_lean4_module, target UM-06A (keeping UM-06 CANDIDATE), and replace
     "drop_gr_connection_collapses_tidal_holonomy_to_zero" with connection-erasure non-recovery.
  4. ClosedInterferometerRegge.lean's erased_connection_loses_holonomy_and_detector_readout_recovery
     compiles with at most [propext] (zero Quot.sound, zero Classical.choice, zero sorryAx).
"""

from __future__ import annotations

from dataclasses import replace
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import unittest

SCRIPT_PATH = Path(__file__).resolve()
PYTHON_DIR = SCRIPT_PATH.parent
CHALMERS_ROOT = SCRIPT_PATH.parents[2]
REPO_ROOT = SCRIPT_PATH.parents[4]

if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

import preregistered_tabletop_harness as m5_harness  # noqa: E402
from run_chalmers_derivation_swarm import (  # noqa: E402
    DEFAULT_M3_BUNDLE_RELPATH,
    DEFAULT_M4_BUNDLE_RELPATH,
    DEFAULT_WAVE1_BUNDLE_RELPATH,
    check_lean4_module,
    load_tar_gz_bundle,
    parse_manifest,
)


def _find_lean_bin() -> str:
    elan_lean = Path.home() / ".elan" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    if elan_lean.is_file():
        return str(elan_lean)
    return "lean"


class Review524PreflightTests(unittest.TestCase):
    def test_01_p1_schedule_cloning_and_empty_rows_fail_closed(self) -> None:
        # 1a. M-ORB-PAD: 8 copies of condition 0 rejected under original digest & seals
        # and also rejected under freshly recomputed digest & seals.
        sched_orb = m5_harness.issue_synthetic_schedule("M-ORB-PAD", block_id=101)
        sub_orb = m5_harness._build_clean_submission(sched_orb)
        self.assertTrue(m5_harness.verify_issued_schedule(sched_orb))
        self.assertTrue(m5_harness.dry_run_trial_arm_gate(sched_orb, sub_orb))

        first_cond = sched_orb.orb_pad_cases[0]
        cloned_cases = (first_cond,) * len(sched_orb.rows)
        base_row_0 = m5_harness.canonical_schedule_row_payload(sched_orb.rows[0])
        cloned_rows_list: list[dict[str, object]] = []
        for slot_i in range(len(sched_orb.rows)):
            r_copy = dict(base_row_0)
            r_copy["slot"] = slot_i
            cloned_rows_list.append(r_copy)

        sched_case_only = replace(sched_orb, orb_pad_cases=cloned_cases)
        forged_same_digest = replace(
            sched_orb,
            orb_pad_cases=cloned_cases,
            rows=tuple(cloned_rows_list),
        )
        sub_cloned_orig = replace(sub_orb, orb_pad_trials=cloned_cases)
        self.assertFalse(m5_harness.verify_issued_schedule(sched_case_only))
        self.assertFalse(m5_harness.verify_issued_schedule(forged_same_digest))
        self.assertFalse(
            m5_harness.dry_run_trial_arm_gate(sched_case_only, sub_cloned_orig)
        )
        self.assertFalse(
            m5_harness.dry_run_trial_arm_gate(forged_same_digest, sub_cloned_orig)
        )

        rehashed_cloned = m5_harness.rebuild_schedule_with_recomputed_digest(
            forged_same_digest
        )
        self.assertEqual(
            rehashed_cloned.schedule_digest,
            m5_harness.compute_issued_schedule_digest(rehashed_cloned),
        )
        sub_cloned_rehashed = replace(
            m5_harness._build_clean_submission(rehashed_cloned),
            orb_pad_trials=cloned_cases,
        )
        self.assertFalse(m5_harness.verify_issued_schedule(rehashed_cloned))
        self.assertFalse(
            m5_harness.dry_run_trial_arm_gate(rehashed_cloned, sub_cloned_rehashed)
        )

        # 1b. Empty schedule rows rejected across all 3 arms under both original & recomputed digests.
        for arm, blk_id in (
            ("M-ORB-PAD", 101),
            ("C-RIM-FRESH", 202),
            ("SD-04B", 303),
        ):
            base = m5_harness.issue_synthetic_schedule(arm, block_id=blk_id)
            base_sub = m5_harness._build_clean_submission(base)
            self.assertTrue(m5_harness.dry_run_trial_arm_gate(base, base_sub))

            empty_rows_nonzero = replace(base, rows=())
            empty_rows_nonzero_rehashed = (
                m5_harness.rebuild_schedule_with_recomputed_digest(empty_rows_nonzero)
            )
            self.assertFalse(m5_harness.verify_issued_schedule(empty_rows_nonzero))
            self.assertFalse(
                m5_harness.verify_issued_schedule(empty_rows_nonzero_rehashed)
            )
            self.assertFalse(
                m5_harness.dry_run_trial_arm_gate(empty_rows_nonzero, base_sub)
            )
            self.assertFalse(
                m5_harness.dry_run_trial_arm_gate(empty_rows_nonzero_rehashed, base_sub)
            )

            empty_orig = replace(
                base,
                planned_slots=0,
                orb_pad_cases=(),
                rim_reference_trace=(),
                sd04b_shift_plan=(),
                rows=(),
            )
            empty_rehashed = m5_harness.rebuild_schedule_with_recomputed_digest(
                empty_orig
            )
            empty_block = m5_harness.ScheduledTrialBlock(
                issued_slots=0,
                recorded_slots=0,
                declared_fallbacks=base.declared_fallbacks,
                outcomes=(),
            )
            empty_sub = m5_harness.TrialArmSubmission(
                arm=base.arm,
                declared_protocol=base.protocol_id,
                block_id=base.block_id,
                sealed_slots=(),
                block=empty_block,
                held_out_cells=base_sub.held_out_cells,
                conditioned_cell_trials=base_sub.conditioned_cell_trials,
                orb_pad_trials=() if arm == "M-ORB-PAD" else None,
                rim_submitted_den=0,
                rim_word_rows=() if arm == "C-RIM-FRESH" else None,
                sd04b_replay_rows=() if arm == "SD-04B" else None,
                live_trials_claimed=0,
            )
            self.assertFalse(m5_harness.verify_issued_schedule(empty_orig))
            self.assertFalse(m5_harness.verify_issued_schedule(empty_rehashed))
            self.assertFalse(m5_harness.dry_run_trial_arm_gate(empty_orig, empty_sub))
            self.assertFalse(
                m5_harness.dry_run_trial_arm_gate(empty_rehashed, empty_sub)
            )

    def test_02_wave1_swarm_verify_cli_resolves_bundle_without_runs_dir(self) -> None:
        bundle_path = REPO_ROOT / DEFAULT_WAVE1_BUNDLE_RELPATH
        self.assertTrue(bundle_path.is_file())
        members = load_tar_gz_bundle(bundle_path)
        self.assertEqual(len(members), 54)
        for rel, raw in members.items():
            self.assertNotIn(b"\r", raw, f"CR byte in bundle member {rel}")

        m3_bundle_path = REPO_ROOT / DEFAULT_M3_BUNDLE_RELPATH
        self.assertTrue(m3_bundle_path.is_file())
        m3_members = load_tar_gz_bundle(m3_bundle_path)
        self.assertEqual(len(m3_members), 21)
        for rel, raw in m3_members.items():
            self.assertNotIn(b"\r", raw, f"CR byte in M3 bundle member {rel}")
        combined_members = {**members, **m3_members}

        expected_bundles = (
            ("experiments/ana_000_to_chalmers/evidence/m1b_twolook_junction_swarm_receipt.json", 15, DEFAULT_WAVE1_BUNDLE_RELPATH),
            ("experiments/ana_000_to_chalmers/evidence/m2_sr_gr_holonomy_swarm_receipt.json", 21, DEFAULT_WAVE1_BUNDLE_RELPATH),
            ("experiments/ana_000_to_chalmers/evidence/m5_tabletop_seal_harness_swarm_receipt.json", 18, DEFAULT_WAVE1_BUNDLE_RELPATH),
            ("experiments/ana_000_to_chalmers/evidence/m3_unified_carrier_pi_swarm_receipt.json", 21, DEFAULT_M3_BUNDLE_RELPATH),
        )
        swarm_cli = str(PYTHON_DIR / "run_chalmers_derivation_swarm.py")
        for rcpt_rel, expected_n, b_rel in expected_bundles:
            rcpt_obj = json.loads((REPO_ROOT / rcpt_rel).read_text(encoding="utf-8"))
            rels = {
                att[k]
                for pkt in rcpt_obj["packets"]
                for att in pkt["attempts"]
                for k in ("prompt_relpath", "raw_output_relpath", "response_relpath")
            }
            self.assertEqual(len(rels), expected_n)
            self.assertTrue(rels.issubset(combined_members.keys()))

            proc = subprocess.run(
                [sys.executable, swarm_cli, "--mode", "verify", "--receipt", rcpt_rel, "--bundle", b_rel],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=60,
                check=False,
            )
            self.assertEqual(
                proc.returncode,
                0,
                f"--mode verify failed on {rcpt_rel}:\n{proc.stdout}\n{proc.stderr}",
            )
            self.assertIn("COMPLETED verification", proc.stdout)

    def test_03_m3_manifest_chalmers_core_preflight_and_um06a_split(self) -> None:
        manifest_path = CHALMERS_ROOT / "manifests" / "m3_unified_carrier_pi_manifest.json"
        raw_bytes = manifest_path.read_bytes()
        self.assertNotIn(b"\r", raw_bytes)
        campaign, specs = parse_manifest(manifest_path)
        self.assertEqual(campaign, "m3_unified_carrier_pi")
        self.assertEqual(len(specs), 5)

        lean_specs = [s for s in specs if s.require_lean_check]
        self.assertEqual(len(lean_specs), 4)
        self.assertEqual(specs[0].reasoning_effort, "high")
        self.assertEqual(specs[4].model, "gpt-5.4-mini")
        self.assertIn("UM-06A", specs[4].prompt)
        self.assertIn("CANDIDATE", specs[4].prompt)

        for sp in lean_specs:
            self.assertEqual(sp.allowed_imports, ("Init", "ChalmersCore"))
            self.assertIn("UM-06A", sp.prompt)
            self.assertIn("Chalmers.Core.EnactedCarrierPi", sp.prompt)
            self.assertIn("DO NOT redefine EnactedCarrierPi", sp.instructions)

        pkt03 = specs[2]
        self.assertEqual(pkt03.packet_id, "03_n2_terms_drop_obstructions_fugu_max")
        self.assertNotIn(
            "drop_gr_connection_collapses_tidal_holonomy_to_zero", pkt03.prompt
        )
        self.assertIn(
            "erase_gr_connection_loses_holonomy_and_readout_recovery", pkt03.prompt
        )
        self.assertIn("SD-08D", pkt03.prompt)

        # Verify ledger records both UM-06 (upgraded in M4) and UM-06A as LEAN4_CHECKED
        ledger_txt = (CHALMERS_ROOT / "paper_claim_ledger.md").read_text(encoding="utf-8")
        self.assertRegex(
            ledger_txt,
            r"(?m)^\|\s*UM-06\s+<a id=\"um-06\"></a>\s*\|.*\|\s*LEAN4_CHECKED\s*\|",
        )
        self.assertRegex(
            ledger_txt,
            r"(?m)^\|\s*UM-06A\s+<a id=\"um-06a\"></a>\s*\|.*\|\s*LEAN4_CHECKED\s*\|",
        )

        # Compile test snippet importing Init + ChalmersCore once (all 4 packets share allowed_imports)
        lean_bin = _find_lean_bin()
        probe_src = "\n".join(
            [
                "import Init",
                "import ChalmersCore",
                "",
                "open Chalmers.Core",
                "",
                "theorem m3_preflight_carrier_probe (t : PiShadowTerms) (pi : EnactedCarrierPi) :",
                "    eraseCarrierConnection piStarFlat = eraseCarrierConnection piStarTidal ∧",
                "    projectQM t (pi.mindLocalStep false .selfAudit) = projectQM t pi := by",
                "  exact ⟨rfl, rfl⟩",
            ]
        )
        ok, census, diag = check_lean4_module(
            lean_source=probe_src,
            theorem_names=("m3_preflight_carrier_probe",),
            allowed_imports=("Init", "ChalmersCore"),
            lean_bin=lean_bin,
            lean_path_env=None,
        )
        self.assertTrue(ok, f"Preflight Lean compile failed: {diag}")
        self.assertTrue(set(census["m3_preflight_carrier_probe"]).issubset({"propext"}))

    def test_04_m2_erased_connection_theorem_uses_at_most_propext(self) -> None:
        m2_lean = CHALMERS_ROOT / "lean4" / "ClosedInterferometerRegge.lean"
        src = m2_lean.read_text(encoding="utf-8")
        self.assertIn("theorem erased_connection_loses_holonomy_and_detector_readout_recovery", src)
        imports = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", src, flags=re.M)
        self.assertEqual(imports, ["Init"])

        lean_bin = _find_lean_bin()
        env = dict(os.environ)
        proc = subprocess.run(
            [lean_bin, str(m2_lean)],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=120,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        target = (
            "Chalmers.ClosedInterferometerRegge."
            "erased_connection_loses_holonomy_and_detector_readout_recovery"
        )
        parsed_axioms: dict[str, list[str]] = {}
        joined_stdout = re.sub(r",\r?\n\s+", ", ", proc.stdout)
        for line in joined_stdout.splitlines():
            s = line.strip()
            m_none = re.fullmatch(r"'([^']+)' does not depend on any axioms", s)
            if m_none:
                parsed_axioms[m_none.group(1)] = []
                continue
            m = re.fullmatch(r"'([^']+)'\s+depends on axioms:\s+\[([^\]]*)\]", s)
            if m:
                parsed_axioms[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
        self.assertIn(target, parsed_axioms, f"Missing #print axioms line for {target}")
        self.assertGreaterEqual(len(parsed_axioms), 16)
        for thm_name, axs in parsed_axioms.items():
            self.assertTrue(
                set(axs).issubset({"propext", "Quot.sound"}),
                f"Disallowed axioms on {thm_name}: {axs}",
            )
        self.assertTrue(
            set(parsed_axioms[target]).issubset({"propext"}),
            f"Expected at most [propext] on {target}, got {parsed_axioms[target]}",
        )

    def test_05_m4_manifest_bundle_and_open_bridge_guards(self) -> None:
        manifest_path = CHALMERS_ROOT / "manifests" / "m4_dark_copy_fork_manifest.json"
        raw_bytes = manifest_path.read_bytes()
        self.assertNotIn(b"\r", raw_bytes)
        raw_text = raw_bytes.decode("utf-8")

        hygiene_pats = (
            r"\bproves\b",
            r"\bprove\b",
            r"\bproved\b",
            r"\bproving\b",
            r"\bguarantees\b",
            r"\bmathematically\s+verifies\b",
            r"\bfundamentally\b",
            r"\btrue\s+intelligence\b",
            r"\bimpossible\b",
            r"\buniversal\b",
            r"\bflawless\b",
            r"\bperfectly\b",
            r"\bclearly\b",
            r"\bobviously\b",
            r"\bsimply\b",
            r"\bmerely\b",
            r"\bweaponized\b",
            r"\badmission\b",
            r"\badmissions\b",
            r"\bpresupposition\b",
            r"\bpresuppositions\b",
            r"\bknown\s+condition\b",
            r"\bfirst\s+principles\b",
            r"\btranscendental\b",
        )
        for pat in hygiene_pats:
            self.assertIsNone(
                re.search(pat, raw_text, flags=re.IGNORECASE),
                f"Forbidden hygiene/Terms pattern {pat!r} matched in m4_dark_copy_fork_manifest.json",
            )

        campaign, specs = parse_manifest(manifest_path)
        self.assertEqual(campaign, "m4_dark_copy_fork")
        self.assertEqual(len(specs), 5)

        lean_specs = [s for s in specs if s.require_lean_check]
        self.assertEqual(len(lean_specs), 4)
        self.assertEqual(specs[0].reasoning_effort, "high")
        self.assertEqual(specs[2].reasoning_effort, "high")
        self.assertEqual(specs[4].model, "gpt-5.4-mini")
        self.assertEqual(specs[4].reasoning_effort, "low")
        for sp in lean_specs:
            self.assertEqual(sp.allowed_imports, ("Init", "ChalmersCore"))
            self.assertIn("ChalmersCore", sp.instructions)

        lean_bin = _find_lean_bin()
        probe_src = "\n".join(
            [
                "import Init",
                "import ChalmersCore",
                "",
                "open Chalmers.Core",
                "",
                "theorem m4_preflight_core_probe :",
                "    ¬ FactorsThrough piEncounterTermsObstruction.localProj piEncounterTermsObstruction.globalTarget ∧",
                "    (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent = true ∧",
                "    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).enactedStalkPresent = false := by",
                "  exact ⟨core_qualia_stalk_schema_and_encounter_terms.2.1,",
                "    core_qualia_stalk_schema_and_encounter_terms.2.2.1,",
                "    core_qualia_stalk_schema_and_encounter_terms.2.2.2⟩",
            ]
        )
        ok, census, diag = check_lean4_module(
            lean_source=probe_src,
            theorem_names=("m4_preflight_core_probe",),
            allowed_imports=("Init", "ChalmersCore"),
            lean_bin=lean_bin,
            lean_path_env=None,
        )
        self.assertTrue(ok, f"M4 preflight Lean compile failed: {diag}")
        self.assertTrue(set(census["m4_preflight_core_probe"]).issubset({"propext"}))

        m4_bundle_path = REPO_ROOT / DEFAULT_M4_BUNDLE_RELPATH
        self.assertTrue(m4_bundle_path.is_file())
        m4_members = load_tar_gz_bundle(m4_bundle_path)
        self.assertEqual(len(m4_members), 21)
        for rel, raw in m4_members.items():
            self.assertNotIn(b"\r", raw, f"CR byte in M4 bundle member {rel}")

        all_bundle_members = {
            **load_tar_gz_bundle(REPO_ROOT / DEFAULT_WAVE1_BUNDLE_RELPATH),
            **load_tar_gz_bundle(REPO_ROOT / DEFAULT_M3_BUNDLE_RELPATH),
            **m4_members,
        }
        swarm_cli = str(PYTHON_DIR / "run_chalmers_derivation_swarm.py")
        all_receipts = (
            ("experiments/ana_000_to_chalmers/evidence/m1b_twolook_junction_swarm_receipt.json", 15, DEFAULT_WAVE1_BUNDLE_RELPATH),
            ("experiments/ana_000_to_chalmers/evidence/m2_sr_gr_holonomy_swarm_receipt.json", 21, DEFAULT_WAVE1_BUNDLE_RELPATH),
            ("experiments/ana_000_to_chalmers/evidence/m5_tabletop_seal_harness_swarm_receipt.json", 18, DEFAULT_WAVE1_BUNDLE_RELPATH),
            ("experiments/ana_000_to_chalmers/evidence/m3_unified_carrier_pi_swarm_receipt.json", 21, DEFAULT_M3_BUNDLE_RELPATH),
            ("experiments/ana_000_to_chalmers/evidence/m4_dark_copy_fork_swarm_receipt.json", 21, DEFAULT_M4_BUNDLE_RELPATH),
        )
        for rcpt_rel, expected_n, b_rel in all_receipts:
            rcpt_obj = json.loads((REPO_ROOT / rcpt_rel).read_text(encoding="utf-8"))
            rels = {
                att[k]
                for pkt in rcpt_obj["packets"]
                for att in pkt["attempts"]
                for k in ("prompt_relpath", "raw_output_relpath", "response_relpath")
            }
            self.assertEqual(len(rels), expected_n)
            self.assertTrue(rels.issubset(all_bundle_members.keys()))
            proc = subprocess.run(
                [sys.executable, swarm_cli, "--mode", "verify", "--receipt", rcpt_rel, "--bundle", b_rel],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=60,
                check=False,
            )
            self.assertEqual(
                proc.returncode,
                0,
                f"5/5 --mode verify failed on {rcpt_rel}:\n{proc.stdout}\n{proc.stderr}",
            )
            self.assertIn("COMPLETED verification", proc.stdout)

        ledger_txt = (CHALMERS_ROOT / "paper_claim_ledger.md").read_text(encoding="utf-8")
        for cid, aid, status in (
            ("CH-12", "ch-12", "LEAN4_CHECKED"),
            ("UM-09", "um-09", "LEAN4_CHECKED"),
            ("UM-06", "um-06", "LEAN4_CHECKED"),
            ("UM-06A", "um-06a", "LEAN4_CHECKED"),
            ("CH-11", "ch-11", "OPEN_BRIDGE"),
            ("UM-07", "um-07", "OPEN_BRIDGE"),
            ("SD-08A", "sd-08a", "OPEN_BRIDGE"),
            ("SD-08C", "sd-08c", "OPEN_BRIDGE"),
            ("SD-08D", "sd-08d", "OPEN_BRIDGE"),
            ("CH-01", "ch-01", "EMPIRICAL_HYPOTHESIS"),
            ("QP-03", "qp-03", "EMPIRICAL_HYPOTHESIS"),
            ("SD-04B", "sd-04b", "EMPIRICAL_HYPOTHESIS"),
            ("GR-08", "gr-08", "EMPIRICAL_HYPOTHESIS"),
        ):
            self.assertRegex(
                ledger_txt,
                rf'(?m)^\|\s*{cid}\s+<a id="{aid}"></a>\s*\|.*\|\s*{status}\s*\|',
            )


if __name__ == "__main__":
    raise SystemExit(unittest.main())
