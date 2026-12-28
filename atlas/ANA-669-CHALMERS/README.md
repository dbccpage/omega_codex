# Chalmers Consolidation — Unified Experiment, Four-Pillar Synthesis, and Preserved Sources

**AuthorityEffect:** None.

## Experimental Scope and Mainline Promotion Status

Per [`../README.md`](../README.md), `experiments/ana_000_to_chalmers/` is an **experimental research package** and active owner of the finite Chalmers capstone specification: nothing inside counts as a promoted mainline result until promoted slice by slice into `dag/derivation_dag.json`, `lean4/`, or `code/rust/` with a committed receipt. Active capstone acceptance criteria, missing adapters, and claim/term mappings live in [`docs/capstone_contract.md`][doc-capstone] and [`capstone_manifest.json`](capstone_manifest.json), while [`Chalmers_ToE_Survival_and_GR_Salvage_Synthesis.md`](reviews/Chalmers_ToE_Survival_and_GR_Salvage_Synthesis.md) is retained as a dated derivation and triage record.

- **Landed in mainline (`DER-*`):** Legwise calibration (`DER-16570`, [`EncounterClocks.lean`](../../lean4/Reasoning/EncounterClocks.lean)), sealed testimony (`DER-16571`, [`EncounterTestimony.lean`](../../lean4/Reasoning/EncounterTestimony.lean)), timelike junction (`DER-16573`, [`ValidTimelikeJunction.lean`](../../lean4/WitnessedDifference/ValidTimelikeJunction.lean)), metric-induced `SO(4, Q)` Regge holonomy (`DER-16574`, [`MetricInducedReggeHolonomy.lean`](../../lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean)), enacted-carrier bridge (`DER-16575`, [`ChalmersCoreBridge.lean`](../../lean4/WitnessedDifference/ChalmersCoreBridge.lean)), `C_5` / `CH-07` cocycle bridge (`DER-16576`, [`CechToHolonomyBridge.lean`](../../lean4/WitnessedDifference/CechToHolonomyBridge.lean)), dyadic handover (`DER-16577`, [`DyadicEncounterHandover.lean`](../../lean4/WitnessedDifference/DyadicEncounterHandover.lean)), Regge renormalization gate (`DER-16578`, [`ReggeRenormalizationGate.lean`](../../lean4/WitnessedDifference/ReggeRenormalizationGate.lean)), and shared 1+3 simplicial Lorentzian spinor (`DER-16579`, [`JointLorentzianCausalSpinor.lean`](../../lean4/WitnessedDifference/JointLorentzianCausalSpinor.lean)), alongside reused core nodes (`DER-01`, `DER-200`, `DER-333`, `DER-13002..13004`, `DER-14502`, `DER-15009` [`FiniteCorrespondenceGate.lean`](../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean), `DER-15020..15022`, `DER-15050`) and mainline Rust suites under [`code/rust/checks/`](code/rust/README.md).
- **Experimental here:** [`paper.md`][paper], [`paper_claim_ledger.md`][ledger], [`paper_change_log.md`][changelog], [`docs/capstone_contract.md`][doc-capstone], [`capstone_manifest.json`](capstone_manifest.json), [`ChalmersCore.lean`][lean-core], `16` AST zero-float Python verifiers (including [`verify_capstone_recertification.py`](code/python/verify_capstone_recertification.py)), swarm bundles (`wave1`, `m3`, `m4`), and standalone Lean `4.33.0` modules under [`lean4/`][lean-readme].

---

## Package Entry Table

| To inspect | Start here |
| --- | --- |
| **Capstone contract, manifest & recertification** | [`docs/capstone_contract.md`][doc-capstone] · [`capstone_manifest.json`](capstone_manifest.json) · [`verify_capstone_recertification.py`](code/python/verify_capstone_recertification.py) · [`capstone_recertification_receipt.json`](evidence/capstone_recertification_receipt.json) · [`Chalmers_ToE_Survival_and_GR_Salvage_Synthesis.md`](reviews/Chalmers_ToE_Survival_and_GR_Salvage_Synthesis.md) |
| **GR crossover and S4b** | [Manuscript synthesis](paper.md#66-conformal-crossover-and-metric-derived-readout) · [Crossover claim](docs/conformal_crossover_claim.md) · [S4b claim](docs/s4b_coupled_capstone_claim.md) · [S4b replay](docs/s4b_coupled_capstone.md#replay) |
| **Manuscript, `62`-row ledger & history** | [`paper.md`][paper] · [`paper_claim_ledger.md`][ledger] · [`paper_change_log.md`][changelog] |
| **Main `M-ORB-PAD` & companion arms** | [`unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) · [`unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py) · [`unified_ghz_bell_probe_receipt.json`](evidence/unified_ghz_bell_probe_receipt.json) |
| **Four-pillar synthesis (`M_refl`, Qualia, `N2`)** | [`ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) · [`self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) · [`self_awareness_revision_audit_receipt.json`](evidence/self_awareness_revision_audit_receipt.json) |
| **Sustained Difference (`PI-01..06`, `SD-01..08D`)** | [`sustained_witnessed_difference_program.md`][doc-sd] · [`sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) · [`sustained_difference_calculus_receipt.json`](evidence/sustained_difference_calculus_receipt.json) · [`enacted_process_presentation_audit.yaml`](packets/enacted_process_presentation_audit.yaml) |
| **Prop. 2 boundary (`CH-11`, `UM-07`, `SD-08A`)** | [`prop2_dark_copy_resolution.md`](docs/prop2_dark_copy_resolution.md) · [`prop2_dark_copy_audit.py`](code/python/prop2_dark_copy_audit.py) · [`run_prop2_dark_copy_swarm.py`](code/python/run_prop2_dark_copy_swarm.py) · [`prop2_dark_copy_audit_receipt.json`](evidence/prop2_dark_copy_audit_receipt.json) · [`prop2_dark_copy_swarm_receipt.json`](evidence/prop2_dark_copy_swarm_receipt.json) |
| **`M1b` Continuing correction (`UM-02`, `SD-07`; `#523`)** | [`continuing_correction_and_junction.md`](docs/continuing_correction_and_junction.md) · [`ContinuingCorrectionJunction.lean`](lean4/ContinuingCorrectionJunction.lean) · [`continuing_correction_audit.py`](code/python/continuing_correction_audit.py) · [`continuing_correction_audit_receipt.json`](evidence/continuing_correction_audit_receipt.json) · [`m1b_twolook_junction_swarm_receipt.json`](evidence/m1b_twolook_junction_swarm_receipt.json) |
| **`M2` Closed-loop holonomy & Regge (`SD-06B`, `SD-08B`; `#522`)** | [`closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md) · [`ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) · [`closed_interferometer_regge_audit.py`](code/python/closed_interferometer_regge_audit.py) · [`closed_interferometer_regge_receipt.json`](evidence/closed_interferometer_regge_receipt.json) · [`m2_sr_gr_holonomy_swarm_receipt.json`](evidence/m2_sr_gr_holonomy_swarm_receipt.json) |
| **`M5-Harness` Tabletop custody (`0` live trials; `#521`)** | [`preregistered_tabletop_execution_guide.md`](docs/preregistered_tabletop_execution_guide.md) · [`PreregisteredTabletopSeal.lean`](lean4/PreregisteredTabletopSeal.lean) · [`preregistered_tabletop_harness.py`](code/python/preregistered_tabletop_harness.py) · [`preregistered_tabletop_harness_receipt.json`](evidence/preregistered_tabletop_harness_receipt.json) · [`m5_tabletop_seal_harness_swarm_receipt.json`](evidence/m5_tabletop_seal_harness_swarm_receipt.json) |
| **`CS-01` Second-end erasure (`OWE-51` open)** | [`witnessed_second_end_computation_shadow.md`](docs/witnessed_second_end_computation_shadow.md) · [`WitnessedSecondEndErasure.lean`](lean4/WitnessedSecondEndErasure.lean) · [`witnessed_second_end_audit.py`](code/python/witnessed_second_end_audit.py) · [`witnessed_second_end_audit_receipt.json`](evidence/witnessed_second_end_audit_receipt.json) |
| **`M3` Unified carrier `EnactedCarrierPi` (`UM-06A`)** | [`many_shadows_one_primitive_model.md`](docs/many_shadows_one_primitive_model.md) · [`ManyShadowsUnifiedCarrier.lean`](lean4/ManyShadowsUnifiedCarrier.lean) · [`many_shadows_unified_carrier.py`](code/python/many_shadows_unified_carrier.py) · [`many_shadows_unified_carrier_receipt.json`](evidence/many_shadows_unified_carrier_receipt.json) · [`m3_unified_carrier_pi_swarm_receipt.json`](evidence/m3_unified_carrier_pi_swarm_receipt.json) · [`m3_swarm_runs_bundle.tar.gz`](evidence/m3_swarm_runs_bundle.tar.gz) |
| **`M4` Qualia 3-way verdict (`CH-12`, `UM-09`, `UM-06`)** | [`qualia_three_way_verdict.md`](docs/qualia_three_way_verdict.md) · [`QualiaThreeWayVerdict.lean`](lean4/QualiaThreeWayVerdict.lean) · [`qualia_three_way_verdict_audit.py`](code/python/qualia_three_way_verdict_audit.py) · [`qualia_three_way_verdict_receipt.json`](evidence/qualia_three_way_verdict_receipt.json) · [`m4_dark_copy_fork_swarm_receipt.json`](evidence/m4_dark_copy_fork_swarm_receipt.json) · [`m4_swarm_runs_bundle.tar.gz`](evidence/m4_swarm_runs_bundle.tar.gz) |
| **Plan, `ChalmersCore`, `5` Paths & `#524`** | [`monograph_completion_plan.md`](docs/monograph_completion_plan.md) · [`five_omega_codex_unification_paths.md`](docs/five_omega_codex_unification_paths.md) · [`ChalmersCore.lean`][lean-core] · [`test_review_524_preflight.py`](code/python/test_review_524_preflight.py) · [`wave1_swarm_runs_bundle.tar.gz`](evidence/wave1_swarm_runs_bundle.tar.gz) · [`run_chalmers_derivation_swarm.py`](code/python/run_chalmers_derivation_swarm.py) · [`promote_verified_swarm_packets.py`](code/python/promote_verified_swarm_packets.py) · `manifests/m{1b,2,3,4,5}_*.json` |
| **Standalone Lean `4.33.0` (`308` thms / `13` files)** | [`lean4/README.md`][lean-readme] · [`unified_lean4_receipt.json`][rcpt-lean] · [`FiniteProjection.lean`](sources/qm_path_integral_projection/lean4/FiniteProjection.lean) |
| **Rust controls, antibodies (`68`) & PFP packets** | [`code/rust/README.md`](code/rust/README.md) · [`reunion/rust/README.md`](sources/gerunds_reunion_astra/code/rust/tests/README.md) · [`antibody_catalog.md`](docs/antibody_catalog.md) · [`reviews/README.md`](reviews/README.md) · [`chalmers_stalk_adversary.yaml`](packets/chalmers_stalk_adversary.yaml) · [`ultimate_mystery_four_pillar_audit.yaml`](packets/ultimate_mystery_four_pillar_audit.yaml) · [`prop2_dark_copy_escapes.yaml`](packets/prop2_dark_copy_escapes.yaml) · [`prop2_dark_copy_adversary.yaml`](packets/prop2_dark_copy_adversary.yaml) |
| **Preserved v1, Reunion & action-phase sources** | [`verify_paper.py`](code/python/verify_paper.py) · [`correction_carriers.py`](code/python/correction_carriers.py) · [`classical_control.py`](code/python/classical_control.py) · [`correction_carriers.md`](docs/correction_carriers.md) · [`Chalmers_condensed.md`](docs/Chalmers_condensed.md) · [`paper_v1.md`](sources/chalmers_v1/paper_v1.md) · [`reunion/README.md`](sources/gerunds_reunion_astra/README.md) · [`qm_path_integral_projection/paper.md`][src-pi] · [`task2_answer.md`](sources/qualia_qm_gr_probe/task2_answer.md) · [`dossier_v2.md`](sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md) |
| **Integrated source: ANA000000004 / experiments/010 (Δ₀, true H¹/CF, Φ_dyn)** | [`exp010_integration_crosswalk.md`](docs/exp010_integration_crosswalk.md) · [`sources/007_ana000000004_hard_problem/paper.md`](sources/007_ana000000004_hard_problem/paper.md) · [`paper_claim_ledger.md`](sources/007_ana000000004_hard_problem/paper_claim_ledger.md) (`HC-01..35`, outside the canonical `62`-row register) |
| **Offline package gate & master receipt** | [`check_unified_package.py`](code/python/check_unified_package.py) · [`unified_package_receipt.json`][rcpt-pkg] |

**Relocated Archival Link Adapter ([`sources/qm_path_integral_projection/paper.md`][src-pi]):** Kept byte-identical to `cb6c5f298`; its two pre-relocation links map to [`projection_obstruction.md`](../../atlas/archive/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md) (line 46) and [`paper.md`][paper] (line 62; see [`sustained_witnessed_difference_program.md`][doc-sd] §2.2).

---

## Post-`M4` Scope Boundary

Following Wave-2 Slices `M3` (`UM-06A`) and `M4` (`CH-12`, `UM-09`, `UM-06`) plus Wave-3A/3B soundness hardenings (`SurvivesNTBijection` non-null symmetry, `projectGR` `bareShadowTerms` zero-leak, `ValidTimelikePi` / `valid_timelike_sr_factors` scope on `srWitnessB`, `SchwarzschildStaticHoldSpec` nonzero denominators, `SD-04B` schedule binding, and the 5-row `N2` anti-collapse matrix), both [`UM-06A`](paper_claim_ledger.md#um-06a) and [`UM-06`](paper_claim_ledger.md#um-06) hold as `LEAN4_CHECKED` on declared external `Terms` (`Chalmers.Core.EnactedCarrierPi` and `FirstPersonEncounterTerms` 3-boolean external flag structure, where `srWitnessB` tests stored-field algebra at `validTimelike = false`). Metaphysical selection among Forks A, B, C and constitutive/continuum/transport bridges ([`CH-11`](paper_claim_ledger.md#ch-11), [`UM-07`](paper_claim_ledger.md#um-07), [`SD-08A`](paper_claim_ledger.md#sd-08a), [`SD-08C`](paper_claim_ledger.md#sd-08c), [`SD-08D`](paper_claim_ledger.md#sd-08d)) stay `OPEN_BRIDGE`; prospective protocols (`CH-01`, `QP-03`, `SD-04B`, `GR-08`, `0` live trials) stay `EMPIRICAL_HYPOTHESIS`.

---

## Offline Reproduction Commands

Run from the repository root with Python `3.12` and standalone Lean `4.33.0` on `PATH` (zero network calls; `runs/` absent; direct `lean` invocation, never `lake build`):

```powershell
# 1. Master offline gate (Git blobs + swarm bundles + 20 Python suites + 13 Lean modules)
py -3.12 experiments/ana_000_to_chalmers/code/python/check_unified_package.py --verify-history

# 2. Verify all 5 swarm receipts (m1b, m2, m5, m3, m4) from tracked tar.gz bundles
foreach ($r in @("m1b_twolook_junction","m2_sr_gr_holonomy","m5_tabletop_seal_harness","m3_unified_carrier_pi","m4_dark_copy_fork")) {
  py -3.12 experiments/ana_000_to_chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt "experiments/ana_000_to_chalmers/evidence/${r}_swarm_receipt.json"
}

# 3. Exact zero-float Python verifiers & preserved suites (also executed by check_unified_package.py)
foreach ($s in @("unified_ghz_bell_probe","self_awareness_revision_audit","sustained_difference_calculus","prop2_dark_copy_audit","continuing_correction_audit","closed_interferometer_regge_audit","preregistered_tabletop_harness","witnessed_second_end_audit","many_shadows_unified_carrier","qualia_three_way_verdict_audit","test_review_524_preflight","verify_paper")) {
  py -3.12 "experiments/ana_000_to_chalmers/code/python/${s}.py" -v
}
py -3.12 experiments/ana_000_to_chalmers/code/python/run_prop2_dark_copy_swarm.py --verify-receipt
py -3.12 experiments/ana_000_to_chalmers/sources/gerunds_reunion_astra/tools/check_paper.py --verify-history
py -3.12 -m unittest discover -s experiments/ana_000_to_chalmers/sources/qm_path_integral_projection/code/tests -v

# 4. Direct standalone Lean 4.33.0 checks (full module list in lean4/README.md; do NOT run lake build)
foreach ($m in @("ChalmersCore","UnifiedPullbackObstruction","GhzBellSeparation","ReflectiveRevisionBoundary","EnactedProcessCalculus","Prop2DarkCopyResolution","ContinuingCorrectionJunction","ClosedInterferometerRegge","PreregisteredTabletopSeal")) {
  lean "experiments/ana_000_to_chalmers/lean4/${m}.lean"
}
foreach ($c in @("WitnessedSecondEndErasure","ManyShadowsUnifiedCarrier","QualiaThreeWayVerdict")) {
  py -3.12 experiments/ana_000_to_chalmers/code/python/check_unified_package.py --lean-module "experiments/ana_000_to_chalmers/lean4/${c}.lean"
}
lean experiments/ana_000_to_chalmers/sources/qm_path_integral_projection/lean4/FiniteProjection.lean

# 5. Live structural checks. Do not mint a PASS from the 2026-11-29 receipt.
py -3.12 experiments/ana_000_to_chalmers/code/python/verify_capstone_recertification.py --self-test
py -3.12 experiments/ana_000_to_chalmers/code/python/verify_capstone_recertification.py
```

## Historical receipt custody

`evidence/capstone_recertification_receipt.json` records `PASS` for the package path `experiments/chalmers/` at pinned revision `e62b834471eaa85453fb23fa0e4a9fc5ec48e070`, generated `2026-11-29T01:37:29Z`. The package now lives at `experiments/ana_000_to_chalmers/`. That file is a historical baseline. It is not current verification. The default verifier prints `CAPSTONE_LIVE_CHECKS` and does not rewrite the receipt. `--write-receipt` refuses to mint a new `PASS`.

```

---

## Four-Point Claim Hygiene Summary

1. **What this package supports:** An offline-verifiable consolidation of [`paper.md`][paper], Reunion (`DER-16570`/`16571`), Qualia–QM–GR dossier, `qm_path_integral_projection` (`7` files at `cb6c5f298`), Sustained Witnessed Difference, Prop. 2 resolution, `Join1` (`M1b`, `M2`, `M5-Harness`, `ChalmersCore.lean`, `CS-01`), `M3` (`UM-06A`), `M4` (`CH-12`, `UM-09`, `UM-06`), Wave-3A/3B soundness synthesis, and the capstone recertification (`docs/capstone_contract.md`, `capstone_manifest.json`), backed by `20` Python suites (`16` AST zero-float verifiers, `81` Core parity decls), `308` standalone Lean `4.33.0` theorems (`302` in `{propext, Quot.sound}` + `6` preserved in `FiniteProjection.lean`), `68` antibodies, and `62` atomic rows (`5` `REUSED`, `30` `LEAN4_CHECKED`, `16` `EXACT_PY_CHECKED`, `2` `BENCHMARK`, `4` `EMPIRICAL_HYPOTHESIS`, `5` `OPEN_BRIDGE`; `0` `CANDIDATE`).
2. **What this package does not support:** `0` live human or spaceflight trials (anchored live schedule issuance stays open); `OWE-51`, Fork A/B/C metaphysical choice, shared-complex backreaction (`OWE-10710`, `OWE-10711`), and constitutive/continuum/transport bridges (`CH-11`, `UM-07`, `SD-08A/C/D`, `OWE-10704/10706`, `OWE-11005`) stay open; `UM-06` and `UM-02` stay scoped to external `FirstPersonEncounterTerms` / `LocalGlobalObstructionSchema` and the `3`-policy family; and end-to-end finite capstone integration remains `UNRESOLVED` while promoted mainline nodes (`DER-16570`, `DER-16571`, `DER-16573`–`DER-16579`) remain indexed separately from the standalone `experiments/ana_000_to_chalmers/` `unified_package_receipt.json`.
3. **The narrowest defensible claim:** All tracked files, digests, links, anchors, lexicon guards, `16/16` zero-float AST checks, `81/81` `ChalmersCore` parity declarations, bundled swarm artifacts (`96` files), `20/20` Python suites, historical blobs (`c609ca44...`, `cb6c5f298...`), `308` Lean `4.33.0` theorems, and `F02`/`F03` recertification controls verify offline with `runs/` absent The 2026-11-29 `--verify-history` receipt is not current verification of the relocated package. The live structural command is `verify_capstone_recertification.py --self-test`, and the default mode reports `UNRESOLVED`.
4. **The next test needed:** Replay `check_unified_package.py --verify-history` and `verify_capstone_recertification.py --self-test --verify-receipt`, then execute redesigned Slice 4 (`S4b` in `docs/capstone_contract.md`: test whether the `DER-16579` shared 1+3 Lorentzian complex supports a nontrivial, branch-valid Regge-plus-matter variation changing the quantum readout under `OWE-10710` and `OWE-10711`).

[paper]: paper.md
[ledger]: paper_claim_ledger.md
[changelog]: paper_change_log.md
[doc-capstone]: docs/capstone_contract.md
[doc-sd]: docs/sustained_witnessed_difference_program.md
[lean-readme]: lean4/README.md
[lean-core]: lean4/ChalmersCore.lean
[rcpt-lean]: evidence/unified_lean4_receipt.json
[rcpt-pkg]: evidence/unified_package_receipt.json
[src-pi]: sources/qm_path_integral_projection/paper.md
