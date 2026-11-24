# Chalmers Consolidation — Unified Experiment, Four-Pillar Synthesis, and Preserved Sources

**AuthorityEffect:** None.

## Experimental Scope and Mainline Promotion Status

Per [`../README.md`](../README.md), `experiments/chalmers/` is an **experimental research package**: nothing inside `experiments/` counts as a promoted repository result until promoted slice by slice into `dag/derivation_dag.json`, `lean4/`, or `code/rust/` with its committed receipt.

- **Already landed in mainline Omega Codex:** The legwise passage-clock calibration (`DER-16570`, [`../../lean4/Reasoning/EncounterClocks.lean`](../../lean4/Reasoning/EncounterClocks.lean)) and pre-review sealed testimony controls (`DER-16571`, [`../../lean4/Reasoning/EncounterTestimony.lean`](../../lean4/Reasoning/EncounterTestimony.lean)) are promoted mainline results documented in [`../../dag/derivations/integration/encounter_and_replay/README.md`](../../dag/derivations/integration/encounter_and_replay/README.md). Mainline theorems from `DER-01`, `DER-200`, `DER-333`, `DER-13002..13004`, `DER-14502`, `DER-15009` ([`FiniteCorrespondenceGate.lean`](../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean)), `DER-15020..15022`, `DER-15050`, and Rust suite `checks_g03::test_report_closure` are reused by reference (`REUSED` in [`paper_claim_ledger.md`](paper_claim_ledger.md)).
- **Experimental in this folder (pending author review):** The unified manuscript [`paper.md`](paper.md), unified four-stage protocol [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md), four-pillar synthesis [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md), six-advance sustained witnessed difference & presentation-independent action-phase program [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md), Proposition 2 dark-copy resolution [`docs/prop2_dark_copy_resolution.md`](docs/prop2_dark_copy_resolution.md), Wave-1 `Join1` slice derivations (`M1b` [`docs/continuing_correction_and_junction.md`](docs/continuing_correction_and_junction.md), `M2` [`docs/closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md), `M5-Harness` [`docs/preregistered_tabletop_execution_guide.md`](docs/preregistered_tabletop_execution_guide.md)), shared kernel [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean), exact zero-float Python verifiers under `code/python/`, bounded multi-provider swarm runners, retrievable Wave-1 bundle [`evidence/wave1_swarm_runs_bundle.tar.gz`](evidence/wave1_swarm_runs_bundle.tar.gz), and standalone Lean `4.33.0` modules under [`lean4/`](lean4/README.md).

---

## Package Entry Table

| To inspect | Start here |
| --- | --- |
| **Unified manuscript, claim register (`60` atomic rows), and history** | [`paper.md`](paper.md) · [`paper_claim_ledger.md`](paper_claim_ledger.md) · [`paper_change_log.md`](paper_change_log.md) |
| **Main Orbital-to-Pad Experiment (`M-ORB-PAD`) & Companion Arms (`C-CHAIN-GHZ`, `C-CHAIN-CUT`, `C-LOOP-RING`, `C-REUNION`, `C-RIM-FRESH`)** | [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) · [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py) · [`evidence/unified_ghz_bell_probe_receipt.json`](evidence/unified_ghz_bell_probe_receipt.json) |
| **Ultimate Mystery Four-Pillar Synthesis (QM, GR, 6-rung Self-Awareness `M_refl`, Qualia, `N2`, `[a, a]` freshness)** | [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) · [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) · [`evidence/self_awareness_revision_audit_receipt.json`](evidence/self_awareness_revision_audit_receipt.json) |
| **Sustained Witnessed Difference & Action-Phase Program (Advances 1–6, Targets A–B, reconciled `PI-01..06`, `SD-01..08D`)** | [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) · [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) · [`evidence/sustained_difference_calculus_receipt.json`](evidence/sustained_difference_calculus_receipt.json) · [`packets/enacted_process_presentation_audit.yaml`](packets/enacted_process_presentation_audit.yaml) |
| **Proposition 2 Dark-Copy Boundary (`CH-11`, `UM-07`, `SD-08A`, `UMS-08`, Genesis Rung-8 disambiguation)** | [`docs/prop2_dark_copy_resolution.md`](docs/prop2_dark_copy_resolution.md) · [`code/python/prop2_dark_copy_audit.py`](code/python/prop2_dark_copy_audit.py) · [`code/python/run_prop2_dark_copy_swarm.py`](code/python/run_prop2_dark_copy_swarm.py) · [`evidence/prop2_dark_copy_audit_receipt.json`](evidence/prop2_dark_copy_audit_receipt.json) · [`evidence/prop2_dark_copy_swarm_receipt.json`](evidence/prop2_dark_copy_swarm_receipt.json) |
| **Wave-10 M1b Continuing Correction, `4 -> 2` Split & Two-Look Junction (`UM-02`, `SD-07`, `CH-01`; PR `#523`)** | [`docs/continuing_correction_and_junction.md`](docs/continuing_correction_and_junction.md) · [`lean4/ContinuingCorrectionJunction.lean`](lean4/ContinuingCorrectionJunction.lean) · [`code/python/continuing_correction_audit.py`](code/python/continuing_correction_audit.py) · [`evidence/continuing_correction_audit_receipt.json`](evidence/continuing_correction_audit_receipt.json) · [`evidence/m1b_twolook_junction_swarm_receipt.json`](evidence/m1b_twolook_junction_swarm_receipt.json) |
| **Wave-10 M2 Closed-Interferometer SR vs. GR Holonomy & Multi-Hinge Regge (`SD-06B`, `SD-08A..D`, `OWE-10704..10706`; PR `#522`)** | [`docs/closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md) · [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) · [`code/python/closed_interferometer_regge_audit.py`](code/python/closed_interferometer_regge_audit.py) · [`evidence/closed_interferometer_regge_receipt.json`](evidence/closed_interferometer_regge_receipt.json) · [`evidence/m2_sr_gr_holonomy_swarm_receipt.json`](evidence/m2_sr_gr_holonomy_swarm_receipt.json) |
| **Wave-10 M5-Harness `IssuedSchedule`-Bound Preregistered Tabletop & `DER-16571` Seal Suite (`0` live trials; PR `#521`)** | [`docs/preregistered_tabletop_execution_guide.md`](docs/preregistered_tabletop_execution_guide.md) · [`lean4/PreregisteredTabletopSeal.lean`](lean4/PreregisteredTabletopSeal.lean) · [`code/python/preregistered_tabletop_harness.py`](code/python/preregistered_tabletop_harness.py) · [`evidence/preregistered_tabletop_harness_receipt.json`](evidence/preregistered_tabletop_harness_receipt.json) · [`evidence/m5_tabletop_seal_harness_swarm_receipt.json`](evidence/m5_tabletop_seal_harness_swarm_receipt.json) |
| **Wave-10 Computation Shadow — Witnessed Second-End Erasure & Grammar-vs-Charge `Terms` Independence (`CS-01`, `OWE-51` open)** | [`docs/witnessed_second_end_computation_shadow.md`](docs/witnessed_second_end_computation_shadow.md) · [`lean4/WitnessedSecondEndErasure.lean`](lean4/WitnessedSecondEndErasure.lean) · [`code/python/witnessed_second_end_audit.py`](code/python/witnessed_second_end_audit.py) · [`evidence/witnessed_second_end_audit_receipt.json`](evidence/witnessed_second_end_audit_receipt.json) |
| **Wave-2 M3 "Many Shadows, One Primitive Model" — Unified Carrier `Π` / `EnactedCarrierPi` (`UM-06A`, `UM-06` Qualia kept `CANDIDATE`)** | [`docs/many_shadows_one_primitive_model.md`](docs/many_shadows_one_primitive_model.md) · [`lean4/ManyShadowsUnifiedCarrier.lean`](lean4/ManyShadowsUnifiedCarrier.lean) · [`code/python/many_shadows_unified_carrier.py`](code/python/many_shadows_unified_carrier.py) · [`evidence/many_shadows_unified_carrier_receipt.json`](evidence/many_shadows_unified_carrier_receipt.json) · [`evidence/m3_unified_carrier_pi_swarm_receipt.json`](evidence/m3_unified_carrier_pi_swarm_receipt.json) · [`evidence/m3_swarm_runs_bundle.tar.gz`](evidence/m3_swarm_runs_bundle.tar.gz) |
| **Monograph Completion Plan, Shared `ChalmersCore.lean`, Retrievable Swarm Bundles & `#524` Preflight Gate** | [`docs/monograph_completion_plan.md`](docs/monograph_completion_plan.md) · [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean) · [`code/python/test_review_524_preflight.py`](code/python/test_review_524_preflight.py) · [`evidence/wave1_swarm_runs_bundle.tar.gz`](evidence/wave1_swarm_runs_bundle.tar.gz) · [`evidence/m3_swarm_runs_bundle.tar.gz`](evidence/m3_swarm_runs_bundle.tar.gz) · [`code/python/run_chalmers_derivation_swarm.py`](code/python/run_chalmers_derivation_swarm.py) · [`code/python/promote_verified_swarm_packets.py`](code/python/promote_verified_swarm_packets.py) · [`manifests/m1b_swarm_manifest.json`](manifests/m1b_swarm_manifest.json) · [`manifests/m2_sr_gr_holonomy_manifest.json`](manifests/m2_sr_gr_holonomy_manifest.json) · [`manifests/m3_unified_carrier_pi_manifest.json`](manifests/m3_unified_carrier_pi_manifest.json) · [`manifests/m4_dark_copy_fork_manifest.json`](manifests/m4_dark_copy_fork_manifest.json) · [`manifests/m5_tabletop_harness_manifest.json`](manifests/m5_tabletop_harness_manifest.json) |
| **Standalone Lean `4.33.0` formalizations (`264` theorems across `12` files in `{propext, Quot.sound}`)** | [`lean4/README.md`](lean4/README.md) · [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean) · [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean) · [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean) · [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) · [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) · [`lean4/Prop2DarkCopyResolution.lean`](lean4/Prop2DarkCopyResolution.lean) · [`lean4/ContinuingCorrectionJunction.lean`](lean4/ContinuingCorrectionJunction.lean) · [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) · [`lean4/PreregisteredTabletopSeal.lean`](lean4/PreregisteredTabletopSeal.lean) · [`lean4/WitnessedSecondEndErasure.lean`](lean4/WitnessedSecondEndErasure.lean) · [`lean4/ManyShadowsUnifiedCarrier.lean`](lean4/ManyShadowsUnifiedCarrier.lean) · [`sources/qm_path_integral_projection/lean4/FiniteProjection.lean`](sources/qm_path_integral_projection/lean4/FiniteProjection.lean) · [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) |
| **Mainline & preserved Rust controls** | [`code/rust/README.md`](code/rust/README.md) · [`sources/gerunds_reunion_astra/code/rust/tests/README.md`](sources/gerunds_reunion_astra/code/rust/tests/README.md) |
| **Red-team antibody catalog (`54` failure modes) & PFP review record** | [`docs/antibody_catalog.md`](docs/antibody_catalog.md) · [`reviews/README.md`](reviews/README.md) · [`packets/chalmers_stalk_adversary.yaml`](packets/chalmers_stalk_adversary.yaml) · [`packets/ultimate_mystery_four_pillar_audit.yaml`](packets/ultimate_mystery_four_pillar_audit.yaml) · [`packets/enacted_process_presentation_audit.yaml`](packets/enacted_process_presentation_audit.yaml) · [`packets/prop2_dark_copy_escapes.yaml`](packets/prop2_dark_copy_escapes.yaml) · [`packets/prop2_dark_copy_adversary.yaml`](packets/prop2_dark_copy_adversary.yaml) |
| **Preserved v1 calculators & notes** | [`code/python/verify_paper.py`](code/python/verify_paper.py) · [`code/python/correction_carriers.py`](code/python/correction_carriers.py) · [`code/python/classical_control.py`](code/python/classical_control.py) · [`docs/correction_carriers.md`](docs/correction_carriers.md) · [`docs/Chalmers_condensed.md`](docs/Chalmers_condensed.md) |
| **Byte-preserved consolidated source archives (`c609ca44...` & `cb6c5f298...`)** | [`sources/chalmers_v1/paper_v1.md`](sources/chalmers_v1/paper_v1.md) · [`sources/gerunds_reunion_astra/README.md`](sources/gerunds_reunion_astra/README.md) · [`sources/qm_path_integral_projection/paper.md`](sources/qm_path_integral_projection/paper.md) · [`sources/qualia_qm_gr_probe/task2_answer.md`](sources/qualia_qm_gr_probe/task2_answer.md) · [`sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md`](sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md) |
| **Single offline package gate & master receipt** | [`code/python/check_unified_package.py`](code/python/check_unified_package.py) · [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json) |

**Relocated Archival Link Adapter (`sources/qm_path_integral_projection/paper.md`):** To preserve exact Git blob parity with commit `cb6c5f298`, [`sources/qm_path_integral_projection/paper.md`](sources/qm_path_integral_projection/paper.md) is kept unmodified; its two pre-relocation relative links map from `experiments/chalmers/` to [`projection_obstruction.md`](../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) (archived line 46) and [`paper.md`](paper.md) (archived line 62; see [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) §2.2).

---

## Wave-1 `Join1` Baseline & Inherited `M3` Scope Contract (`UM-06A` vs `UM-06`)

Wave-2 Slice **`M3`** (`feat/chalmers-m3-unified-carrier-pi`) branches directly from `feat/chalmers-wave1-join1`, compiles against shared [`lean4/ChalmersCore.lean`](lean4/ChalmersCore.lean) (`Chalmers.Core.EnactedCarrierPi` & `PiShadowTerms`), targets operational [`UM-06A`](paper_claim_ledger.md#um-06a) (keeping [`UM-06`](paper_claim_ledger.md#um-06) at `CANDIDATE` until `M4` maps the Qualia stalk/acquaintance clause), and inherits strictly [`docs/monograph_completion_plan.md`](docs/monograph_completion_plan.md):

1. **From `M1b` (`#523`):** Fault identification (`selfAudit`) over the 3-policy family `{direct, inverted, faultZ}` + finite `24`-trial varying-warrant `repairFromAudit` (`24/24` vs `12/24` always-`direct`), `4->2` equivariant split minimality (`|R| >= 4`, `ret : Bool`), `1/2` uncarried two-look ceiling (`Prod.snd` reading a stipulated `Touch` bit), and generic `U × Bool` product-lift trace invariance; open-ended external-warrant adaptation and independent cross-look event recording stay open.
2. **From `M2` (`#522`):** Closed-loop holonomy separation across all `1,296` vertex `S_3` regaugings under an assigned discrete connection and calibrated recombination phase (with connection-swap/`i`-phase controls, connection-erasure non-recovery `erased_connection_loses_holonomy_and_detector_readout_recovery`, and Wigner `(40/41, -9/41)`), Carroll `95/512` Schwarzschild vs `0` Rindler radial boost-connection rectangle benchmark, and 3-hinge Bianchi uniqueness modulo `im B^T` (`(0,0,0)` vs `(1,1,1)` witness, 4-simplex `d^2 = 0`, nonzero-mass `m_A, m_B != 0` scalar species ratio); geometry-derived two-arm transport & detector-phase calibration ([`SD-08D`](paper_claim_ledger.md#sd-08d)) and `3+1D` continuum convergence ([`SD-08C`](paper_claim_ledger.md#sd-08c)) stay open.
3. **From `M5-Harness` (`#521`):** Synthetic `IssuedSchedule`-bound commitment custody and hostile-regression checks `R1`–`R7` (row-bound `computeIssuedScheduleDigest` recomputation, non-empty row-derived arm conditions, full anchor metadata digest recomputation, valid `cannotTell` retained in denominator `N`, mandatory `SD-04B` replay trace, singleton `n = 1` covariance rejection, `>= 2`-condition cell occupancy); independently hardware/clock-anchored live schedule issuance and live human/hardware trials (`0` live trials claimed) stay open (`EMPIRICAL_HYPOTHESIS`).

---

## Offline Reproduction Commands

Run from the repository root (`c:\Users\a343o\source\repos\omega_codex`) with Python `3.12` and standalone Lean `4.33.0` on `PATH` (zero network calls; zero `runs/` directory required; direct `lean` invocation, never `lake build`):

```powershell
# 1. Run the complete read-only offline package gate (including Git blob & tar.gz swarm bundle verification)
py -3.12 experiments/chalmers/code/python/check_unified_package.py --verify-history

# 2. Verify all 4 Wave-1 + M3 swarm receipts directly from tracked tar.gz bundles
py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m1b_twolook_junction_swarm_receipt.json
py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m2_sr_gr_holonomy_swarm_receipt.json
py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m5_tabletop_seal_harness_swarm_receipt.json
py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m3_unified_carrier_pi_swarm_receipt.json

# 3. Individual exact zero-float Python verifiers
py -3.12 experiments/chalmers/code/python/unified_ghz_bell_probe.py -v
py -3.12 experiments/chalmers/code/python/self_awareness_revision_audit.py -v
py -3.12 experiments/chalmers/code/python/sustained_difference_calculus.py -v
py -3.12 experiments/chalmers/code/python/prop2_dark_copy_audit.py -v
py -3.12 experiments/chalmers/code/python/continuing_correction_audit.py -v
py -3.12 experiments/chalmers/code/python/closed_interferometer_regge_audit.py -v
py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py -v
py -3.12 experiments/chalmers/code/python/witnessed_second_end_audit.py -v
py -3.12 experiments/chalmers/code/python/many_shadows_unified_carrier.py -v
py -3.12 experiments/chalmers/code/python/test_review_524_preflight.py -v
py -3.12 experiments/chalmers/code/python/run_prop2_dark_copy_swarm.py --verify-receipt

# 4. Preserved v1, Reunion, and relocated qm_path_integral_projection Python suites
py -3.12 experiments/chalmers/code/python/verify_paper.py -v
py -3.12 experiments/chalmers/code/python/correction_carriers.py
py -3.12 experiments/chalmers/code/python/classical_control.py
py -3.12 experiments/chalmers/sources/gerunds_reunion_astra/code/python/replay.py
py -3.12 -m unittest discover -s experiments/chalmers/sources/gerunds_reunion_astra/code/python -p "test_*.py" -v
py -3.12 experiments/chalmers/sources/gerunds_reunion_astra/tools/check_paper.py --verify-history
py -3.12 -m unittest discover -s experiments/chalmers/sources/qm_path_integral_projection/code/tests -v

# 5. Direct standalone Lean 4.33.0 kernel checks (do NOT run lake build)
lean experiments/chalmers/lean4/ChalmersCore.lean
lean experiments/chalmers/lean4/UnifiedPullbackObstruction.lean
lean experiments/chalmers/lean4/GhzBellSeparation.lean
lean experiments/chalmers/lean4/ReflectiveRevisionBoundary.lean
lean experiments/chalmers/lean4/EnactedProcessCalculus.lean
lean experiments/chalmers/lean4/Prop2DarkCopyResolution.lean
lean experiments/chalmers/lean4/ContinuingCorrectionJunction.lean
lean experiments/chalmers/lean4/ClosedInterferometerRegge.lean
lean experiments/chalmers/lean4/PreregisteredTabletopSeal.lean
py -3.12 experiments/chalmers/code/python/check_unified_package.py --lean-module experiments/chalmers/lean4/WitnessedSecondEndErasure.lean
py -3.12 experiments/chalmers/code/python/check_unified_package.py --lean-module experiments/chalmers/lean4/ManyShadowsUnifiedCarrier.lean
lean experiments/chalmers/sources/qm_path_integral_projection/lean4/FiniteProjection.lean
```

To regenerate [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) and [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json) after an authorized edit, pass `--write-lean-receipt --write-receipt`:

```powershell
py -3.12 experiments/chalmers/code/python/check_unified_package.py --write-lean-receipt --write-receipt --verify-history
```

---

## Four-Point Claim Hygiene Summary

1. **What this package supports:** One self-contained, offline-verifiable consolidation of the Chalmers no-zombie manuscript, the Reunion / Living Decision encounter archive, the Qualia–QM–GR research dossier, the relocated `qm_path_integral_projection` action-phase note (`7` byte-preserved files at `cb6c5f298`), the Wave 7–8 Sustained Witnessed Difference Program, the Wave 9 Proposition 2 dark-copy resolution, the Wave-1 `Join1` integration (`M1b` `#523`, `M2` `#522`, `M5-Harness` `#521`, `ChalmersCore.lean`, `WitnessedSecondEndErasure.lean` `CS-01`, and `wave1_swarm_runs_bundle.tar.gz`), and Wave-2 Slice `M3` (`ManyShadowsUnifiedCarrier.lean`, `many_shadows_unified_carrier.py`, `many_shadows_one_primitive_model.md`, and `m3_swarm_runs_bundle.tar.gz`, promoting operational `UM-06A` to `LEAN4_CHECKED`), backed by `18` offline Python suites (`11` AST zero-float verifiers including explicit semantic-mutant, `R1`–`R7` schedule-custody, second-end erasure, four-shadow `EnactedCarrierPi` replay, and `#524` preflight checks), `264` standalone Lean `4.33.0` theorems (`258` in `{propext, Quot.sound}` via `import Init` / `import ChalmersCore` across `11` modules plus `6` preserved in `FiniteProjection.lean`), `54` structured antibodies, and `60` machine-checked atomic unified claim rows on declared terms.
2. **What this package does not support:** It contains no performed live human psychophysical or relativistic flight measurements (`0` live trials claimed, with independently anchored live schedule issuance remaining open), does not treat experimental `experiments/chalmers/` files as promoted mainline DAG results beyond `DER-16570` and `DER-16571`, does not resolve mainline `OWE-51` (`StandardP` vs `StandardNP` on clocked Turing machines), does not promote `UM-06`'s Qualia stalk/acquaintance clause prior to `M4`, does not derive open-ended autonomous correction beyond the 3-policy family, independent cross-look `Touch` generation, geometry-derived two-arm transport (`SD-08D`), bare physical scales (`OWE-10704`), or 3+1D continuum gravity/QFT (`OWE-10706`), and does not close the constitutive zombie bridge (`SD-08A`) by physical predictions alone.
3. **The narrowest defensible claim:** Every file (`86` tracked package files), digest, relative link, claim anchor, lexicon guard, zero-float AST invariant, definitional parity check (`ChalmersCore.lean`), bundled Wave-1 + `M3` swarm artifact (`54 + 21 = 75` files), Python test suite, relocated historical blob (`c609ca44...` and `cb6c5f298...`), and standalone Lean `4.33.0` theorem in `experiments/chalmers/` is verified offline on a clean checkout (`runs/` absent) by `check_unified_package.py --verify-history` against [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json).
4. **The next test needed:** Author review of Wave-2 Slice `M3` (`feat/chalmers-m3-unified-carrier-pi`, `UM-06A`) ahead of Wave-2 Slice `M4` (Qualia stalk/acquaintance mapping on `UM-06` and explicit dark-copy fork analysis).
