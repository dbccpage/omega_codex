# Chalmers Consolidation — Unified Experiment, Four-Pillar Synthesis, and Preserved Sources

**AuthorityEffect:** None.

## Experimental Scope and Mainline Promotion Status

Per [`../README.md`](../README.md), `experiments/chalmers/` is an **experimental research package**: nothing inside `experiments/` counts as a promoted repository result until promoted slice by slice into `dag/derivation_dag.json`, `lean4/`, or `code/rust/` with its committed receipt.

- **Already landed in mainline Omega Codex:** The legwise passage-clock calibration (`DER-16570`, [`../../lean4/Reasoning/EncounterClocks.lean`](../../lean4/Reasoning/EncounterClocks.lean)) and pre-review sealed testimony controls (`DER-16571`, [`../../lean4/Reasoning/EncounterTestimony.lean`](../../lean4/Reasoning/EncounterTestimony.lean)) are promoted mainline results documented in [`../../dag/derivations/integration/encounter_and_replay/README.md`](../../dag/derivations/integration/encounter_and_replay/README.md). Mainline theorems from `DER-01`, `DER-200`, `DER-333`, `DER-13002..13004`, `DER-14502`, `DER-15009` ([`FiniteCorrespondenceGate.lean`](../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean)), `DER-15020..15022`, `DER-15050`, and Rust suite `checks_g03::test_report_closure` are reused by reference (`REUSED` in [`paper_claim_ledger.md`](paper_claim_ledger.md)).
- **Experimental in this folder (pending author review):** The unified manuscript [`paper.md`](paper.md), unified four-stage protocol [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md), four-pillar synthesis [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md), six-advance sustained witnessed difference & presentation-independent action-phase program [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md), Proposition 2 dark-copy resolution [`docs/prop2_dark_copy_resolution.md`](docs/prop2_dark_copy_resolution.md), exact zero-float Python verifiers under `code/python/`, bounded two-provider swarm runner and packets under `packets/`, and standalone Lean `4.33.0` modules under [`lean4/`](lean4/README.md).

---

## Package Entry Table

| To inspect | Start here |
| --- | --- |
| **Unified manuscript, claim register (`58` atomic rows), and history** | [`paper.md`](paper.md) · [`paper_claim_ledger.md`](paper_claim_ledger.md) · [`paper_change_log.md`](paper_change_log.md) |
| **Main Orbital-to-Pad Experiment (`M-ORB-PAD`) & Companion Arms (`C-CHAIN-GHZ`, `C-CHAIN-CUT`, `C-LOOP-RING`, `C-REUNION`, `C-RIM-FRESH`)** | [`docs/unified_experiment_protocol.md`](docs/unified_experiment_protocol.md) · [`code/python/unified_ghz_bell_probe.py`](code/python/unified_ghz_bell_probe.py) · [`evidence/unified_ghz_bell_probe_receipt.json`](evidence/unified_ghz_bell_probe_receipt.json) |
| **Ultimate Mystery Four-Pillar Synthesis (QM, GR, 6-rung Self-Awareness `M_refl`, Qualia, `N2`, `[a, a]` freshness)** | [`docs/ultimate_mystery_synthesis.md`](docs/ultimate_mystery_synthesis.md) · [`code/python/self_awareness_revision_audit.py`](code/python/self_awareness_revision_audit.py) · [`evidence/self_awareness_revision_audit_receipt.json`](evidence/self_awareness_revision_audit_receipt.json) |
| **Sustained Witnessed Difference & Action-Phase Program (Advances 1–6, Targets A–B, reconciled `PI-01..06`, `SD-01..08D`)** | [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) · [`code/python/sustained_difference_calculus.py`](code/python/sustained_difference_calculus.py) · [`evidence/sustained_difference_calculus_receipt.json`](evidence/sustained_difference_calculus_receipt.json) · [`packets/enacted_process_presentation_audit.yaml`](packets/enacted_process_presentation_audit.yaml) |
| **Wave-10 M1b Continuing Correction, `4 -> 2` Split & Two-Look Junction (`UM-02`, `SD-07`, `CH-01`)** | [`docs/continuing_correction_and_junction.md`](docs/continuing_correction_and_junction.md) · [`lean4/ContinuingCorrectionJunction.lean`](lean4/ContinuingCorrectionJunction.lean) · [`code/python/continuing_correction_audit.py`](code/python/continuing_correction_audit.py) · [`evidence/continuing_correction_audit_receipt.json`](evidence/continuing_correction_audit_receipt.json) · [`evidence/m1b_twolook_junction_swarm_receipt.json`](evidence/m1b_twolook_junction_swarm_receipt.json) |
| **Closed-Interferometer SR vs. GR Holonomy & Multi-Hinge Regge (Slice M2: `SD-06B`, `SD-08B`, `SD-08C`, `SD-08D`, `OWE-10704..10706`)** | [`docs/closed_interferometer_and_multi_hinge_regge.md`](docs/closed_interferometer_and_multi_hinge_regge.md) · [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) · [`code/python/closed_interferometer_regge_audit.py`](code/python/closed_interferometer_regge_audit.py) · [`evidence/closed_interferometer_regge_receipt.json`](evidence/closed_interferometer_regge_receipt.json) · [`evidence/m2_sr_gr_holonomy_swarm_receipt.json`](evidence/m2_sr_gr_holonomy_swarm_receipt.json) |
| **Proposition 2 Dark-Copy Boundary (`CH-11`, `UM-07`, `SD-08A`, `UMS-08`, Genesis Rung-8 disambiguation)** | [`docs/prop2_dark_copy_resolution.md`](docs/prop2_dark_copy_resolution.md) · [`code/python/prop2_dark_copy_audit.py`](code/python/prop2_dark_copy_audit.py) · [`code/python/run_prop2_dark_copy_swarm.py`](code/python/run_prop2_dark_copy_swarm.py) · [`evidence/prop2_dark_copy_audit_receipt.json`](evidence/prop2_dark_copy_audit_receipt.json) · [`evidence/prop2_dark_copy_swarm_receipt.json`](evidence/prop2_dark_copy_swarm_receipt.json) |
| **Monograph Completion Plan (`M0`–`M6` waves, off-context swarm orchestrator, packet promoter & manifests)** | [`docs/monograph_completion_plan.md`](docs/monograph_completion_plan.md) · [`code/python/run_chalmers_derivation_swarm.py`](code/python/run_chalmers_derivation_swarm.py) · [`code/python/promote_verified_swarm_packets.py`](code/python/promote_verified_swarm_packets.py) · [`manifests/m1b_swarm_manifest.json`](manifests/m1b_swarm_manifest.json) · [`manifests/m2_sr_gr_holonomy_manifest.json`](manifests/m2_sr_gr_holonomy_manifest.json) · [`manifests/m3_unified_carrier_pi_manifest.json`](manifests/m3_unified_carrier_pi_manifest.json) · [`manifests/m4_dark_copy_fork_manifest.json`](manifests/m4_dark_copy_fork_manifest.json) |
| **Standalone Lean `4.33.0` formalizations (`181` theorems across `7` files in `{propext, Quot.sound}`)** | [`lean4/README.md`](lean4/README.md) · [`lean4/UnifiedPullbackObstruction.lean`](lean4/UnifiedPullbackObstruction.lean) · [`lean4/GhzBellSeparation.lean`](lean4/GhzBellSeparation.lean) · [`lean4/ReflectiveRevisionBoundary.lean`](lean4/ReflectiveRevisionBoundary.lean) · [`lean4/EnactedProcessCalculus.lean`](lean4/EnactedProcessCalculus.lean) · [`lean4/Prop2DarkCopyResolution.lean`](lean4/Prop2DarkCopyResolution.lean) · [`lean4/ClosedInterferometerRegge.lean`](lean4/ClosedInterferometerRegge.lean) · [`sources/qm_path_integral_projection/lean4/FiniteProjection.lean`](sources/qm_path_integral_projection/lean4/FiniteProjection.lean) · [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) |
| **Mainline & preserved Rust controls** | [`code/rust/README.md`](code/rust/README.md) · [`sources/gerunds_reunion_astra/code/rust/tests/README.md`](sources/gerunds_reunion_astra/code/rust/tests/README.md) |
| **Red-team antibody catalog (`54` failure modes) & PFP review record** | [`docs/antibody_catalog.md`](docs/antibody_catalog.md) · [`reviews/README.md`](reviews/README.md) · [`packets/chalmers_stalk_adversary.yaml`](packets/chalmers_stalk_adversary.yaml) · [`packets/ultimate_mystery_four_pillar_audit.yaml`](packets/ultimate_mystery_four_pillar_audit.yaml) · [`packets/enacted_process_presentation_audit.yaml`](packets/enacted_process_presentation_audit.yaml) · [`packets/prop2_dark_copy_escapes.yaml`](packets/prop2_dark_copy_escapes.yaml) · [`packets/prop2_dark_copy_adversary.yaml`](packets/prop2_dark_copy_adversary.yaml) |
| **Preserved v1 calculators & notes** | [`code/python/verify_paper.py`](code/python/verify_paper.py) · [`code/python/correction_carriers.py`](code/python/correction_carriers.py) · [`code/python/classical_control.py`](code/python/classical_control.py) · [`docs/correction_carriers.md`](docs/correction_carriers.md) · [`docs/Chalmers_condensed.md`](docs/Chalmers_condensed.md) |
| **Byte-preserved consolidated source archives (`c609ca44...` & `cb6c5f298...`)** | [`sources/chalmers_v1/paper_v1.md`](sources/chalmers_v1/paper_v1.md) · [`sources/gerunds_reunion_astra/README.md`](sources/gerunds_reunion_astra/README.md) · [`sources/qm_path_integral_projection/paper.md`](sources/qm_path_integral_projection/paper.md) · [`sources/qualia_qm_gr_probe/task2_answer.md`](sources/qualia_qm_gr_probe/task2_answer.md) · [`sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md`](sources/qualia_qm_gr_probe/thought_experience_research_dossier_v2.md) |
| **Single offline package gate & master receipt** | [`code/python/check_unified_package.py`](code/python/check_unified_package.py) · [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json) |

**Relocated Archival Link Adapter (`sources/qm_path_integral_projection/paper.md`):** To preserve exact Git blob parity with commit `cb6c5f298`, [`sources/qm_path_integral_projection/paper.md`](sources/qm_path_integral_projection/paper.md) is kept unmodified; its two pre-relocation relative links map from `experiments/chalmers/` to [`projection_obstruction.md`](../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) (archived line 46) and [`paper.md`](paper.md) (archived line 62; see [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md) §2.2).

---

## Offline Reproduction Commands

Run from the repository root (`c:\Users\a343o\source\repos\omega_codex`) with Python `3.12` and standalone Lean `4.33.0` on `PATH` (zero network calls; direct `lean` invocation, never `lake build`):

```powershell
# 1. Run the complete read-only offline package gate (including Git blob history verification)
py -3.12 experiments/chalmers/code/python/check_unified_package.py --verify-history

# 2. Individual exact zero-float Python verifiers
py -3.12 experiments/chalmers/code/python/unified_ghz_bell_probe.py -v
py -3.12 experiments/chalmers/code/python/self_awareness_revision_audit.py -v
py -3.12 experiments/chalmers/code/python/sustained_difference_calculus.py -v
py -3.12 experiments/chalmers/code/python/prop2_dark_copy_audit.py -v
py -3.12 experiments/chalmers/code/python/continuing_correction_audit.py -v
py -3.12 experiments/chalmers/code/python/closed_interferometer_regge_audit.py -v
py -3.12 experiments/chalmers/code/python/run_prop2_dark_copy_swarm.py --verify-receipt

# 3. Preserved v1, Reunion, and relocated qm_path_integral_projection Python suites
py -3.12 experiments/chalmers/code/python/verify_paper.py -v
py -3.12 experiments/chalmers/code/python/correction_carriers.py
py -3.12 experiments/chalmers/code/python/classical_control.py
py -3.12 experiments/chalmers/sources/gerunds_reunion_astra/code/python/replay.py
py -3.12 -m unittest discover -s experiments/chalmers/sources/gerunds_reunion_astra/code/python -p "test_*.py" -v
py -3.12 experiments/chalmers/sources/gerunds_reunion_astra/tools/check_paper.py --verify-history
py -3.12 -m unittest discover -s experiments/chalmers/sources/qm_path_integral_projection/code/tests -v

# 4. Direct standalone Lean 4.33.0 kernel checks (do NOT run lake build)
lean experiments/chalmers/lean4/UnifiedPullbackObstruction.lean
lean experiments/chalmers/lean4/GhzBellSeparation.lean
lean experiments/chalmers/lean4/ReflectiveRevisionBoundary.lean
lean experiments/chalmers/lean4/EnactedProcessCalculus.lean
lean experiments/chalmers/lean4/Prop2DarkCopyResolution.lean
lean experiments/chalmers/lean4/ContinuingCorrectionJunction.lean
lean experiments/chalmers/lean4/ClosedInterferometerRegge.lean
lean experiments/chalmers/sources/qm_path_integral_projection/lean4/FiniteProjection.lean
```

To regenerate [`evidence/unified_lean4_receipt.json`](evidence/unified_lean4_receipt.json) and [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json) after an authorized edit, pass `--write-lean-receipt --write-receipt`:

```powershell
py -3.12 experiments/chalmers/code/python/check_unified_package.py --write-lean-receipt --write-receipt --verify-history
```

---

## Four-Point Claim Hygiene Summary

1. **What this package supports:** One self-contained, offline-verifiable consolidation of the Chalmers no-zombie manuscript, the Reunion / Living Decision encounter archive, the Qualia–QM–GR research dossier, the relocated `qm_path_integral_projection` action-phase note (`7` byte-preserved files at `cb6c5f298`), the Wave 7–8 Sustained Witnessed Difference Program, the Wave 9 Proposition 2 dark-copy resolution, and the Wave 10 Slice M2 closed-interferometer SR/GR holonomy (under assigned connection + `95/512` radial boost-connection rectangle benchmark) & 3-hinge discrete Regge calculus modulo `im B^T`, backed by `13` offline Python suites (`6` AST zero-float verifiers including explicit semantic-mutant rejection), `181` standalone Lean `4.33.0` theorems (`175` in `{propext, Quot.sound}` via `import Init` plus `6` preserved in `FiniteProjection.lean`), `54` structured antibodies, and `58` machine-checked atomic unified claim rows on declared terms.
2. **What this package does not support:** It contains no performed human psychophysical or relativistic flight measurements, does not treat experimental `experiments/chalmers/` files as promoted mainline DAG results beyond `DER-16570` and `DER-16571`, does not derive two-arm timelike transport from geometry (`SD-08D`), bare physical scales (`OWE-10704`), or 3+1D continuum gravity/QFT (`OWE-10706`), and does not close the constitutive zombie bridge by physical predictions alone.
3. **The narrowest defensible claim:** Every file, digest, relative link, claim anchor, lexicon guard, zero-float AST invariant, Python test suite, relocated historical blob (`c609ca44...` and `cb6c5f298...`), and standalone Lean `4.33.0` theorem in `experiments/chalmers/` is verified offline by `check_unified_package.py --verify-history` against [`evidence/unified_package_receipt.json`](evidence/unified_package_receipt.json).
4. **The next test needed:** Author review of [`paper.md`](paper.md), [`docs/sustained_witnessed_difference_program.md`](docs/sustained_witnessed_difference_program.md), and [`paper_claim_ledger.md`](paper_claim_ledger.md) to select which standalone Lean theorems or finite protocol verifiers should advance as small promotion slices into `dag/`, `lean4/`, or `code/rust/`.
