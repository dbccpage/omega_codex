# Preregistered Tabletop Custody & `DER-16571` Seal Execution Guide (`M5-Harness`)

**AuthorityEffect:** None.

**Scope & Open Boundaries:** Offline preregistration, `IssuedSchedule`-bound commitment-seal ordering, scheduled-slot completeness (`AB-PHYS-09`), and exact integer paired-error covariance (`AB-PHYS-13`) for prospective arms [`QP-03`](../paper_claim_ledger.md#qp-03) (`M-ORB-PAD`), [`CH-01`](../paper_claim_ledger.md#ch-01) (`C-RIM-FRESH`), [`SD-04B`](../paper_claim_ledger.md#sd-04b), and [`GR-08`](../paper_claim_ledger.md#gr-08). All checks hold on declared **terms** (`Terms`, `supplies_terms`, `holds_on`), verify **synthetic custody and regressions `R1`–`R7` against a supplied `IssuedSchedule`** (hardware/clock-anchored live schedule issuance stays open), and record **0 live human/hardware trials** (all 4 arms stay `EMPIRICAL_HYPOTHESIS`).

---

## 1. Consolidated Artifacts & Swarm Provenance

| Artifact | Role on Declared Terms | Verification Command |
| --- | --- | --- |
| [`m5_tabletop_harness_manifest.json`](../manifests/m5_tabletop_harness_manifest.json) | 3-packet swarm spec (`fugu:fugu-ultra`, `openai:gpt-6.2-sol`, `openai:gpt-5.4-mini`). | SHA-256 bound in swarm receipt |
| [`m5_tabletop_seal_harness_swarm_receipt.json`](../evidence/m5_tabletop_seal_harness_swarm_receipt.json) | LF-normalized receipt (`3/3` `VERIFIED`, `0` secrets). | `py -3.12 experiments/ana_000_to_chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/ana_000_to_chalmers/evidence/m5_tabletop_seal_harness_swarm_receipt.json` |
| [`PreregisteredTabletopSeal.lean`](../lean4/PreregisteredTabletopSeal.lean) | Standalone `import Init` Lean `4.33.0` (`37` theorems: `24 []`, `12 [propext]`, `1 [Quot.sound]`, `0 Classical.choice`, `0 sorryAx`). | `lean experiments/ana_000_to_chalmers/lean4/PreregisteredTabletopSeal.lean` |
| [`preregistered_tabletop_harness.py`](../code/python/preregistered_tabletop_harness.py) | Exact `int`/`bool`/`Fraction` + HMAC-SHA256 harness (`19` gen + `2` replay = `21` tests, `0` floats, `0` live trials). | `py -3.12 experiments/ana_000_to_chalmers/code/python/preregistered_tabletop_harness.py -v` |
| [`preregistered_tabletop_harness_receipt.json`](../evidence/preregistered_tabletop_harness_receipt.json) | Deterministic execution and SHA-256 receipt. | `py -3.12 experiments/ana_000_to_chalmers/code/python/preregistered_tabletop_harness.py --write-receipt` |

---

## 2. Five-Phase Custody Workflow & Wave-1 Hardening (`R1`–`R7`)

Aligned with [`EncounterTestimony.lean`](../../../lean4/Reasoning/EncounterTestimony.lean) (`DER-16571`), [`unified_experiment_protocol.md`](unified_experiment_protocol.md), [`sustained_witnessed_difference_program.md`](sustained_witnessed_difference_program.md), and [`antibody_catalog.md`](antibody_catalog.md):

| Phase | Gate & Functions | Enforced Invariants & Regressions (`R1`–`R7`) |
| --- | --- | --- |
| **0. Schedule & Rows** | `issue_synthetic_schedule`, `compute_issued_schedule_digest`, `verify_issued_schedule` (`verifyIssuedSchedule`) | Fixes `schedule_id`, `schedule_digest`, `arm`, `expected_speaker/event`, `block_id`, `planned_slots >= 2`, `declared_fallbacks`, `planned_held_out_cells` (`min_pairs_per_cell >= 2`), `planned_report_cells`, and `rows`. Rejects empty `rows` across all 3 arms (`R7`), checks per-slot salts & row-derived `schedule_digest`, and enforces 8 `(h,b,d)` cases on `M-ORB-PAD` (`R6`), live/occluded + bright/dim on `C-RIM-FRESH`, and pre/post shift + replay on `SD-04B` (`R1`). |
| **1. Anchor Seal & `cannotTell`** | `compute_commitment_digest`, `verify_slot_seal_against_schedule`, `unseal_scheduled_response` | Pre-review (`commitTick < reviewTick`) HMAC-SHA256 over 10-tuple `(schedule_id, schedule_digest, arm, speaker, event, block_id, slot_id, commit_tick, salt, answer)` (`frameCommitmentTuple_injective_metadata`). Recomputes salt + anchor metadata against `IssuedSchedule` (`R2`). Accepts pre-review confirmed `.cannotTell` as `.undecidedCannotTell` (`0` binary hits, retained in `N = plannedSlots`, `R3`); rejects dropped `cannotTell` (`AB-PHYS-09`) and retrospective `.noticedLater`. |
| **2. Slot Completeness** | `postselectionFree` (`postselectionFree_rejects_dropped_or_gap`) | Requires `issuedSlots = schedule.plannedSlots >= 2`, `recordedSlots = issuedSlots`, contiguous `0..issuedSlots-1` without gaps/duplicates, and every missed click mapped to `schedule.declaredFallbacks`. |
| **3. Zero-Cov & Multi-Cond Cells** | `pairedZeroCov`, `scheduledHeldOutCovGate`, `conditionedCellNoLeakageGate` | Per-cell `AB-PHYS-13` requires `minPairsPerCell >= 2` and `N * sumAB = sumA * sumB` (rejects `N = 0` and singleton `N = 1`, where `1*(a*b) = a*b` holds identically, `R4`). Report-cell gate requires `>= 2` distinct upstream conditions per cell with matching rate (`R5`). |
| **4. Entry & Dry-Run Firewall** | `TrialArmGate`, `dryRunTrialArmGate` (`derive_*_from_rows`) | Re-runs `verify_issued_schedule`, derives arm cases strictly from `schedule.rows` (`M-ORB-PAD` 8 cases `R6`, `C-RIM-FRESH` `c_rim_word_gate`, `SD-04B` mandatory `sd04b_replay_gate` `R1`, zero empty rows `R7`), and enforces `liveTrialsClaimed = 0`. |

---

## 3. Explicit Task, Comparison Class, and Score / Cost Specifications

1. **`DER-16571` Refined-Packet Proxy Ceiling (`der16571_proxy_disagrees_and_answer_recovery`):** *Task:* match `sealedAnswer4 i` across `4` trials `i : Fin 4` sharing coarse cue/latch/tally and `pulse4 : Fin 4 -> Fin 2`; *Class:* all `4` maps `Fin 2 -> Bool` factoring through `pulse4` vs `withSealedAnswer4 i = (pulse4 i, sealedAnswer4 i)`; *Score:* exact matches out of `4` (`2/4` for every `pulse4`-only proxy vs `4/4` under `withSealedAnswer4`).
2. **Scheduled-Slot vs. Coincidence-Postselected CHSH (`Opponent.missed_click_exact_counts`, `AB-PHYS-09`):** *Task:* satisfy `(outA != outB) == (x && y)` on `8`-slot `Opponent.schedule`; *Class:* full-denominator `Fallback.zero` (`8`) and `Fallback.fairTape` (`8`) vs coincidence-filtered `retainedLog` (`4`); *Score:* winning-slot fraction (`6/8 = 3/4` full-denominator vs `4/4 = 1` postselected; `S_all = 3/2` vs `S_post = 4` on `GR-POST`).
3. **`C-RIM-FRESH` Initial-Word Trace (`Opponent.initial_word_exact_counts`, `CH-01`):** *Task:* measure code-`2` incidence on `4`-trial `Opponent.firstTrace`; *Class:* unaltered trace (`4`) vs filtered `selectedWords` (`2`) and retrospective `substitutedWords` (`4`); *Score:* hit fraction (`2/4 = 1/2` vs `2/2 = 1` and `4/4 = 1`, rejected by `wordGate`).
4. **`SD-04B` Blinded Replay vs. Early-Cue Leak (`Opponent.yoked_replay_exact_counts`):** *Task:* forecast shift tick (`forecastTick = 5`) on `4`-trial `shiftPlan` and post-shift slope `b_after` across `4` `(shift_sign, b_orig)` pairs; *Class:* blinded `blindRows` (`earlyCueCount = 0`) vs leaked `yokedRows` (`firstCueTick = some 4`, rejected by `replayGate`), and active 2-probe recalibration vs passive pre-shift replay; *Score:* shift hits (`2/4` vs `4/4`) and slope accuracy (`4/4 = 1` active vs `2/4 = 1/2` passive).

---

## 4. Offline Verification Commands

```powershell
py -3.12 experiments/ana_000_to_chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/ana_000_to_chalmers/evidence/m5_tabletop_seal_harness_swarm_receipt.json
lean experiments/ana_000_to_chalmers/lean4/PreregisteredTabletopSeal.lean
py -3.12 experiments/ana_000_to_chalmers/code/python/preregistered_tabletop_harness.py --write-receipt
py -3.12 experiments/ana_000_to_chalmers/code/python/preregistered_tabletop_harness.py -v
```

---

## 5. Four-Point Claim Hygiene Summary

1. **Supports:** Against a supplied `IssuedSchedule`, [`PreregisteredTabletopSeal.lean`](../lean4/PreregisteredTabletopSeal.lean) (`37` theorems, `0 Classical.choice`, `0 sorryAx`) and [`preregistered_tabletop_harness.py`](../code/python/preregistered_tabletop_harness.py) (`21` tests, `0` floats) check row-level `schedule_digest` + `8`-case `M-ORB-PAD` (`R6`), non-empty rows (`R7`), 10-tuple anchor seals (`R2`), `cannotTell` denominator retention (`R3`), `AB-PHYS-09` completeness, `AB-PHYS-13` `n >= 2` zero-covariance (`R4`), `>= 2`-condition cell constant rates (`R5`), `SD-04B` replay (`R1`), and `liveTrialsClaimed = 0`.
2. **Does not support:** Synthetic fixtures, public HMAC keys, and supplied schedules give `0` human/hardware data (`0` live trials) and do not supply independently anchored pre-review live schedule issuance; linear covariance zero does not test higher moments, and [`CH-01`](../paper_claim_ledger.md#ch-01), [`QP-03`](../paper_claim_ledger.md#qp-03), [`SD-04B`](../paper_claim_ledger.md#sd-04b), [`GR-08`](../paper_claim_ledger.md#gr-08) stay `EMPIRICAL_HYPOTHESIS`.
3. **Narrowest claim:** On declared `Terms`, given a supplied `IssuedSchedule`, M5 gates accept valid synthetic blocks (including sealed `cannotTell` in `N`) and reject all documented forged, cloned (`R6`), empty (`R7`), mutated-anchor (`R2`), un-replayed (`R1`), postselected, singleton-cell (`R4`), single-condition (`R5`), leaked, and nonzero-live-trial submissions offline.
4. **Next test needed:** Register an independently hardware/clock-anchored live schedule issuer and run the preregistered arms without postselection.
