# Preregistered Tabletop Custody & `DER-16571` Seal Execution Guide (`M5-Harness`)

**AuthorityEffect:** None.

**Scope & Epistemic Boundary:** This guide specifies the offline preregistration software, `IssuedSchedule`-bound commitment-seal verification, scheduled-slot completeness checks (`AB-PHYS-09`), and exact integer paired-error covariance checks (`AB-PHYS-13`) for the prospective tabletop arms [`QP-03`](../paper_claim_ledger.md#qp-03) (`M-ORB-PAD`), [`CH-01`](../paper_claim_ledger.md#ch-01) (`C-RIM-FRESH`), [`SD-04B`](../paper_claim_ledger.md#sd-04b) (unannounced display-coupling shift), and [`GR-08`](../paper_claim_ledger.md#gr-08). Every result in this slice holds on declared **terms** (`Terms`, `supplies_terms`, `holds_on`).

- **Explicit `IssuedSchedule` Scope Boundary:** `M5-Harness` certifies **synthetic custody and hostile-regression checks against a supplied `IssuedSchedule`**; **independently hardware/clock-anchored live schedule issuance prior to review remains open**.
- **Zero Live Trials Executed:** **Exactly `0` live human trials and `0` live hardware trials have been executed.** [`CH-01`](../paper_claim_ledger.md#ch-01), [`QP-03`](../paper_claim_ledger.md#qp-03), [`SD-04B`](../paper_claim_ledger.md#sd-04b), and [`GR-08`](../paper_claim_ledger.md#gr-08) remain `EMPIRICAL_HYPOTHESIS`.

---

## 1. Consolidated Verification Artifacts & Off-Context Swarm Provenance

| Artifact | Role on Declared Terms | Verification Command |
| --- | --- | --- |
| [`../manifests/m5_tabletop_harness_manifest.json`](../manifests/m5_tabletop_harness_manifest.json) | `3`-packet off-context multi-model campaign specification (`fugu:fugu-ultra` proposer, `openai:gpt-6.2-sol` red-team opponent, `openai:gpt-5.4-mini` lexicon auditor). | Bound by SHA-256 in [`../evidence/m5_tabletop_seal_harness_swarm_receipt.json`](../evidence/m5_tabletop_seal_harness_swarm_receipt.json) |
| [`../evidence/m5_tabletop_seal_harness_swarm_receipt.json`](../evidence/m5_tabletop_seal_harness_swarm_receipt.json) | LF-normalized off-context swarm receipt (`3/3` packets `VERIFIED`, zero secret exposure). | `py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m5_tabletop_seal_harness_swarm_receipt.json` |
| [`../lean4/PreregisteredTabletopSeal.lean`](../lean4/PreregisteredTabletopSeal.lean) | Standalone `import Init` Lean `4.33.0` module (`Chalmers.PreregisteredTabletopSeal`, `37` public theorems: `24 []`, `12 [propext]`, `1 [Quot.sound]`, `0 Classical.choice`, `0 sorryAx`). | `lean experiments/chalmers/lean4/PreregisteredTabletopSeal.lean` |
| [`../code/python/preregistered_tabletop_harness.py`](../code/python/preregistered_tabletop_harness.py) | Stdlib-only exact `int`/`bool`/`Fraction` + `hashlib.sha256` HMAC commitment harness bound to `IssuedSchedule` with canonical row-digest recomputation (`19` generation tests + `2` replay-only receipt tests = `21` unit tests, zero floating-point AST nodes, `0` live trials claimed). | `py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py -v` |
| [`../evidence/preregistered_tabletop_harness_receipt.json`](../evidence/preregistered_tabletop_harness_receipt.json) | Deterministic execution and SHA-256 binding receipt for `preregistered_tabletop_harness.py`. | `py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py --write-receipt` |

---

## 2. Five-Phase Preregistered Custody Workflow & Wave-1 Hardening (`R1`–`R7`)

Aligned with [`EncounterTestimony.lean`](../../../lean4/Reasoning/EncounterTestimony.lean) (`DER-16571`), [`unified_experiment_protocol.md`](unified_experiment_protocol.md), [`sustained_witnessed_difference_program.md`](sustained_witnessed_difference_program.md), and [`antibody_catalog.md`](antibody_catalog.md):

1. **Phase 0 — Supplied `IssuedSchedule`, Canonical Row-Digest Recomputation & Arm Completeness (`compute_issued_schedule_digest`, `verify_issued_schedule`):**
   - `issue_synthetic_schedule(arm, block_id, expected_speaker, expected_event, multiples, min_pairs_per_cell)` constructs an `IssuedSchedule` fixing `schedule_id`, `schedule_digest`, `arm`, `protocol_id`, `expected_speaker`, `expected_event`, `block_id`, `planned_slots >= 2`, `declared_fallbacks`, `planned_held_out_cells` (`min_pairs_per_cell >= 2`), `planned_report_cells`, and `rows` carrying exact slot indices and arm-condition payloads.
   - `verify_issued_schedule` (`verifyIssuedSchedule` in Lean) forbids empty schedule rows (`len(rows) == 0` / `issuedRows = []`) across all three arms (`regression_r7_empty_schedule_rows_rejected_all_three_arms`, `R7`), recomputes `compute_issued_schedule_digest(schedule)` (`computeIssuedScheduleDigest`) deterministically over the issued rows (`verifyIssuedSchedule_rejects_digest_mismatch`), verifies per-slot salts, and derives the expected arm conditions strictly from `schedule.rows` (`M-ORB-PAD` covering all `8` distinct `(h, b, d) in {-1, +1}^3` cases so condition-cloning fails closed even if rehashed, `regression_r6_m_orb_pad_schedule_condition_cloning_rejected`, `R6`; `C-RIM-FRESH` covering both live/occluded and bright/dim rim conditions; `SD-04B` covering multi-slot pre/post coupling-shift and blinded replay rows, `R1`).
2. **Phase 1 — Full-Tuple Anchor Digest Recomputation & `cannotTell` Denominator Retention (`verify_slot_seal_against_schedule`, `unseal_scheduled_response`):**
   - Prior to outcome review (`commitTick < reviewTick`), `compute_commitment_digest` frames the full 10-field tuple `(schedule_id, schedule_digest, arm, speaker, event, block_id, slot_id, commit_tick, salt, answer)` (`frameCommitmentTuple_injective_metadata` in Lean) under HMAC-SHA256.
   - During verification, the gate checks `(speaker, event, block_id, slot_id)` directly against `IssuedSchedule` AND recomputes both the expected per-slot salt and the full-tuple commitment digest. Mutating `speaker`, `event`, `block_id`, or `salt` while leaving old digest bytes intact fails closed (`regression_r2_anchor_metadata_mutation_same_digest_rejected`, `R2`).
   - **Valid `cannotTell` retained in denominator (`R3`):** While binary `unsealAttribution` maps `.cannotTell` to `none` (undecided binary attribution per `DER-16571`), `unsealScheduledResponse` admits validly pre-review sealed and readback-confirmed `.cannotTell` responses as `.undecidedCannotTell` (`RESP_UNDECIDED_CANNOT_TELL`), retaining them in the full scheduled denominator `N = plannedSlots` and scoring `0` binary hits (`regression_r3_valid_cannotTell_accepted_and_retained_in_denominator`), whereas dropping a `cannotTell` slot fails `AB-PHYS-09` and retrospective `.noticedLater` is rejected.
3. **Phase 2 — Scheduled-Slot Completeness & Missed-Click Fallback Gate (`AB-PHYS-09`, `postselectionFree`):**
   - `postselectionFree` (`postselectionFree_rejects_dropped_or_gap`, `Opponent.wrong_denominator_rejected`, `Opponent.incomplete_rows_rejected`, `Opponent.missed_click_postselection_rejected`) requires `issuedSlots = schedule.plannedSlots >= 2`, `recordedSlots = issuedSlots`, contiguous slot IDs `0 .. issuedSlots - 1` without gaps or duplicates, and every non-click mapped to `schedule.declaredFallbacks`.
4. **Phase 3 — Per-Cell Conditional Zero-Covariance (`n >= 2`, `R4`) & Multi-Condition Report-Cell Gate (`>= 2` Conditions, `R5`):**
   - **Per-cell `AB-PHYS-13` covariance (`pairedZeroCov`, `scheduledHeldOutCovGate`):** Requires every planned held-out stimulus cell in `schedule.planned_held_out_cells` to contain at least `minPairsPerCell >= 2` paired observations satisfying `N * sumAB = sumA * sumB`. Both empty lists (`N = 0`) and singletons (`N = 1`, where `1 * (a * b) = a * b` holds trivially) fail closed (`regression_r4_singleton_residual_pair_rejected`, `regression_r4_singleton_cell_submission_rejected`, `R4`).
   - **Multi-condition within-cell constant-rate check (`conditionedCellNoLeakageGate`, `within_cell_pad_leakage_zero`):** Requires every planned report cell in `schedule.planned_report_cells` to be inhabited by **at least `2` distinct observed upstream conditions** with identical outcome/ballot rate across those conditions, rejecting 1-condition-per-cell degeneracies (`regression_r5_single_condition_cell_universal_rejection`, `regression_r5_single_condition_per_cell_submission_rejected`, `R5`).
5. **Phase 4 — Combined Entry Point with Row-Derived Arm Gates & Dry-Run Firewall (`TrialArmGate`, `dryRunTrialArmGate`):**
   - `TrialArmGate` (`trial_arm_structural_gate`) calls `verify_issued_schedule(schedule)` and derives arm-specific expected cases directly from `schedule.rows` (`derive_orb_pad_cases_from_rows`, `derive_rim_reference_trace_from_rows`, `derive_sd04b_shift_plan_from_rows`): `M-ORB-PAD` requires all `8` counterphase `(h, b, d)` cases (`R6`), `C-RIM-FRESH` runs `c_rim_word_gate` against the row-derived word trace, and `SD-04B` requires a non-missing `sd04b_replay_rows` passing `sd04b_replay_gate` against the row-derived shift plan (`regression_r1_sd04b_singleton_self_declared_no_replay_rejected`, `R1`), rejecting empty schedule rows on every arm (`R7`).
   - `dryRunTrialArmGate` (`dry_run_trial_arm_gate`) appends `liveTrialsClaimed = 0` (`dryRunTrialArmGate_iff_and_live_block`).

---

## 3. Explicit Task, Comparison Class, and Score / Cost Specifications

1. **`DER-16571` Refined-Packet Proxy Ceiling (`der16571_proxy_disagrees_and_answer_recovery`)**
   - **Task:** Match `sealedAnswer4 i` across all `4` trials `i : Fin 4` sharing coarse cue/latch/tally and refined pretrial `pulse4 : Fin 4 -> Fin 2`.
   - **Comparison class:** All `4` predetermined proxy maps `pred : Fin 2 -> Bool` factoring through `pulse4` vs joint records `withSealedAnswer4 i = (pulse4 i, sealedAnswer4 i)` appending the confirmed pre-review sealed answer.
   - **Score measure:** Exact trial matches out of `4` (`proxyHits4 pred = 2` for every `pulse4`-only proxy vs `4/4` trial-injective recovery under `withSealedAnswer4`).

2. **Scheduled-Slot vs. Coincidence-Postselected CHSH Score (`Opponent.missed_click_exact_counts`, `AB-PHYS-09`)**
   - **Task:** Satisfy `(outA != outB) == (x && y)` on the `8`-slot lossy local schedule `Opponent.schedule`.
   - **Comparison class:** Full-denominator scheduled logs under `Fallback.zero` (`8` rows) and `Fallback.fairTape` (`8` rows) vs double-click coincidence filtering `retainedLog` (`4` rows).
   - **Score measure:** Winning-slot fraction `wins rows / rows.length` (`6/8 = 3/4` on both full-denominator controls vs `4/4 = 1` under missed-click postselection; and `S_all = 3/2` vs `S_post = 4` at `1/4` coincidence on `GR-POST`).

3. **`C-RIM-FRESH` Initial-Word Trace Integrity (`Opponent.initial_word_exact_counts`, `CH-01`)**
   - **Task:** Measure initial-word code `2` incidence on the `4`-trial trace `Opponent.firstTrace`.
   - **Comparison class:** Unaltered scheduled trace (`4` rows) vs initial-word postselection (`selectedWords`, `2` rows) and retrospective word substitution (`substitutedWords`, `4` rows).
   - **Score measure:** Hit fraction `wordHits rows / rows.length` (`2/4 = 1/2` on `firstTrace` vs `2/2 = 1` under filtering and `4/4 = 1` under substitution, both rejected by `wordGate`).

4. **`SD-04B` Blinded Replay vs. Early-Cue Leakage & Active Recalibration (`Opponent.yoked_replay_exact_counts`)**
   - **Task:** Forecast the unannounced sign-shift tick at `forecastTick = 5` across the `4`-trial balanced plan `shiftPlan`, and predict post-shift pad slope `b_after` across `4` `(shift_sign, b_orig)` pairs.
   - **Comparison class:** Blinded yoked replay (`blindRows`, `earlyCueCount = 0`) vs cue-leaking yoked lane (`yokedRows`, exposing `shiftTick` at `firstCueTick = some 4`, rejected by `replayGate`), and active 2-probe recalibration vs blinded passive pre-shift transcript replay.
   - **Score measure:** Exact shift-tick hits (`2/4` blinded vs `4/4` leaked) and post-shift slope accuracy (`4/4 = 1` active vs `2/4 = 1/2` blinded passive).

---

## 4. Offline Verification & Receipt Replay Commands

```powershell
# 1. Verify off-context multi-model swarm receipt parity
py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m5_tabletop_seal_harness_swarm_receipt.json

# 2. Direct standalone Lean 4.33.0 kernel check (do NOT run lake build)
lean experiments/chalmers/lean4/PreregisteredTabletopSeal.lean

# 3. Generate / verify exact zero-float M5 tabletop harness receipt and run all 21 synthetic dry-run tests
py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py --write-receipt
py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py -v
```

---

## 5. Four-Point Claim Hygiene Summary

1. **What this guide and harness support:** Within the declared finite types, exact integer/rational arithmetic (`int`, `bool`, `Fraction`), and SHA-256 commitment framing against a supplied `IssuedSchedule`, [`PreregisteredTabletopSeal.lean`](../lean4/PreregisteredTabletopSeal.lean) (`37` public Lean `4.33.0` theorems: `24 []`, `12 [propext]`, `1 [Quot.sound]`, `0 Classical.choice`, `0 sorryAx`) and [`preregistered_tabletop_harness.py`](../code/python/preregistered_tabletop_harness.py) (`21` offline unit tests including `test_semantic_mutants_rejected` and regressions `R1`–`R7`, zero floating-point AST nodes) check row-level `schedule_digest` recomputation and `8`-case `M-ORB-PAD` completeness (`R6`), non-empty schedule row enforcement across all three arms (`R7`), `IssuedSchedule`-bound full-tuple anchor digest recomputation (`R2`), valid `cannotTell` denominator retention (`R3`), `AB-PHYS-09` scheduled-slot completeness, `AB-PHYS-13` per-cell `n >= 2` zero-covariance (`R4`), `>= 2`-condition report-cell constant-rate checks (`R5`), mandatory `SD-04B` replay-trace validation (`R1`), and the `liveTrialsClaimed = 0` dry-run firewall.
2. **What they do not support:** Synthetic dry-run fixtures, deterministic public HMAC keys, and checks against an already supplied `IssuedSchedule` supply **zero** human psychophysical evidence, **zero** relativistic or quantum hardware data (`0` live human trials and `0` live hardware trials executed), and **do not establish independently hardware- or clock-anchored live schedule issuance prior to review**, which remains open. Sample linear covariance zero within planned cells does not test full higher-moment independence, and software readiness does not upgrade [`CH-01`](../paper_claim_ledger.md#ch-01), [`QP-03`](../paper_claim_ledger.md#qp-03), [`SD-04B`](../paper_claim_ledger.md#sd-04b), or [`GR-08`](../paper_claim_ledger.md#gr-08) beyond `EMPIRICAL_HYPOTHESIS`.
3. **The narrowest defensible claim:** On the declared terms (`Terms`, `supplies_terms`, `holds_on`), given a supplied `IssuedSchedule`, the M5 tabletop software gates deterministically admit well-formed synthetic dry-run blocks (including validly committed `cannotTell` responses in the scheduled denominator) while rejecting the documented retrospective-seal, mutated-anchor-metadata (`R2`), condition-cloned (`R6`), empty-schedule-row (`R7`), self-declared-1-slot/missing-replay (`R1`), missed-click-postselection, singleton-cell (`R4`), single-condition-cell (`R5`), shared-sign-covariance, initial-word-filtering, early-cue-leakage, and nonzero-live-trial-count counterexamples offline.
4. **The next test needed:** Keep [`CH-01`](../paper_claim_ledger.md#ch-01), [`QP-03`](../paper_claim_ledger.md#qp-03), [`SD-04B`](../paper_claim_ledger.md#sd-04b), and [`GR-08`](../paper_claim_ledger.md#gr-08) tagged `EMPIRICAL_HYPOTHESIS` until an independently hardware/clock-anchored live schedule issuer and human/laboratory protocol are registered and executed without postselection.
