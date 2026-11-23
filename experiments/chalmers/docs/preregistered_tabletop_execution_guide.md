# Preregistered Tabletop Custody & `DER-16571` Seal Execution Guide (`M5-Harness`)

**AuthorityEffect:** None.

**Scope & Epistemic Boundary:** This guide specifies the offline preregistration software, commitment-seal ordering, scheduled-slot completeness checks (`AB-PHYS-09`), and exact integer paired-error covariance checks (`AB-PHYS-13`) for the prospective tabletop arms [`QP-03`](../paper_claim_ledger.md#qp-03) (`M-ORB-PAD`), [`CH-01`](../paper_claim_ledger.md#ch-01) (`C-RIM-FRESH`), [`SD-04B`](../paper_claim_ledger.md#sd-04b) (unannounced display-coupling shift), and [`GR-08`](../paper_claim_ledger.md#gr-08). Every result in this slice holds on declared **terms** (`Terms`, `supplies_terms`, `holds_on`). **Exactly `0` live human trials and `0` live hardware trials have been executed.** [`CH-01`](../paper_claim_ledger.md#ch-01), [`QP-03`](../paper_claim_ledger.md#qp-03), [`SD-04B`](../paper_claim_ledger.md#sd-04b), and [`GR-08`](../paper_claim_ledger.md#gr-08) remain `EMPIRICAL_HYPOTHESIS`.

---

## 1. Consolidated Verification Artifacts & Off-Context Swarm Provenance

| Artifact | Role on Declared Terms | Verification Command |
| --- | --- | --- |
| [`../manifests/m5_tabletop_harness_manifest.json`](../manifests/m5_tabletop_harness_manifest.json) | `3`-packet off-context multi-model campaign specification (`fugu:fugu-ultra` proposer, `openai:gpt-6.2-sol` red-team opponent, `openai:gpt-5.4-mini` lexicon auditor). | Bound by SHA-256 in [`../evidence/m5_tabletop_seal_harness_swarm_receipt.json`](../evidence/m5_tabletop_seal_harness_swarm_receipt.json) |
| [`../evidence/m5_tabletop_seal_harness_swarm_receipt.json`](../evidence/m5_tabletop_seal_harness_swarm_receipt.json) | LF-normalized off-context swarm receipt (`3/3` packets `VERIFIED`, zero secret exposure). | `py -3.12 experiments/chalmers/code/python/run_chalmers_derivation_swarm.py --mode verify --receipt experiments/chalmers/evidence/m5_tabletop_seal_harness_swarm_receipt.json` |
| [`../lean4/PreregisteredTabletopSeal.lean`](../lean4/PreregisteredTabletopSeal.lean) | Standalone `import Init` Lean `4.33.0` module (`Chalmers.PreregisteredTabletopSeal`, `35` public theorems: `29 []`, `6 [propext]`, `0 Classical.choice`, `0 sorryAx`). | `lean experiments/chalmers/lean4/PreregisteredTabletopSeal.lean` |
| [`../code/python/preregistered_tabletop_harness.py`](../code/python/preregistered_tabletop_harness.py) | Stdlib-only exact `int`/`bool`/`Fraction` + `hashlib.sha256` HMAC commitment harness (`12` generation tests + `2` replay-only receipt tests = `14` unit tests, zero floating-point AST nodes, `0` live trials claimed). | `py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py -v` |
| [`../evidence/preregistered_tabletop_harness_receipt.json`](../evidence/preregistered_tabletop_harness_receipt.json) | Deterministic execution and SHA-256 binding receipt for `preregistered_tabletop_harness.py`. | `py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py --write-receipt` |

---

## 2. Five-Phase Preregistered Custody Workflow (`DER-16571`, `AB-PHYS-09`, `AB-PHYS-13`)

Aligned with [`EncounterTestimony.lean`](../../../lean4/Reasoning/EncounterTestimony.lean) (`DER-16571`), [`unified_experiment_protocol.md`](unified_experiment_protocol.md), [`sustained_witnessed_difference_program.md`](sustained_witnessed_difference_program.md), and [`antibody_catalog.md`](antibody_catalog.md):

1. **Phase 0 — Deterministic Block Schedule & Salt Generation (`generate_trial_block`):**
   - Before any session begins, `generate_trial_block(arm, block_id, multiples)` emits a deterministic trial schedule over exact integers (`(h, b, d) in {-1, +1}^3` across all `8` counterphase matched-movie cells on `M-ORB-PAD`, two-look viewing and `[o_0, o_0]` vs `[o_0, o_1]` occurrence schedules on `C-RIM-FRESH`, and balanced unannounced sign-shift ticks on `SD-04B`), per-slot SHA-256 salts, predeclared missed-click fallback tapes (`fair_fallback_xi_a`, `fair_fallback_xi_b` or `0`), and a block-level SHA-256 digest (`block_commitment_sha256`).
2. **Phase 1 — Pre-Review Salted HMAC-SHA256 Testimony Sealing (`seal_pre_review_account`, `sealGate`):**
   - Prior to outcome review or cross-booth unsealing (`commitTick < reviewTick`), each participant's first-person answer (`yes`, `no`, `cannotTell`, or `noticedLater`) is framed with length-prefixed `(speaker, event, commit_tick, answer, salt)` bytes and sealed under HMAC-SHA256 (`PreReviewSealAnchor`).
   - In [`PreregisteredTabletopSeal.lean`](../lean4/PreregisteredTabletopSeal.lean) (`sealGate_iff`, `unsealAttribution_some_iff`, `unsealAttribution_rejects_defects`, `Opponent.seal_violation_rejected`, `Opponent.retrospective_forgery_rejected`), `unsealAttribution` yields `some Bool` iff speaker and event match, `commitTick < reviewTick`, `sealedBeforeReview = true`, `confirmedAtReadback = true`, `commitMatchesReveal = true`, and `answer` is `.yes` (`some true`) or `.no` (`some false`). Equal-tick (`commitTick = reviewTick`), late-commit (`commitTick > reviewTick`), unsealed, unconfirmed, reveal-mismatched, payload-rehashed-against-anchor, `.cannotTell`, and retrospective `.noticedLater` submissions all evaluate to `none`. Both `.yes` and `.no` pass `TrialArmGate` (`isSome`), avoiding postselection on the reported answer polarity.
3. **Phase 2 — Scheduled-Slot Completeness & Missed-Click Fallback Gate (`AB-PHYS-09`, `postselectionFree`):**
   - `postselectionFree` (`postselectionFree_iff`, `postselectionFree_rejects_defects`, `Opponent.wrong_denominator_rejected`, `Opponent.incomplete_rows_rejected`, `Opponent.missed_click_postselection_rejected`) requires `0 < issuedSlots`, `recordedSlots = issuedSlots`, exact contiguous slot coverage `0 .. issuedSlots - 1` without gaps or duplicate slot IDs, and every non-click (`clicked = false`) mapped to an element of `declaredFallbacks` rather than dropped from the trial denominator.
4. **Phase 3 — Exact Cleared-Denominator Paired-Error Zero-Covariance Gate (`AB-PHYS-13`, `pairedZeroCov`):**
   - On held-out paired calibration trials per stimulus cell, `pairedZeroCov` (`zeroCovGate_iff_and_empty_guard`, `pairedZeroCov_iff`, `pairedZeroCov_rejects_empty_and_correlated`, `Opponent.nonzero_covariance_rejected`, `Opponent.paired_error_attack_rejected`) evaluates `0 < N` and the cleared-denominator integer identity `N * sumAB = sumA * sumB` with zero floating-point arithmetic, alongside `within_cell_pad_leakage_zero` checking constant `SAME` ballot rates across true pad signs `(z_A, z_B)` within each `(r_A, r_B)` report cell.
   - Note on scope: exact sample covariance zero (`N * sumAB - sumA * sumB = 0`) is a necessary moment condition blocking linear shared-sign report leakage (`r_i = Z * ell_i * k_i`, where `sumA = sumB = 0` individually yet `clearedCov = 192 != 0`), not a general test of full statistical independence.
5. **Phase 4 — Arm-Scoped Structural & Dry-Run Firewall (`TrialArmGate`, `dryRunTrialArmGate`):**
   - `TrialArmGate` binds `M-ORB-PAD -> QP-03`, `C-RIM-FRESH -> CH-01`, and `SD-04B -> SD-04B` (`TrialArm_protocol_bindings`, `TrialArmGate_iff`), plus `c_rim_word_gate` against initial-word filtering/substitution (`CH-01`) and `sd04b_replay_gate` against pre-forecast cue exposure (`SD-04B`).
   - `dryRunTrialArmGate` appends `liveTrialsClaimed = 0` (`dryRunTrialArmGate_iff_and_live_block`, `dryRunTrialArmGate_fixture_controls`), ensuring synthetic software verification never passes as live empirical data.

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

# 3. Generate / verify exact zero-float M5 tabletop harness receipt and run all 14 synthetic dry-run tests
py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py --write-receipt
py -3.12 experiments/chalmers/code/python/preregistered_tabletop_harness.py -v
```

---

## 5. Four-Point Claim Hygiene Summary

1. **What this guide and harness support:** Within the declared finite types, exact integer/rational arithmetic (`int`, `bool`, `Fraction`), and SHA-256 commitment framing, [`PreregisteredTabletopSeal.lean`](../lean4/PreregisteredTabletopSeal.lean) (`35` public Lean `4.33.0` theorems, `0 Classical.choice`, `0 sorryAx`) and [`preregistered_tabletop_harness.py`](../code/python/preregistered_tabletop_harness.py) (`14` offline unit tests including `test_semantic_mutants_rejected`, zero floating-point AST nodes) check pre-review seal ordering and readback confirmation (`DER-16571`), scheduled-slot denominator retention (`AB-PHYS-09`), cleared-denominator paired-error zero-covariance (`AB-PHYS-13`), initial-word trace completeness (`CH-01`), early-cue replay rejection (`SD-04B`), and the `liveTrialsClaimed = 0` dry-run firewall.
2. **What they do not support:** Synthetic dry-run fixtures, deterministic public HMAC keys, and formal gate predicates supply **zero** human psychophysical evidence and **zero** relativistic or quantum hardware data (`0` live human trials and `0` live hardware trials executed). Passing `pairedZeroCov` checks sample linear covariance zero rather than full higher-moment independence, and software preregistration readiness does not upgrade [`CH-01`](../paper_claim_ledger.md#ch-01), [`QP-03`](../paper_claim_ledger.md#qp-03), [`SD-04B`](../paper_claim_ledger.md#sd-04b), or [`GR-08`](../paper_claim_ledger.md#gr-08) beyond `EMPIRICAL_HYPOTHESIS`.
3. **The narrowest defensible claim:** On the declared terms (`Terms`, `supplies_terms`, `holds_on`), the M5 tabletop software gates deterministically accept well-formed synthetic dry-run schedules while rejecting the documented retrospective-seal, missed-click-postselection, shared-sign-covariance, initial-word-filtering, early-cue-leakage, and nonzero-live-trial-count counterexamples offline.
4. **The next test needed:** Keep [`CH-01`](../paper_claim_ledger.md#ch-01), [`QP-03`](../paper_claim_ledger.md#qp-03), [`SD-04B`](../paper_claim_ledger.md#sd-04b), and [`GR-08`](../paper_claim_ledger.md#gr-08) tagged `EMPIRICAL_HYPOTHESIS` until a human-subjects and laboratory/clock protocol is independently registered, executed with hardware-isolated keys and timestamps, and audited without postselection via `check_unified_package.py --verify-history`.
