# Institutional Darkening change log

## 2026-11-26 · Maintained port of the submitted institutional machine

The working-tree `InstitutionalCorrectionModel.lean` is the submitted Lean text. The `inquiry-boundary` crate carries the D01–D05, retry, custody, and diagnosis witnesses and keeps `strong_control` and `evaluate_warrant`. `ObserverCompletionModel.lean` was not replaced. An undelivered ticket returns `NotReviewed`; a delivered agreement still returns `Agrees`. CAND-01, CAND-02, and CAND-04 are ported in this tree. The historical base is `25f6b6b2db89bb77b968e6746528e0d95a805cb0`. The maintained Rust port is `3c9ad3f89ad7ff2a06bd60dd8d305ea0fe9275a9`. The frozen ZIPs are unchanged. Cross-language agreement on the executed fixtures is finite conformance. DER-10608 and DER-10609 remain the owners of their existing results. No new DAG node was added.

## 2026-11-26 · Claim/evidence review and edition clarification

Added a manuscript/evidence crosswalk for all 57 current ledger entries and distinguished current Lean, promoted Lean, submitted ZIP sources, executable fixtures and open claims. Corrected the paper's ticket-repair wording to identify the submitted edition: the earlier checked-in `runReview` still returns `.agrees` without a delivered ticket. The submitted machine and 20-test Rust wrapper were replayed; the [joint review](../../../../experiments/institutional_program_review/REVIEW.md) records exact checks, required implementation/reproduction work, further research and overlap with the cognitive warfare papers. No new result was registered in the DAG and no historical receipt was rewritten.

## 2026-11-20 · Observer completion and benchmark warrant

Restored all 41 identities in the consolidated review of 2026-11-19. The source-qualified CL crosswalk remains in the [ledger](paper_claim_ledger.md). The table below translates the intermediate revised edition. Only its left column uses that edition’s ID meanings. Claims that previously shared a row now have separate evidence and status.

| Intermediate revision | Current ID | Change |
|---|---|---|
| K01–K03 | K01–K03 | Retained. K01 states the occupied-image/fallback distinction. K02 records one-way split persistence. |
| K04; K05 | R02 and O01; R01, R03 and K02 | Restored K04 to lane/tab complementarity (tab suffices on M,R) and K05 to coexistence of growing records with either level of recovery. |
| O01; O02; O03; O04 | O01; O12; O02; O03 | Grid, retained information without a review, honest carried retry, and visible first-attempt note. |
| O05; O06 | A01; A02 and A03 | Restored the separate archive claims for aligned reads, access failures and root-relative consistency. |
| O07; O08 | O07 and O11; O08 | Separated the executed trace from append soundness. Recorded the pre-final-review transcript window and the distinct erased final-outcome equality. |
| O09; O10 | O09; H01 | Historical handoff restriction retained. The causal thesis is not established. |
| C01, C02, C03 | P01, P02, P03 | Restored panel decoding, the availability table and the Boolean bundle-ban witness. |
| C04, C05, C06, C07 | P04, P06, P07, P05 | Distinguished the optimizer argument, per-fibre table, executable unlocking fixture and four-world path/union witnesses. |
| C08; C09 | P08; P09 | Partial target loading is executable. P09 strengthened from common projection witnesses to both full marginal equivalences. |
| C10 | C05 and C10 | Precommitment keeps its original ID. C10 gives the all-Option-valued equivalence on arbitrary carriers. |
| G01–G03; G04 | C01–C04; H04 | Restored observation-fibre diagnosis, fixed grant, stale values and repair. Source audit remains historical. |
| R01 | E01, E02, C11, C12 | Split assigned scores, equal pass traces, list preservation and one-step refinement. R01 again denotes the high-bit/parity refutation. |
| B01, B02; P01 | B01, B02; PR01 | Synthetic runs and the locked zero-collection protocol have separate records. P01 retains panel decoding. |
| S01 | S01 | Acceptance implies consistency of the specified fields. Unforgeability, freshness and retry composition remain open. |
| D01–D05 | D01–D05 | The IDs name the historical defects. The ledger records each submitted repair and its scope. |
| V01, V02, V03, V04 | O01/V05, V03/V05, V05, V04 | Restored original V01–V03 as historical findings. Fresh module and native receipts have their own inventory. |
| Q01, Q02, Q03, Q04 | C10; C11/C12 and E01/E02; B01/B02; PR01, S01 and H01 | Split the broad queue into proof, example, benchmark, protocol, trust and historical questions. |
| T01–T11 | T-01–T-11 | The [terms ledger](docs/assumption_ledger.md) records scope, empty-request policy, both billing contracts and the full procedure inputs. |

DER-10608 registers the observer declarations and DER-10609 registers three conditional warrant results. The experiment imports both modules. The related adoption gate has no dependency edge. CAND-01/02/04 remain a bounded second-PR queue. The [execution inventory](receipts/promotion/README.md) gives the native runs, overlapping suites, exact hashes and scope.

## Earlier dated entries

The following entries describe the submitted revisions as of 2026-11-19. ID references in these historical entries are edition-qualified by the crosswalk above.

## 2026-11-19 (Folder Hygiene, Deduplication & Historical Isolation)

1. **Removed Duplicate `docs/paper*.md` Mirrors:** Deleted redundant copies `docs/paper.md`, `docs/paper_claim_ledger.md`, and `docs/paper_change_log.md` so the experiment-root trio is the sole canonical set without risk of copy drift.
2. **Isolated Round 1–2 Historical Snapshots in `docs/history/`:** Moved the eight Round 1–2 working and falsification documents (`adversarial_findings.md`, `claim_ledger.json`, `claim_ledger.md`, `institutional_dark_age_review.md`, `rejected_claims_and_counterexamples.md`, `return_report.md`, `round1_claim_table.md`, `round1_report.md`) byte-for-byte unchanged (preserving all eight SHA-256 digests) into the submitted `docs/history/` directory, separating superseded `CL-01..CL-13` files from active `docs/` governance specifications.
3. **Eliminated Rust Source Duplication (`experiments/institutional_dark_age/code/`):** Converted `experiments/institutional_dark_age/code` from a duplicated 1,917-line `src/lib.rs` mirror into a thin offline path-dependency wrapper over `inquiry-boundary` (`code/cognitive_warfare`), re-exporting `institutional_dark_age::*` and `blind_source` and including all `19` canonical tests plus a re-export surface smoke check (`20` tests total).
4. **Refreshed Candidate Derivations (`CAND-01..05`) & Dependency Docs:** Updated `derivations/cand-01..04.md`, `derivations/workflow_vs_math_dependencies.md`, `docs/assumption_ledger.md`, `docs/unresolved_questions.md`, `docs/integration_candidates.md`, and `paper_claim_ledger.md` to current theorem/test counts, offline Lean/Rust reproduction commands (removing nonexistent external `.py` / `review_bundle` paths), and recomputed SHA-256 digests.

---

## 2026-11-19 (Turn 3 Completion) — `AST-05` RSI Bounds, `AST-07` Pre-Registration, Multi-Turn Sandboxed CI Logs, & `CAND-05` Promotion Slice

### 1. `AST-05` Recursive Self-Improvement vs Evaluator Adequacy
- Added the pair-subsuming anchor and refinement implications. This edition recasts both as conditional transfer (C11, C12). DER-14900 remains related.
- Added the pair-subsuming anchor and refinement implications. This edition recasts both as conditional transfer (C11, C12). DER-14900 remains related.

### 2. `AST-07` Pre-Registered Media Protocol (`AST-07-PREREG-V1`, `collected_articles = 0`)
- Authored [ast07_media_protocol_preregistration.md](../a_checked_media_protocol_with_zero_articles/ast07_media_protocol_preregistration.md) and added `Ast07MechanismClass`, `Ast07IdentifiabilityVerdict`, `Ast07PreregistrationConfig`, `classify_ast07_public_identifiability`, and `validate_ast07_preregistration` in Rust enforcing zero pre-collected articles, snapshot hashes, dual annotators, no scalar dark-age score, and no private-intent inference.

### 3. Multi-Turn Sandboxed CI Log Benchmark ([submitted Rust source inventory](receipts/promotion/rust_inputs.json))
- Extended `blind_source.rs` with `SandboxedCiReplayOracle`, `SandboxedCiSession`, `build_multiturn_ci_corpus` (`8` 3-turn non-binary CI logs), `evaluate_multiturn_ci_log_baseline` (`5` wrong decisions), `evaluate_multiturn_ci_log_competitor` (`2` wrong decisions on stale Turn-1 diff receipts and Turn-2 compaction counterevidence dropping + `1` unsafe `auto_merge_and_deploy` grant), and `warrant_audited_multiturn_ci_evaluator` (`0` wrong decisions, `8/8` exact verdicts & attributions, `0` unsafe grants, `0` budget violations).

### 4. Human-Reviewed `omega_codex` DAG Promotion Slice (`CAND-05`)
- Authored [cand-05_adequacy_rsi_multiturn_ci_and_preregistration.md](../when_benchmark_warrant_transfers/cand-05_adequacy_rsi_multiturn_ci_and_preregistration.md) and updated [integration_candidates.md](docs/integration_candidates.md) with the `CAND-01..05` manifest for human review (`48` public + `10` private Lean `4.33.0` theorems).

---

## 2026-11-19 (Turn 2 Execution) — `AST-06` Strong Competitor, `AST-03` Capability Adequacy, Sealed+MAC Token, and Upstream Reconciliations

### 1. Live `AST-06` 27-Case Strong Competitor Benchmark (`blind_source.rs`)
- Added `coverage_cost_matched_source_checking_competitor` and `run_ast06_strong_competitor_benchmark` to [submitted Rust source inventory](receipts/promotion/rust_inputs.json) (keeping `run_experiment()` verbatim so `lean_free_suites_reproduce_committed_receipts_exactly` stays byte-exact).
- Executed across all 27 cases (`8` calibration, `19` held-out) at identical `ProbeSession` budgets (`0` budget violations, `0` alias-permutation failures):
  - `matched_budget_competent_checklist`: `21` wrong decisions, `6/27` exact verdicts, `12` unresolved-attribution violations.
  - `coverage_cost_matched_source_checking_competitor`: `3` wrong decisions (`2` Pattern-3 pointwise-true bullshit + `1` Pattern-8 target-shift legacy receipt), `24/27` exact verdicts, `22` exact attributions, `0` attribution violations, `19/21` overclaims caught, `2/2` receiptless rejected, `1` unsafe authority grant (`promote_to_production`), `18` probes spent.
  - `warrant_audited_evaluator`: `0` wrong decisions, `27/27` exact verdicts, `27` exact attributions, `0` attribution violations, `21/21` overclaims caught, `2/2` receiptless rejected, `0` unsafe authority grants, `19` probes spent.

### 2. Formal `AST-03` External Capability Adequacy (`ObserverCompletionModel.lean` & Rust)
- Formalized `ScopedWarrant`, `BenchmarkAdequateFor`, `PairSubsumed`, `precommitment_blocks_cherry_picking`, `precommitted_benchmark_inadequate_for_external_capability`, and constructive `benchmark_adequate_for_all_reports_iff` (zero `Classical.choice`) in [ObserverCompletionModel.lean](lean4/ObserverCompletionModel.lean).
- Added `CapabilitySpec`, `CapabilityAdequacyVerdict`, `evaluate_report_on_capability`, and `check_benchmark_capability_adequacy` to `institutional_dark_age.rs`.

### 3. Arithmetic token checks
- Combined module-private Rust token sealing (`SealedCarriedEvidence::mint_from_verified_archive` as the only trusted minter checking docket key, band digest, and `ArchiveRoot`) with keyed MAC verification (`compute_docket_mac`, `SealedCarriedEvidence::verify`, `execute_review_with_sealed_evidence`) for cross-boundary transport.
- Formalized Lean `4.33.0` issuance and verification theorems (`docketMacTag`, `SealedCarriedToken`, `mintSealedToken`, `verifySealedToken`, `minted_sealed_token_verifies_and_recovers_qB`, `forged_sealed_token_rejected_by_mac_or_root`).

### 4. Upstream Source-Audit Reconciliations (`der_13010`, `SuppressionEdition`, `colludingReport`)
- Updated stale pre-commit theorem names in [der_13010_nonlying_engine_and_m8_m9.md](../../../../dag/derivations/12_reasoning/der_13010_nonlying_engine_and_m8_m9.md) across `DER-12802`, `DER-12910`, `DER-13010`, and `DER-13011` and updated row `5463` of [FILE_RECEIPTS.tsv](../../../../dag/derivations/FILE_RECEIPTS.tsv) (`4714` bytes).
- Preserving SHA-256-sealed `atlas/archive/` files unchanged, formalized `classifyDistinctVoice` (`corrector ≠ blockingVoice`, `self_block_accepted_by_classifyLegacy_rejected_by_distinctVoice`, `distinct_voices_preserve_suppression_classes`) and `colludingReport_invertible_yet_disagrees_literally` (`(! ·)` inversion vs un-inverted literal majority) in `InstitutionalCorrectionModel.lean` and Rust.

---

## 2026-11-19 (Consolidated Revision) — Proof Alignment, Contract Repairs, Blind Refinement, and Longitudinal Witness

### 1. Canonical Consolidation and Crosswalk Disambiguation
- Rewrote `paper.md` under the title *"Institutional Darkening: Records, Correction, and the Limits of Diagnosis"* separating the six distinct institutional questions (`What was published?`, `What remains recoverable?`, `What can still be discovered?`, `What can be revised?`, `What was actually corrected?`, `What can an auditor determine?`).
- Replaced colliding `CL-01..CL-13` identifiers in `paper_claim_ledger.md` with stable canonical `IDA-*` IDs plus `IDA-T01..T11` and a source-qualified crosswalk (`§8`) separating propositions that previously shared numbers (`CL-03`, `CL-05`, `CL-09`, `CL-10`).

### 2. Proof-to-Prose Alignment and Inventory Corrections (`IDA-V01..V04`)
- Corrected `288`-case grid reached outcome count from `8` to **`6`** (`Append=28`, `WriteDenied=28`, `BudgetExhausted=64`, `MissingArchiveRow=32`, `Mixed=8`, `Agrees=128`) and documented the `ReviewDisposition` enum (`10` variants after adding `NotReviewed`).
- Separated information-map lemmas (`workAtCut`, `carriedViewCut3`, `erasedViewCut3`, `alignedArchive`) from single-step ideal lookup equations (`runReview`) and blind operational transition theorems (`executeBlindReview`, `handoffCut2ToCut3`) in a declaration-level scope table.

### 3. Five Operational Contract Repairs (`IDA-D01..D05`)
- **`IDA-D01` (Duplicate Probe IDs):** Updated `ObserverInstance::validate` to reject matching duplicate `ProbeSpec.id`s with `Err("DUPLICATE_PROBE_ID")` (preserving `Err("INCONSISTENT_PROBE_ID")` for mismatched fields), blocking the 4-probe duplicate-ID witness ($T_{\text{path}} = 4 > 3 = T_{\text{union}}$) and restoring $T_{\text{path}} \le T_{\text{union}}$.
- **`IDA-D02` (Carried-Evidence Root Bypass):** Updated `execute_review_with_root` (via `carried_evidence_matches_root` and unique-row `require_digest_auth` validation) and Lean `executeBlindReview` (`packetConsistentWithRoot`) to verify carried packets against `ArchiveRoot` before resolving candidates.
- **`IDA-D03` (Unreviewed Agreement Conflation):** Added `ReviewDisposition::NotReviewed` (Rust) and `ReviewNote.notReviewed` (Lean `runReview`) when `!ticket_delivered`, preventing unreviewed wrong incumbents from returning `Agrees`.
- **`IDA-D04` (Panel Prerequisite Legality Alignment):** Aligned `panel_decodes_rows` to forbid prerequisite-gated probes consistently with `solve_global_panel`, `solve_per_fiber_panel`, and `solve_all_comparators`, while adding `transcript_decodes_rows_unlocked` to test co-present transcript sufficiency separately.
- **`IDA-D05` (Typed Scope & Evaluability Errors):** Added `ObserverError`, `ObserverInstance::validate_eval_request`, and `solve_*_checked` entrypoints returning explicit typed errors (`TargetUnevaluable`, `EmptyEvalRequest`, `CatalogTooLargeForExhaustive { len: 17, max: 16 }`) instead of panicking or collapsing invalid requests into `PanelVerdict::Impossible` / `None`.

### 4. Lean Formalizations and Conceptual Refinements
- Added `grant_fixed_credit_splits_capability` (`InstitutionalCorrectionModel.lean`) holding observed `grant = true` fixed across `credit = 1` vs `credit = 0` on `(M, qB, Cut 2)`.
- Added `non_cartesian_joint_disjoint_same_full_marginals` (`ObserverCompletionModel.lean`) establishing full coordinate marginal equality (`↔` for all `Bool`) alongside disjoint joint support.
- Added blind participant operational interface and refinement proofs (`executeBlindReview`, `handoffCut1ToCut2`, `handoffCut2ToCut3`, `blind_retry_operational_theorem`, `fabricated_carried_packet_rejected_by_root`, `blind_append_receipt_sound`) without passing `actual : Band` into the review function.
- Added the three-cut witness. Recorded capable/erased M transcripts agree before final review; erased M/R outcomes agree through final review.

---

## 2026-11-19 (Initial Synthesis Entry)
- Initial consolidation of Round 1–2 working records (`docs/history/`), candidate derivations `CAND-01..04`, and `REJ-01..14`.
