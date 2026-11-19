# Separation of Workflow Dependencies vs Mathematical Dependencies

Prompt 2 §4 requires keeping **workflow dependencies** between model calls/executions strictly separate from **mathematical dependencies** between definitions, assumptions (terms), lemmas, propositions, and counterexamples. Running task `B` after task `A` never means "`A` proves `B`."

---

## 1. Workflow Dependencies (Execution & Tooling DAG)

```text
[Bundle Snapshot + omega_codex@40baab7b Snapshots]
   |--> [Bundle Replay: finite_checks.py -> structural match verified]
   |--> [UpstreamBaseline: Lean 4.33.0 lake build -> 14 jobs pass, {propext, Quot.sound}]
   |--> [AST-01 Call (gpt-6.2-astra, max)] --> [ast01.py isolated replay: 288 trials]
   |--> [AST-02 Call (gpt-6.2-astra, max)] --> [ast02.rs isolated replay: 3 tests]
   v
[AST-08 Call (gpt-6.2-astra, max, inspecting bundle + AST-01 + AST-02 + Round 1 replays)]
   |--> [run_ast08_falsifiers.py: reproduces iter/length bugs, blocked retry, dest leak, store poisoning, credit=0 collapse]
   |--> [cognitive_warfare::institutional_dark_age crate (independent-rust-checker/2): 5/5 tests, 288-grid + ArchiveRoot + G/F/T x path/union matrix]
   |--> [Experiment Lean 4.33.0 modules: InstitutionalCorrectionModel (15 thms) + ObserverCompletionModel (9 thms), {propext, Quot.sound}]
   v
[REPAIR-01 Call (gpt-6.2-astra, max, inspecting AST-01/02/08 + actual falsifier & Rust receipts)]
   |--> [repair01_retry.py & repair01_plans.py isolated replays (exit 0) + verified Rust/Lean repairs]
   v
[Final verify_all.ps1 + Receipts -> Adjudication -> Candidate Derivations -> Return ZIP]
```

**Queued / Not Executed Workflows:** `AST-03`, `AST-05`, `AST-06` (live 27-case strong evaluator benchmark), and `AST-07` (`100`-article news-corpus pilot) remain `NOT_RUN` (`ROUND2_FOLLOWUP_STATUS.json`). Only the narrow archive-correspondence/access aspect of `AST-04` and pinned snapshot inspection of `AST-06` were pulled into `REPAIR-01` and local `40baab7b` verification.

---

## 2. Mathematical Dependencies (Definitions, Terms, Theorems & Counterexamples)

Every surviving proposition depends **solely** on explicit axioms/terms (`S0_lean_core_host`, finite carrier `K`, question family `Q`, port/probe interface specifications, and writer grants) and canonical upstream theorems at `dbccpage/omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`. No node depends on which LLM call noticed it first.

```text
Upstream Core (omega_codex@40baab7b):
  - InstitutionsCore.recoverable_iff_fiber_constant, side_recovery_iff, profile_recoverable_iff
  - Papers009to014.{FiberConstant, HasReportDecoder, non_warrant_of_split_fiber, empty_family_inconsistent,
                    duplicated_witnesses_cannot_resolve_split_fiber, missing_write_access_is_not_suppression}
  - ReportClosure.{closure_iff, residue_iff, indicator_sharp, combined_reports}
  - AdaptiveQueries.{feasible_iff_plan, timed_feasible_split, example_*, permitted_plan_equal_on_indistinguishable}
  - CheckedArchive.{append_checked_iff, recall_checked_iff}
  - InquiryBoundary.{second_not_old_definable, present_can_be_invalid}

Dependent Experiment Extensions:
  1. [T-02, T-03, finite carrier H={L,M,R}] + non_warrant_of_split_fiber + Papers009to014.missing_write_access_is_not_suppression
       |==> Witnessed False Issuance, Revision Append, Write-Denial & Budget/Missing/Mixed Separation (`InstitutionalCorrectionModel.hStar_M_cut2_separation_of_statuses`)
       |==> Carried Paid-Read Retry across Write-Denied Handoff vs Erased-Evidence Impossibility (`Decisive Rust + Lean Retry Theorem`)
  2. [T-05, aligned key vs stripped/swapped key vs PortKind.Denied] + recoverable_iff_fiber_constant
       |==> Three-Way Archive Separation: Missing Data != Broken Key Correspondence != Denied Access (`InstitutionalCorrectionModel.archive_three_way_separation`)
  3. [T-02..T-07, non-adaptive legal subsets F, finite K] + side_recovery_iff / listLookupDecoder
       |==> Weighted Set-Cover Characterization of Panel Completion + Two-Case Strict vs SignedOff Minimal Split + Ban-Induced Impossibility without Uniformly Bad Pair (`ObserverCompletionModel`)
       |==> Strict Hierarchy Separation: Global Panel (Impossible on per_fiber fixture / 3 on 4-world) vs Per-Initial-Fiber Panel (1) vs Adaptive Tree (2 on 4-world; prerequisite-unlocking vs simultaneous panel) + Partial-Target Decoupling
  4. [T-09, T-10, varying credit or stale retained fields] + InquiryBoundary.present_can_be_invalid + recoverable_iff_fiber_constant
       |==> Limitation on Unconditional Capability Diagnosis (`capability_diagnosis_indistinguishable_from_public_sort`, credit=0 collapse, StaleKeep counterexample) & Strict Separation from Interface Repair
```
