# CAND-04: Capability Diagnosis Limits, Value Staleness & Repair-vs-Diagnosis Separation

**Classification:** Limitation & Epistemic Boundary Derivation (Counterexamples + Scope Theorem)  
**Target Domain:** `InquiryBoundary.lean` (`present_can_be_invalid`), `Papers009to014.lean`, `InstitutionalCorrection.lean`  
**Evidence Status:** `[FORMALLY CHECKED]` (`InstitutionalCorrectionModel` `3` dedicated Lean theorems + `institutional_dark_age::test_case7...` + `run_ast08_falsifiers.py` + `REPAIR-01` §2.2 explicit concession)

---

## 1. Exact Objects and Types

- **Two-Mode Institutional Diagnosis Models:**
  1. *Grant-Register Audit (`AST-01` family):* tuple `(band in {M, R}, credit in {0, 1}, grant in {false, true})` at Cut 2 (`work = Sort(Regular)`, `q = qB`, incumbent `0`, `port = Tab`). Observables:
     - Public sort output `(key, cut=2, lane)`
     - Single-attempt private disposition + final `book` (`budget_exhausted` at `[0]` vs `write_denied` at `[0]` vs `append` at `[0,1]`).
  2. *Schema-Inventory Retention (`AST-02` `Keep` / `StaleKeep` / `Drop`):* configs over `{M = "red", R = "blue"}` for target `q_red(x) = [token(x) == "red"]`, incumbent `0`, `writer = true`, `budget in {0, 1}`:
     - `Keep`: schema has retained token field AND payload matches current `"red"` on `M`.
     - `StaleKeep`: schema identically reports `"has_token_field = true"`, yet retained payload holds stale `"blue"` on `M`.
     - `Drop`: schema has no retained token field (`Missing`), falling back to `live_read = Some("red")` iff `budget > 0`.

---

## 2. Assumptions / Terms

- **T-01 (`CHOSEN`):** Lean `4.33.0` core `{propext}` and offline Rust exact checks.
- **T-09 (`CHOSEN`):** Public Cut-2 sort lane maps `M` and `R` to the same observable `.regular` lane.
- **T-10 (`OWED` when claiming general capability diagnosis):** Unconditional diagnosis from a grant register or schema flag requires auxiliary terms (`credit >= 1`, present archive row, valid port, non-stale value fidelity) that are **not** observable from the grant register or schema inventory alone.
- **T-11 (`OWED`):** Any extrapolation from finite fixture failure modes to cognition, intent, or real-world institutional error distributions.

---

## 3. Quantified Statement

1. **Public Sort Underdetermination (`capability_diagnosis_indistinguishable_from_public_sort`):**
   On `{M, R}`, the Cut-2 public lane projection `sortOfBand` assigns `.regular` identically across three operationally distinct configurations: writable active desk (`[false, true]`), grant-blocked desk (`[false]`), and blind zero-budget desk (`[false]`). Thus public sort output does not separate operational capability.
2. **Grant-Register Collapse Under Varying Credit (`credit_zero_defeats_grant_only_diagnosis`):**
   When `credit = 0` at Cut 2 (`h* = M`, `qB`, incumbent `0`), BOTH `grant = true` and `grant = false` yield `BudgetExhausted` and final book `[0]` identically (`pubView M = pubView R`, zero write discrepancy reached). Therefore, grant-register inspection alone (`grant` bit without `credit > 0`) does not determine operational correction capability across varying `credit`.
3. **Schema-Inventory Collapse Under Value Staleness (`stale_keep_refutes_schema_diagnosis`):**
   `Keep` and `StaleKeep` share identical schema metadata (`has_token_field = true`) and identical `budget = 0`, yet `execCorrector Keep = [false, true]` while `execCorrector StaleKeep = [false]` (`agrees` falsely on `"blue"`). Thus schema inventory alone fails to separate working correction from stale silent failure (`InquiryBoundary.present_can_be_invalid`).
4. **External Intervention Repairs vs Diagnosis (`Drop` + `live_read`):**
   Supplying external `live_read = Some("red")` at `budget = 1` converts `Drop` output `[0]` into `[0, 1]` (`append`), yet leaves prior retention indistinguishable (`Keep` vs post-repair `Drop`). Fixing an error by injecting external data shows post-repair sufficiency on that trial, not prior institutional custody (`diagnosis ≠ repair`).

---

## 4. Proof or Construction

- **Lean `4.33.0` (`Experiment.InstitutionalCorrectionModel`):**
  - `capability_diagnosis_indistinguishable_from_public_sort`: checks `pubSort .M = pubSort .R` while `execStatus .M cWritable ≠ execStatus .M cWriteBlocked` and `execStatus .M cWritable ≠ execStatus .M cBlind`.
  - `credit_zero_defeats_grant_only_diagnosis`: checks `runCut2 .M 0 true = runCut2 .M 0 false` (both `(.budgetExhausted, [false])`) despite `runCut2 .M 1 true = (.append, [false, true])` vs `runCut2 .M 1 false = (.writeDenied, [false])`.
  - `stale_keep_refutes_schema_diagnosis`: checks `hasTokenField keepCfg = hasTokenField staleKeepCfg = true` while `execCorrector keepCfg = [false, true]` and `execCorrector staleKeepCfg = [false]`.
- **Rust (`institutional_dark_age::test_case7_capability_diagnosis_vs_repair_and_staleness`) & Python (`run_ast08_falsifiers.py`):**
  - Reproduces identical `book` and `BudgetExhausted` for `(grant=true, credit=0)` vs `(grant=false, credit=0)`, and confirms `Keep = (Some(1), "append")`, `StaleKeep = (Some(0), "agrees")`, `Drop(0) = (None, "budget_exhausted")`, `Drop(1, live=Red) = (Some(1), "append")`.

---

## 5. Independent Check & Reproduction Command

```powershell
Set-Location c:\Users\a343o\source\repos\omega_codex
lake env lean experiments/institutional_dark_age/lean4/InstitutionalCorrectionModel.lean
lake env lean experiments/institutional_dark_age/lean4/ObserverCompletionModel.lean
Set-Location c:\Users\a343o\source\repos\omega_codex\code\cognitive_warfare
$env:CARGO_INCREMENTAL="0"; $env:CARGO_PROFILE_DEV_DEBUG="0"; cargo test --offline --test institutional_dark_age
python experiments/institutional_dark_age/runs/python_replays/run_ast08_falsifiers.py
```

Observed results: Lean exits `0` (`propext` only on all 3 theorems); `test_case7_capability_diagnosis_vs_repair_and_staleness` passes in `code/cognitive_warfare` (`institutional_dark_age`); `run_ast08_falsifiers.py` exits `0`.

---

## 6. Failure Boundaries & Negative Controls

- **Unconditional Diagnosis Refuted (`REJ-10`, `REPAIR-01` §2.2):** Whenever `credit` or retained-value freshness varies outside controlled pairwise terms `T-10`, static config flags (`writer_grant`, `has_token_field`) fail to separate operational capability.
- **Controlled Conditional Scope:** Only when all auxiliary terms are pinned (`credit >= 1`, present aligned archive row, non-barred port, non-stale token fidelity) can grant-flag differences correlate cleanly with `Append` vs `WriteDenied`.

---

## 7. Novelty Audit Against `dbccpage/omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`

- **Reuses from `40baab7b`:** `InquiryBoundary.present_can_be_invalid` (syntactically well-typed retained content can still be wrong/stale) and `Papers009to014.missing_write_access_is_not_suppression`.
- **Genuine finite delta beyond `40baab7b`:** Gives the sharp operational counterexamples tying `InquiryBoundary.present_can_be_invalid` (`StaleKeep`) and unmonitored auxiliary gates (`credit = 0` grant collapse) directly to refuting unconditional static-flag/register diagnosis, explicitly isolating repair interventions from prior capability tests.

---

## 8. Workflow vs Mathematical Dependency Note

`AST-01` and `AST-02` initially framed grant/schema capability tests too broadly; `AST-08 ADV-10` produced the `credit=0` and `StaleKeep` falsifiers, and `REPAIR-01` §2.2 conceded unconditional diagnosis explicitly. All formal proofs in `InstitutionalCorrectionModel` depend purely on finite definitions (`T-01, T-09, T-10`).
