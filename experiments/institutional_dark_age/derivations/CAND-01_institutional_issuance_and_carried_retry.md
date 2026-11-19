# CAND-01: Witnessed Institutional Correction & Carried-Evidence Retry Across Denial

**Classification:** Operational Candidate Extension (Concrete Bounded Witness + Finite Separation)  
**Target Domain:** Paper `100` (`InstitutionalCorrection.lean`) / `CheckedArchive.lean` / `Papers009to014.lean`  
**Evidence Status:** `[FORMALLY CHECKED]` (Lean `4.33.0` core `15` theorems in `InstitutionalCorrectionModel`, Rust `code/cognitive_warfare` (`institutional_dark_age`) test suite, and `repair01_retry.py`)

---

## 1. Exact Objects and Types

- **State carrier & questions (`Fin 3 = {L, M, R}`):**
  - `Band ::= L | M | R`
  - `Lane ::= fast | regular` (`laneOf L = fast`, `laneOf M = regular`, `laneOf R = regular`)
  - `TabVal ::= Main | Annex` (Lean `tabOfBand : Band → Bool` with `tabOfBand L = true`, `tabOfBand M = true`, `tabOfBand R = false`; Rust `Band::tab(L) = TabVal::Main`, `Band::tab(M) = TabVal::Main`, `Band::tab(R) = TabVal::Annex`), partitioning `{L, M}` from `{R}` so that `Tab` alone leaves `{L, M}` unresolved at Cut 3 while `Sort(regular)` (`{M, R}`) + `Tab(Main)` (`{L, M}`) isolates `{M}` at Cut 2.
  - `qA, qB : Band → Bool` with `qA = (true, false, false)` and `qB = (false, true, false)` on `(L, M, R)`.
  - Initial cover form at `rev = 0`: `cover_tick = false` (`0`), matching `qA(M) = false` yet falsified by `qB(M) = true`.
- **Sequential desk state & interface objects:**
  - `WorkPayload ::= Intake(Band) | Sort(Lane) | Sealed` (corresponding to Cuts `1, 2, 3`)
  - `RevisionRow := { key, q, rev, parent : Option Nat, writer, bit : Bool, linked_digest : u64 }`
  - `PaidEvidence ::= None | TabRead(cut_key, tab, lane_seen) | BandRead(cut_key, band)`
  - `PortKind ::= Tab | BandPort | Denied`
  - `Mail` (repaired `repair01_retry.py`): injective sealed transport token binding `(key, cut1_ref, payload_tag, value, mac)` under a private clerk MAC key, carrying verified `(lane, tab)` across Cut 2 `writeDenied` -> Cut 3 `handoff`.
  - `ArchiveRoot` (`_root`): separately protected issuance pin mapping `slot_key -> docket_digest(key, true_band)`.
  - `ReviewDisposition ::= Agrees | Append | WriteDenied | BudgetExhausted | MissingArchiveRow | BrokenCorrespondence | AccessDenied | Mixed | Conflict`
  - Destinations: write-only attempt-1 denial sink (`audit_sink`) and constant Cut-3 closing destination `"closing"`.

---

## 2. Assumptions / Terms

- **T-01 (`CHOSEN`):** Lean `4.33.0` core host (`{propext, Quot.sound}` only; zero `Classical.choice`, zero `sorry`) and offline `std`-only exact integer/Boolean Rust verification.
- **T-02 (`CHOSEN`):** Finite carrier `{L, M, R}` with injective `(Lane, TabVal)` reconstruction (`(b.lane(), b.tab())` / `(sortOfBand b, tabOfBand b)` determines `b`).
- **T-05 (`CHOSEN`):** Protected issuance root `ArchiveRoot` external to mutable archive rows + injective `Mail` container with authentic MAC tag across Cut 2 -> Cut 3 handoff.
- **T-06 (`FORCED UNDER STATED TERMS`):** Strict blind clerk isolation (`REF` / true `band` is never read directly from world index; decisions read only `WorkPayload`, `book`, `credit`, `writer_grant`, `Mail` / `carried_evidence`, and keyed archive lookups).
- **T-08 (`CHOSEN`):** Append-only `book` (`[0] -> [0, 1]`) with `writer_grant = true` required only on mutation (`bit != head.bit`); agreeing updates return `Agrees` at `0` write cost.
- **OWED outside slice:** Cryptographic PKI signatures across distrusted hosts, wall-clock expiration of carried `Mail`, and population-level historical claims (`REJ-13`).

---

## 3. Quantified Statement

1. **Coarsening `2 -> 1 -> 0` Chain Minimality (`institutional_dark_age::find_210_chain_size`, Lean `InstitutionalCorrectionModel`):**
   There exists no `3`-stage coarsening on `< 3` states recovering `2`, `1`, `0` distinct non-constant Boolean questions (`min_chain_size1 = false`, `min_chain_size2 = false`), while `|Band| = 3` realizes `(cut1 -> 2, cut2 -> 1, cut3 -> 0)`.
2. **Unticked Default Consensus & Operational Grid Separation:**
   With initial `book = [0]` and `h* = M, q = qB`, the `288`-state grid (`|Band|=3 x |Q|=2 x |Cut|=3 x |Credit|=2 x |Port|=2 x |Grant|=2 x |Present|=2`) separates cleanly into `Append = 28`, `WriteDenied = 28`, `BudgetExhausted = 64`, `MissingArchiveRow = 32`, `Mixed = 8`, `Agrees = 128`, keeping `h* = M, Cut 2` operational failure modes distinct under identical incumbent `[0]`.
3. **Carried-Evidence 2-Attempt Retry vs Erased Negative Control:**
   On `K = {M, R}`, `q = qB`, incumbent `0`:
   - *Attempt 1 (Cut 2, `credit = 1`, `grant = false`, `port = Tab`, constant closing dest later):* spends `1` read (`reads_charged = 1`), detects `M` discrepancy vs `R` agreement, writes `WriteDenied` to the write-only audit sink (`book = [0]`), and binds `Mail(tab, lane)` into `carried_evidence`.
   - *Handoff (`advance_to_cut3`, `credit = 0`, `grant = true`):* branches cleanly before Attempt 2.
   - *Attempt 2 with intact `Mail`:* spends `0` additional archive reads (`reads_charged = 1`), recovers `M -> Append [0, 1]` vs `R -> Agrees [0]` with constant Cut-3 `dest = "closing"`.
   - *Pre-retry Erased Negative Control (`Mail = None` before Attempt 2):* produces identical Cut-3 views (`work = Sealed`, `carried_evidence = None`, `book = [0]`) across `{M, R}` (`¬ HasReportDecoder erasedViewCut3 qB`) and fails uniformly with `BudgetExhausted` on `[0]`.

---

## 4. Proof or Construction

- **Lean `4.33.0` (`Experiment.InstitutionalCorrectionModel`):**
  - `witness_band_M_falsifies_unticked_B`, `cut1_recovers_both`, `cut2_recovers_A_splits_B`, `cut3_splits_both`, `cut2_plus_tab_recovers_B`, `cut3_plus_tab_still_obstructs_both` verify the exact `3`-state coarsening lattice and tab completion.
  - `hStar_M_cut2_separation_of_statuses` checks distinct disposition codes across operational configurations on fixed `(h* = M, qB, Cut 2)`.
  - `retry_carries_tab_across_denial_and_erased_fails` and `pre_retry_handoff_branch_and_leaked_note_separation` check that `carriedViewCut3` factors `qB`, `firstAttemptDeniedNote` distinguishes `M` and `R` only if leaked to the clerk (hence requiring a write-only sink), and `erasedViewCut3` splits `M` and `R` under `¬ Papers009to014.HasReportDecoder`.
- **Rust (`code/cognitive_warfare` (`institutional_dark_age`)) & Python (`repair01_retry.py`):**
  - `execute_review_with_root` implements the blind state machine without reading `actual` directly, checks the `288`-grid partition, and branches pre-retry between `carried` (`[0,1]` vs `[0]`) and `erased` (`BudgetExhausted` with identical Cut-3 observations across `M` and `R`).
  - `repair01_retry.py` enforces constant Cut-3 `dest = "closing"` and rejects forged or cross-docket `Mail` fields (`BadBasis`).

---

## 5. Independent Check & Reproduction Command

```powershell
# Lean 4.33.0 core check
Set-Location c:\Users\a343o\source\repos\omega_codex
lake env lean experiments/institutional_dark_age/lean4/InstitutionalCorrectionModel.lean
lake env lean experiments/institutional_dark_age/lean4/ObserverCompletionModel.lean

# Rust independent check
Set-Location c:\Users\a343o\source\repos\omega_codex\code\cognitive_warfare
$env:CARGO_INCREMENTAL="0"; $env:CARGO_PROFILE_DEV_DEBUG="0"; cargo test --offline --test institutional_dark_age --test institutional_dark_age --test papers_009_011

# Isolated REPAIR-01 Python replay (zero API keys)
python experiments/institutional_dark_age/runs/python_replays/repair01_retry.py
```

Observed results: Lean exits `0` (`15` theorems in `InstitutionalCorrectionModel`, `{propext, Quot.sound}` only); Rust passes all `institutional_dark_age` and `papers_009_011` tests (including `test_ast01_288_grid_and_case1_to_case6`, `test_ast08_carried_evidence_retry_and_erased_negative_control`, and `test_foreign_tab_read_on_sealed_docket_rejected_and_preserves_book`) and outputs `28/28/64/32/8/128`; `repair01_retry.py` exits `0` (`retry/archive checks passed`).

---

## 6. Failure Boundaries & Negative Controls

- **Conceded Round 1 flaws (`REJ-06`, `REJ-14`):** Round 1 `ast01.py` failed sequential `advance` (`ValueError: no handoff`), emitted copy duplicates `1, 2, 3`, and leaked Cut-2 lane via Cut-3 `dest`. All three are retired and excluded from `CAND-01`.
- **Negative Control 1 (Pre-retry erasure):** Removing `Mail` before Attempt 2 renders `M` and `R` indistinguishable (`erased_works[0] == erased_works[1]`, `BudgetExhausted`).
- **Negative Control 2 (Missing grant at Cut 3):** Even with valid `Mail`, `writer_grant = false` still ends at `WriteDenied` (`[0]`) for `M`.
- **Negative Control 3 (Attempt-1 note leakage):** If attempt-1 `write_denied` audit note were exposed to the Cut-3 clerk instead of routed to a write-only sink, it alone separates `M` from `R` on `{M, R}` (`firstAttemptDeniedNote .M ≠ firstAttemptDeniedNote .R`) and bypasses carried `Mail`.

---

## 7. Novelty Audit Against `dbccpage/omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`

- **Reuses from `40baab7b`:** `InstitutionsCore.recoverable_iff_fiber_constant`, `Papers009to014.{non_warrant_of_split_fiber, missing_write_access_is_not_suppression}`, and `CheckedArchive.{append_checked_iff, recall_checked_iff}`.
- **Genuine finite delta beyond `40baab7b`:** Upstream `InstitutionalCorrection.lean` and `CheckedArchive.lean` model single-step append/recall and suppressions separately; `CAND-01` couples an explicit 3-state coarsening witness, minimal `2 -> 1 -> 0` non-constructibility for `< 3` states, a write-only attempt-1 denial sink, and bounded zero-credit cross-handoff carried `Mail` retry with pre-retry erasure negative control. (Note upstream `SuppressionEdition.classify` also omits a `corrector ≠ blockingVoice` guard and `colludingReport` is bitwise invertible.)

---

## 8. Workflow vs Mathematical Dependency Note

Discovery paths across `AST-01`, `AST-08` falsifiers (`run_ast08_falsifiers.py`), and `REPAIR-01` (`repair01_retry.py`) are workflow history only. The mathematical propositions depend exclusively on Terms `T-01..T-08`, finite carrier `{L, M, R}`, and the axioms `{propext, Quot.sound}` checked in `InstitutionalCorrectionModel.lean`.
