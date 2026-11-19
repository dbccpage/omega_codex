# Candidate Integrations into `dbccpage/omega_codex`

**Repository Anchor:** `dbccpage/omega_codex` (`origin/main` `40baab7b09c37182eba90b447afddadae48c2daa` baseline; integrated against `c2459e870`)  
**Current Landed Rust Integration:** `code/cognitive_warfare/src/institutional_dark_age.rs`, `code/cognitive_warfare/tests/institutional_dark_age.rs`, plus flattened `papers_009_011` submodules under `code/cognitive_warfare/src/` (`assertion_audit.rs`, `blind_source.rs`, `epistemic_witnesses.rs`, `institution.rs`, `institutional_correction.rs`, `py.rs`, `situated_inquiry.rs`).  
**Remaining Candidate Promotions:** Lean modules in `experiments/institutional_dark_age/lean4/`, formal DAG/Atlas nodes (`CAND-01..04`), and source-audit fixes below remain candidates for dedicated DAG-certified PRs. Per `omega_codex/AGENTS.md`, **no Python is committed outside `atlas/archive/`** (`experiments/institutional_dark_age/review_bundle/finite_checks_py_verbatim.md` and `prompts_and_outputs/model_extracted_code_verbatim.md` preserve source text in Markdown).

---

## 1. Candidate Derivation Mapping (`CAND-01..04`)

| Candidate ID | Evidence Label | Target `omega_codex` Layer & Paths | What It Adds Beyond Prior Repo Baseline | Open Integration Blockers |
|---|---|---|---|---|
| **CAND-01** (`derivations/CAND-01_institutional_issuance_and_carried_retry.md`) | `[FORMALLY CHECKED]` | `atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction/` (`InstitutionalCorrection.lean`, `CheckedArchive.lean`), `code/cognitive_warfare/src/institutional_correction.rs`, `code/cognitive_warfare/src/institutional_dark_age.rs`, `dag/derivations/cw_migration/der_10513_paper002_institutions.md`, `der_10525_papers009to014.md` | Explicit `3`-state minimal `2 -> 1 -> 0` witness chain (`find_210_chain_size < 3 = None`), write-only attempt-1 denial sink separating leaked audit notes, constant `"closing"` Cut-3 dest, and 2-attempt zero-credit `Mail` carried retry (`M -> [0,1]`, `R -> [0]`) vs pre-retry erased negative control (`BudgetExhausted`). | Decide whether `Mail` authenticates via in-process Rust seal type or cryptographic MAC key inside `OWE-11002` runtime gate before promoting `InstitutionalCorrectionModel.lean` into `lean4/`. |
| **CAND-02** (`derivations/CAND-02_archive_custody_correspondence_and_access.md`) | `[FORMALLY CHECKED]` | `lean4/CognitiveWarfare/Source/CheckedArchive.lean`, `lean4/CognitiveWarfare/Papers009to014.lean`, `code/cognitive_warfare/src/institutional_correction.rs`, `code/cognitive_warfare/src/institutional_dark_age.rs`, DAG item `OWE-121` | Keyed cumulative public archive recovery (`alignedArchive`) across desk coarsening plus `4`-way failure separation (`MissingArchiveRow`, `BrokenCorrespondence`, `AccessDenied` at `0` debit, and `Conflict` requiring separately protected `ArchiveRoot` pin against coherent `(band, digest)` replacement). | Specify non-monotone archive deletion/re-indexing rules and multi-writer `ArchiveRoot` key lifecycle for production `OWE-121` custody slice. |
| **CAND-03** (`derivations/CAND-03_constrained_observer_completion_hierarchy.md`) | `[FORMALLY CHECKED]` | `lean4/CognitiveWarfare/Source/AdaptiveQueries.lean`, `lean4/Reasoning/ReportClosure.lean`, `code/cognitive_warfare/src/institutional_dark_age.rs`, `dag/derivations/12_reasoning/der_13002_report_descent.md`, `der_13004_report_closure.md` | Exact `Strict` vs `SignedOff` minimal `2`-case availability split, `3`-case bundle-ban impossibility without uniformly bad pair, per-coordinate `TargetUnevaluable` without shrinking `K`, non-Cartesian nondeterministic transcript counterexample, intermediate per-fiber fixed panel `F` (`G > F = T`), and constructive `four_world_union_vs_path_billing` (`T_path = 2 < 3 = T_union`). | Bind `AvailMode` (`Strict` vs authenticated `SignedOff`) cleanly into `ReportClosure` and decide canonical cost metric (`path` vs `union`) in `der_13002`/`der_13004`. |
| **CAND-04** (`derivations/CAND-04_capability_diagnosis_vs_repair_limits.md`) | `[FORMALLY CHECKED]` | `lean4/CognitiveWarfare/Source/InquiryBoundary.lean` (`present_can_be_invalid`), `Papers009to014.lean`, `code/cognitive_warfare/tests/institutional_dark_age.rs`, `dag/derivations/cw_migration/der_10559_report_fibers.md` | Constructive counterexamples separating public sort output, unmonitored grant registers (`credit = 0` collapse), and unverified schema flags (`StaleKeep` vs `Keep` vs `Drop`) from operational capability, plus explicit `repair != prior diagnosis` boundary. | Define exact auxiliary-term contract (`credit >= 1`, `ArchiveRoot` match, fresh payload) if adding a conditional register/schema audit theorem under `InquiryBoundary`. |

---

## 2. Source-Audit Findings & Concrete Maintenance Repairs Caught for `omega_codex`

These four source-level issues were directly observed during `40baab7b` snapshot inspection and isolated audit checks:

1. **`dag/derivations/12_reasoning/der_13010_nonlying_engine_and_m8_m9.md` vs `lean4/Reasoning/SummarySufficiency.lean` (Doc-to-Lean Symbol Drift):**
   - *Observed:* `der_13010_nonlying_engine_and_m8_m9.md` cites older/missing identifier names that do not match the live `SummarySufficiency.lean` declarations.
   - *Candidate Fix:* Synchronize `der_13010` declaration references directly against `SummarySufficiency.lean` in a focused documentation PR.
2. **`atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/lean4/SuppressionEdition.lean` (`classify` Distinct-Voice Check):**
   - *Observed:* `SuppressionEdition.classify` checks role fields without enforcing `corrector != blockingVoice`, allowing self-blocking inputs to classify without a distinct-blocker guard.
   - *Candidate Fix:* Inspect intended domain semantics (`SuppressionEdition` v0.2) and add or document the distinctness term (`corrector ≠ blockingVoice`) alongside `missing_write_access_is_not_suppression`.
3. **`atlas/archive/100_cognitive_warfare/120_institutions_shared_warrant_and_suppression_of_correction/lean/InstitutionalCorrection.lean:770-794` (`colludingReport` Doc Note):**
   - *Observed (`AST-08 ADV-08`):* `colludingReport i w = !w` is bijective (`Bool.not`), so any report decoder applying `!` recovers `w`. The upstream theorem shows disagreement under literal un-inverted decoding, not an information-theoretic lower bound.
   - *Candidate Fix:* Annotate `colludingReport` explicitly as a literal un-inverted decoding obstruction.
4. **`review_bundle/finite_checks_py_verbatim.md` Bugs (`ADV-04`, Replaced in Rust):**
   - *Observed:* `finite_checks.py` accepted single-pass `iter(...)` in `fiber_constant` and skipped length matching in `factors`. Replaced in repo by exact Rust implementations `fiber_constant_checked` and `factors_checked` in `code/cognitive_warfare/src/institutional_dark_age.rs`.

---

## 3. Queued Scope Explicitly Deferred (Do Not Integrate Prematurely)

- **`AST-03` (`NOT_RUN`):** Precommitted metric adequacy beyond preventing post-hoc `(K, Q)` cherry-picking (`OWE-8006` / `OWE-8015`).
- **`AST-05` (`NOT_RUN`):** Self-modifying evaluator adequacy vs self-generated trace benchmarks.
- **`AST-06` (`NOT_RUN` for live strong comparator):** Running `code/cognitive_warfare/src/blind_source.rs` (`27` cases) against a coverage-matched, cost-matched, source-checking baseline.
- **`AST-07` (`NOT_RUN`):** Empirical `100`-article public news-corpus protocol.
- **Unconditional capability diagnosis (`REJ-10`, `REPAIR-01` §2.2), Cut-3 `dest` leakage, and copy multiplicity `1,2,3` (`REJ-14`)** are formally rejected and excluded from every integration candidate.
