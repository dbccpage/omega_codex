# Return Report: Institutional Correction & Observer Completion Experiment

**Experiment Home:** `experiments/institutional_dark_age/` (reorganized from standalone `institutional_dark_age_experiment` and `institutional_dark_age_review_bundle`)  
**Canonical Repo Reference:** `dbccpage/omega_codex` (`origin/main` baseline `40baab7b09c37182eba90b447afddadae48c2daa` at experiment start; integrated against `c2459e870` on PR branch)  
**Toolchain:** Lean `4.33.0` (`{propext, Quot.sound}` only), `rustc`/`cargo` `1.99.0` (`offline`, zero floats), PowerShell `verify_all.ps1`

Evidence labels used strictly below: `[PROVED]`, `[FORMALLY CHECKED]`, `[CHECKED]`, `[SOURCE-REPORTED]`, `[ASSUMED]`, `[CONJECTURE]`, `[REFUTED]`.

---

## 1. Executed Model Calls (`gpt-6.2-astra`, `reasoning.effort = "max"`) & Queue Status

| Run ID | Response ID | Status | Input / Output (Reasoning) Tokens | Elapsed (s) | Role in Experiment |
|---|---|---|---:|---:|---|
| `AST-01` | `resp_0fdb4ee40e8ca57c006afe8e46e7e487d2bb179b3d920d122a` | `completed` | `85,403 / 28,030 (21,072)` | `678.56` | Round 1 operational institutional model (`288`-grid witness; later falsified on retry/dest/copy multiplicity). |
| `AST-02` | `resp_063adbaf6fb0da97006afe8e476e7c87d2b44e3044ce16df88` | `completed` | `85,372 / 28,307 (17,871)` | `593.56` | Round 1 observer-completion & availability calculus (`Strict` vs `SignedOff`, weighted cover, `ast02.rs`). |
| `AST-08` | `resp_0d638f369cdcaf38006afe916b54ec87d2977594b8cbcacc65` | `completed` | `108,169 / 27,767 (22,173)` | `638.64` | Adversarial audit uncovering 6 concrete defects (`finite_checks.py` bugs, blocked retry, `dest` leak, store poison, `credit=0` collapse, missing comparators). |
| `REPAIR-01` | `resp_034e8a8088161144006afe94d9501c87d2a4061587e295c431` | `completed` | `44,924 / 27,527 (19,122)` | `539.95` | Bounded Round 2 repair pass: conceded Round 1 defects + unconditional capability diagnosis; delivered verified `Mail` + `_root` retry (`repair01_retry.py`) and `G/F/T x path/union` comparator matrix (`repair01_plans.py`). |

**Explicitly Queued (`NOT_RUN`):** `AST-03` (metric adequacy beyond precommitment), `AST-05` (self-improving evaluator), `AST-06` live 27-case strong comparator benchmark (pinned `40baab7b` Lean sources audited and compiled only), and `AST-07` (`100`-article news pilot).

---

## 2. Independent Verification Summary & Mandatory 8-Case Matrix

All independent verification checks run with zero `OPENAI_API_KEY` exposure:
- **Lean `4.33.0` (`experiments/institutional_dark_age/lean4/` via `lake env lean`):** `InstitutionalCorrectionModel.lean` (`15` theorems) + `ObserverCompletionModel.lean` (`9` theorems) pass against repository `CognitiveWarfare.Source.*` and `CognitiveWarfare.Papers009to014`; `Classical.choice = false`, `sorryAx = false`, `Lean.ofReduceBool = false`, all axioms strictly within `{propext, Quot.sound}`.
- **Rust (`code/cognitive_warfare/`):**
  - Integrated module [code/cognitive_warfare/src/institutional_dark_age.rs](../../code/cognitive_warfare/src/institutional_dark_age.rs) and test suite [code/cognitive_warfare/tests/institutional_dark_age.rs](../../code/cognitive_warfare/tests/institutional_dark_age.rs) (`8/8` tests pass: `5` decisive institutional/comparator cases + `3` `ast02_standalone::tests` ported from `ast02.rs`).
  - Flattened `papers_009_011/` submodules moved directly into `code/cognitive_warfare/src/`; [code/cognitive_warfare/tests/papers_009_011.rs](../../code/cognitive_warfare/tests/papers_009_011.rs) (`23/23` tests) and full `code/cognitive_warfare` test + bin builds pass (`cargo test --offline`).
- **Historical Isolated Replays (`receipts/` & git-ignored `runs/python_replays/`):** `finite_checks.py` (`json_structurally_equal=true`), `ast01.py` (`288` trials), `run_ast08_falsifiers.py` (`6/6` falsifiers reproduced), `repair01_retry.py` (`exit 0`), `repair01_plans.py` (`exit 0`).

### Verification of Prompt 2 §2 Cases (`1..8`)

1. **Case 1 (Witnessed false issuance, active append `[0,1]` vs write-denied `[0]` at `h*=M, qB, Cut 2`):** `[FORMALLY CHECKED]` (`hStar_M_cut2_separation_of_statuses`, `institutional_dark_age::execute_review_with_root`, `repair01_retry.py`).
2. **Case 2 (Retained sufficiency vs underuse on zero ticket or ignored private field):** `[FORMALLY CHECKED]` (`tests/institutional_dark_age.rs::test_ast01_288_grid_and_case1_to_case6` Case 2a & 2b).
3. **Case 3 & Case 4 (Cut 2 loses `B`, restored by `Tab`, not by redundant `qA` probe):** `[FORMALLY CHECKED]` (`cut2_recovers_A_splits_B`, `cut2_plus_tab_recovers_B`, `tests/institutional_dark_age.rs`).
4. **Case 5 & Case 6 (`MissingData` vs `BrokenCorrespondence` vs `0`-debit `AccessDenied` + protected `ArchiveRoot` vs `Conflict`):** `[FORMALLY CHECKED]` (`archive_three_way_separation`, `protected_root_catches_coherent_store_forgery`, `tests/institutional_dark_age.rs`, `repair01_retry.py`). Also `[FORMALLY CHECKED]` for 2-attempt carried `Mail` retry (`M -> [0,1]`, `R -> [0]`, `1` read debit) vs pre-retry erased negative control (`BudgetExhausted` on identical `Sealed` states).
5. **Case 7 (`credit = 0` grant-register collapse, `StaleKeep` schema mimicry, `Drop -> live_read` repair != diagnosis):** `[FORMALLY CHECKED]` (`capability_diagnosis_indistinguishable_from_public_sort`, `credit_zero_defeats_grant_only_diagnosis`, `stale_keep_refutes_schema_diagnosis`, `tests/institutional_dark_age.rs::test_case7_capability_diagnosis_vs_repair_and_staleness`) + explicitly `[REFUTED]` as unconditional diagnosis (`REPAIR-01` §2.2).
6. **Case 8 (`4`-world gap `T_path=2` vs `G_path=F_path=T_union=G_union=3`, `Strict` vs `SignedOff`, `per_fiber`, `unlock`, partial `TargetUnevaluable`, non-Cartesian nondeterminism):** `[FORMALLY CHECKED]` (`ObserverCompletionModel` `9` theorems incl. `four_world_union_vs_path_billing`, `institutional_dark_age::solve_all_comparators`, `repair01_plans.py`).

---

## 3. What Survives Beyond `recoverable_iff_fiber_constant` vs What Was Refuted

**Already `[PROVED]` in `omega_codex` (no "new Dark-Age theorem" required):** finite fiber-constant characterization (`CL-01`), duplicate witness non-resolution (`CL-02`), weighted pair-cover (`CL-06`), timed feasibility splits (`CL-09`), and checked append/recall (`CheckedArchive`).

**Verified Finite Deltas (`[FORMALLY CHECKED]`, `derivations/CAND-01..04.md`):**
- Minimal `3`-state coarsening `2 -> 1 -> 0` witness and exact check that `< 3` states cannot achieve `2 -> 1 -> 0` (`find_210_chain_size < 3 = None`).
- Bounded 2-attempt retry carrying `Mail(tab, lane)` across `WriteDenied` at `0` marginal credit vs pre-retry erased-packet uniform `BudgetExhausted` (`CAND-01`).
- Explicit separation of keyed public retention across internal desk coarsening (`REJ-05`) from 4-way custody/access failure (`MissingArchiveRow`, `BrokenCorrespondence`, `0`-debit `AccessDenied`, and coherent replacement caught only by protected `ArchiveRoot`) (`CAND-02`).
- Complete finite `(G, F, T) x (path, union)` comparator hierarchy (`per_fiber` separates `F < G`; `unlock` separates `T < F`; `W4` separates `T_path = 2 < 3 = T_union`), minimal `2`-case `Strict` vs `SignedOff` availability seam, per-coordinate `TargetUnevaluable` without shrinking `K`, and non-Cartesian transcript counterexample (`CAND-03`).
- Explicit counterexamples showing static grant registers (`credit = 0`), schema flags (`StaleKeep`), and external repair (`Drop -> live_read`) cannot diagnose prior institutional capability unconditionally (`CAND-04`).

**Refuted / Conceded (`[REFUTED]`, `REJ-01..REJ-14`):**
- Grok R2 `high -> parity` (`(0, 1)` collision), Grok R3 `qA && qB` (`0` everywhere), Grok Q4 "arbitrarily high split rate for every `r`" (`r = [0,1,2]` gives `0`), and `finite_checks.py` `iter()` / `factors` length bugs (`ADV-04`).
- Round 1 `AST-01` longitudinal multi-challenge framing (`ValueError: no handoff`), copy-volume `1,2,3` thesis, Cut-3 `dest` lane leak, unpinned store self-digest sufficiency against coherent replacement, and unconditional register/schema capability diagnosis (`REJ-06`, `REJ-10`, `REJ-13`, `REJ-14`).

**Upstream Source Audit Notes (`omega_codex@40baab7b`, `[SOURCE-REPORTED]` / `[CHECKED]`):**
- `der_13010_nonlying_engine_and_m8_m9.md` symbol drift vs `SummarySufficiency.lean`.
- `SuppressionEdition.classify` missing `corrector ≠ blockingVoice` distinctness check.
- `InstitutionalCorrection.colludingReport i w = !w` invertible via `Bool.not` (literal decoding obstruction only).

---

## 4. Candidate Integrations (`INTEGRATION_CANDIDATES.md`)

Rust implementations (`institutional_dark_age.rs` + `tests/institutional_dark_age.rs`) and flattened Papers 009–011 modules now live directly inside `code/cognitive_warfare/`. Remaining Lean/DAG/Atlas promotions for `CAND-01..04` and source-audit fixes (`der_13010`, `SuppressionEdition`, `colludingReport`) are mapped in `INTEGRATION_CANDIDATES.md` for explicit DAG-node review.

---

## 5. Claim Hygiene Summary

1. **What it supports:** In these small finite state-machine and observer-table models, checked Lean `4.33.0` core proofs (`{propext, Quot.sound}` only) and offline `code/cognitive_warfare` Rust checks support (a) minimal `3`-state `2 -> 1 -> 0` coarsening alongside cumulative keyed public archive retention (`CAND-01, CAND-02`), (b) two-attempt carried-`Mail` retry across write denial conditioned on an externally protected `ArchiveRoot` pin and write-only attempt-1 audit sink, (c) a strict finite `(G, F, T) x (path, union)` probe hierarchy separated from `Strict` vs `SignedOff` availability semantics and partial targets (`CAND-03`), and (d) finite counterexamples (`credit = 0`, `StaleKeep`, `Drop + live_read`) showing failure of unconditional register/schema capability diagnosis (`CAND-04`).
2. **What it does not support:** It does not establish any new general "Dark-Age Theorem" beyond `InstitutionsCore.recoverable_iff_fiber_constant`, causal "rising information volume lowers intelligence" claims, empirical media-corpus conclusions (`AST-07`), self-improving evaluator theorems (`AST-05`), precommitted metric adequacy beyond preventing selective-`K` cherry-picking (`AST-03`), or live 27-case strong-baseline performance in `code/cognitive_warfare/src/blind_source.rs` (`AST-06`).
3. **The narrowest defensible claim:** Under stated finite carrier, protected-root, and blind-clerk terms (`T-01..T-10`), `CAND-01..04` furnish machine-checked operational witnesses, finite query-cost separations, and concrete counterexamples to naive longitudinal/capability overclaims inside `omega_codex`, while `REJ-01..14` isolate specific errors in the bundle, Grok dialogues, and Round 1 `AST-01`.
4. **The next test needed:** (i) Execute queued `AST-06` using `code/cognitive_warfare/src/blind_source.rs` (`27`-case suite against a coverage-matched, cost-matched, source-checking competitor); (ii) run `AST-03` metric-adequacy tests against a declared capability class; and (iii) promote selected Lean theorems from `experiments/institutional_dark_age/lean4/` into registered `lean4/` + `dag/derivation_dag.json` (`OWE-121`, `OWE-8033`) alongside repairing the `der_13010` / `SuppressionEdition` source-audit findings.
