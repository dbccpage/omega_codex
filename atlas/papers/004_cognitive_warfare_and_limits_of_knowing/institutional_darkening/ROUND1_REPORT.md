# Round 1 Report: Institutional Correction & Observer Completion (`AST-01`, `AST-02`, `AST-08`)

**Moved Experiment Home:** `experiments/institutional_dark_age/prompts_and_outputs/` & `adjudication/`  
**Canonical Repo Reference:** `dbccpage/omega_codex` at `origin/main` commit `40baab7b09c37182eba90b447afddadae48c2daa` (during Round 1)  
**Follow-Up Queue Status (`prompts_and_outputs/FOLLOWUP_QUEUE_STATUS.json`):** `AST-03`, `AST-04`, `AST-05`, `AST-06`, `AST-07` were `NOT_RUN` in Round 1.  
**Model & Effort:** `gpt-6.2-astra` (`reasoning.effort = "max"`, `max_output_tokens = 64000`).

---

## 1. Call Execution Summary

| Call | Response ID | Status | Input Tokens | Output Tokens (Reasoning) | Elapsed (s) | Request / Output SHA-256 |
|---|---|---|---:|---:|---:|---|
| `AST-01` | `resp_0fdb4ee40e8ca57c006afe8e46e7e487d2bb179b3d920d122a` | `completed` | 85,403 | 28,030 (21,072) | 678.56 | `ee227b4a…` / `8053ebff…` |
| `AST-02` | `resp_063adbaf6fb0da97006afe8e476e7c87d2b44e3044ce16df88` | `completed` | 85,372 | 28,307 (17,871) | 593.56 | `3ed226ee…` / `b890956b…` |
| `AST-08` | `resp_0d638f369cdcaf38006afe916b54ec87d2977594b8cbcacc65` | `completed` | 108,169 | 27,767 (22,173) | 638.64 | `b56fc350…` / `28e6ad1f…` |

Preliminary isolated replays run during Round 1 (receipts preserved in `receipts/`, raw scripts in git-ignored `runs/python_replays/`, standalone `AST-02` tests later integrated into `code/cognitive_warfare/tests/institutional_dark_age.rs`):
- `finite_checks.py` (`bundle_finite_checks_replay.json`): `exit_code = 0`, `json_structurally_equal = true` (CRLF vs LF line ending difference only).
- `ast01.py` (`model_replays_receipt.json`): `exit_code = 0`, `trial count: 288`.
- `ast02.rs` (`model_replays_receipt.json`, now `ast02_standalone::tests` in `code/cognitive_warfare/tests/institutional_dark_age.rs`): `rustc 1.99.0` exit `0`, `3 passed; 0 failed`.
- Upstream Lean `4.33.0` (`receipts/lean_build_and_axioms_receipt.json`): `14` upstream `40baab7b` modules checked, axioms strictly within `{propext, Quot.sound}`.

---

## 2. What Survived Round 1

1. **Concrete issuance + append vs write-denial state machine (`AST-01`):** Replaced Grok's always-false `q_A ∧ q_B` claim with an unticked cover form (`tick = 0`) filed for `B` on `M` (`q_B(M) = 1`), separating first-challenge outcomes `append` (`[0, 1]`), `write-denied` (`[0]`), `budget` (`[0]`), `missing` (`[0]`), `mixed` (`[0]`), and `agrees` (`[0]` when `band = R` or no ticket).
2. **Restricted-catalog observer completion calculus & availability separation (`AST-02`):** Exact weighted set-cover optimizer (`Ready` vs `Budget` vs `Impossible`), exhaustive independent replay (`panel_replay` / `check_panel`), 2-case strict unavailability vs observable `Off` split, 3-case ban-induced infeasibility with no single uniformly bad pair, and explicit separation of `TARGET_UNEVALUABLE`, `INCONSISTENT_ROWS`, and `IMPOSSIBLE`.
3. **Sharp separation of public-archive recovery vs internal desk loss:** Confirmed both in `AST-01` (`archive` recovers `(1, 1)` across all 3 cuts; closing report `dest` leaked Cut-2 lane) and `AST-02`.

---

## 3. What Failed or Was Stripped by `AST-08`

1. **No new "Dark-Age Theorem":** Factorization equivalence (`CL-01`), copy duplication (`CL-02`), pair-cover characterization (`CL-06`), and the 4-row `3 vs 2` query gap (`AST-02` §3) are already checked in `omega_codex@40baab7b` (`InstitutionsCore.lean`, `InstitutionalCorrection.lean`, `ReportClosure.lean`, `AdaptiveQueries.lean`).
2. **Longitudinal trajectory inside `AST-01` is REFUTED as multi-stage challenge progression:** `ast01.py::advance` raises `ValueError("no handoff")` whenever `d.journal` is nonempty. Thus Cuts `1, 2, 3` in `AST-01` compare three alternative *first-challenge prefixes*, not one institution losing correction across successive challenges; `1, 2, 3` volume is literal copy multiplication.
3. **Counterexample to universal capability diagnosis (`R5 / T2`):** Grant-register inspection (`AST-01`) and schema-inventory inspection (`AST-02` `Keep`/`Drop`) fail if `credit = 0` or if `Keep` holds a stale `"blue"` payload (`InquiryBoundary.present_can_be_invalid`).
4. **Omitted comparators in `ast02.rs`:** Missing per-initial-fiber fixed panel optimizer (`p=(0,0,1), A=(0,1,0)` yields global `Impossible` vs per-fiber `1`), missing prerequisite/unlocking probes, rejection of nondeterministic multi-valued replies, rejection of partial targets even on zero-cost recovered coordinates, and no budget-enforcing adaptive runner.
5. **Source-audit bugs in `finite_checks.py` and doc drift in `der_13010`:** Iterator consumption in `fiber_constant`, unchecked length mismatch in `factors`, and mismatched Lean symbol names in `der_13010`.

---

## 4. What Required Round 2 Verification & Integration

1. Executed all **8 mandatory positive/negative cases** (Prompt 2 §2) independently in Rust (now in `code/cognitive_warfare/src/institutional_dark_age.rs` and `code/cognitive_warfare/tests/institutional_dark_age.rs`) and Lean `4.33.0` (`experiments/institutional_dark_age/lean4/`).
2. Executed `REPAIR-01` to repair carried evidence across denied challenges (`Mail` + `ArchiveRoot`), closing `dest` leakage, comparator hierarchy (`G/F/T x path/union`), and concede unconditional capability diagnosis (`RETURN_REPORT.md`).
