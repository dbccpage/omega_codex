# `experiments/institutional_dark_age`

In-repository home for the moved `institutional_dark_age_review_bundle`, Astra `6.2` (`effort=max`) investigation (`AST-01`, `AST-02`, `AST-08`, `REPAIR-01`), Lean `4.33.0` core formalizations, and claim/derivation adjudication packages, integrated alongside the flattened `code/cognitive_warfare/src/` Rust modules and the new `institutional_dark_age` Rust module and test suite.

---

## 1. Repository Integration & Pinned Basis

- **Origin:** Moved and reorganized from standalone `institutional_dark_age_review_bundle` and `institutional_dark_age_experiment` (`Downloads`) into `experiments/institutional_dark_age/`. Raw local Python replay scripts, multi-megabyte API JSON caches, and the earlier archive snapshot live under git-ignored `runs/` (per `.gitignore` rule `experiments/**/runs/`), while verbatim copies of `finite_checks.py` and extracted model code are preserved in tracked Markdown (`review_bundle/finite_checks_py_verbatim.md`, `prompts_and_outputs/model_extracted_code_verbatim.md`).
- **Integrated Rust Derivations (`code/cognitive_warfare/`):**
  - `code/cognitive_warfare/src/institutional_dark_age.rs` (migrated exact integer/discrete verifier)
  - `code/cognitive_warfare/tests/institutional_dark_age.rs` (`8` tests covering `decisive_cases` + standalone `AST-02` unit tests)
  - Flattened `papers_009_011` submodules moved directly into `code/cognitive_warfare/src/`: `assertion_audit.rs`, `blind_source.rs`, `epistemic_witnesses.rs`, `institution.rs`, `institutional_correction.rs`, `py.rs`, `situated_inquiry.rs` (`code/cognitive_warfare/src/papers_009_011.rs` retained as compatibility re-export shim)
- **Lean `4.33.0` Core Modules (`experiments/institutional_dark_age/lean4/`):**
  - `InstitutionalCorrectionModel.lean` (`15` theorems) & `ObserverCompletionModel.lean` (`9` theorems), checking directly against `CognitiveWarfare.Source.*` and `CognitiveWarfare.Papers009to014` via `lake env lean` (`{propext, Quot.sound}` only).
- **DAG Promotion Status:** Candidate derivations (`derivations/CAND-01..04.md`) and Rust/Lean artifacts await explicit DAG/Atlas promotion; no `DER-*` node claims are promoted yet beyond updating existing `DER-10569` / `OWE-8033` `rust_modules` paths for the flattened `code/cognitive_warfare/src/` files.
- **Queued (`NOT_RUN`):** `AST-03`, `AST-05`, live `AST-06` 27-case strong comparator run, and `AST-07` (`100`-article pilot).

---

## 2. Directory Layout

```text
experiments/institutional_dark_age/
├── README.md                          # Overview, layout, and reproduction commands
├── ROUND1_REPORT.md                   # Round 1 execution & AST-08 adversarial findings
├── RETURN_REPORT.md                   # Final adjudication, 8-case verdicts, labels & Claim Hygiene
├── INTEGRATION_CANDIDATES.md          # Mapped candidate slices & source-audit fixes for omega_codex
├── review_bundle/                     # Original review bundle docs, sources/, and verbatim finite_checks.py
├── prompts_and_outputs/               # Executed Astra prompts, raw outputs, metadata, manifests & extracted code
├── adjudication/                      # Assumption terms (T-01..T-11), REJ-01..REJ-14, claim ledger, open items
├── derivations/                       # Dependency DAG + CAND-01..CAND-04 candidate derivations
├── lean4/                             # Lean 4.33.0 core modules checked against omega_codex/lean4/
├── receipts/                          # Generated JSON check, axiom, and source-manifest receipts
├── harness/                           # PowerShell packet builders, API runner & verify_all.ps1
└── runs/                              # (git-ignored) raw Python replays, API request/response caches, zip
```

---

## 3. Verification & Reproduction (Zero API Keys Required)

Run the full verification suite from the `omega_codex` root:

```powershell
pwsh -NoProfile -File experiments/institutional_dark_age/harness/verify_all.ps1
```

Or run components individually:

```powershell
# 1. Cognitive warfare Rust tests (institutional_dark_age + papers_009_011) and bin check
$env:CARGO_INCREMENTAL="0"; $env:CARGO_PROFILE_DEV_DEBUG="0"
Push-Location code/cognitive_warfare
cargo test --offline --test institutional_dark_age --test papers_009_011
cargo check --offline --bins
Pop-Location

# 2. Lean 4.33.0 core checks against omega_codex
lake env lean experiments/institutional_dark_age/lean4/InstitutionalCorrectionModel.lean
lake env lean experiments/institutional_dark_age/lean4/ObserverCompletionModel.lean
```

`.env` is never copied, printed, or committed anywhere in the experiment tree; `verify_all.ps1` strips `OPENAI_API_KEY` from child environments and verifies secret absence across tracked files.
