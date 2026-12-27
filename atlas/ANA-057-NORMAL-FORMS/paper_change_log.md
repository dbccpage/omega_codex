# Change Log — `ANA-057-NORMAL-FORMS`

**AuthorityEffect:** None. `certified_implies_authorized: false`.

## v0.4.0 — 2026-12-26

- Losslessly resolved the 3 colliding YAML pairs in `docs/normal_forms/gen/` (`aonf`, `rpnf`, `provenance`): newer `# Draft declaration` copies hold the canonical `nf.*` names; older copies are preserved under `reading_notes__nf.*` (zero `normal_forms__` filenames remain; zero files deleted).
- Migrated `domain/` (`freshness.rs`, `epistemic_quotient.rs`, `passage.rs`, `hitting_profile.rs`) and `composition/` (pure-`std` FIPS 180-4 `sha256.rs`, sealed `LossLedger` `ledger.rs` with tamper/truncation/authority refusal) into [`src/normal_forms/`](../../src/normal_forms/README.md) with 5 falsifying integration tests in `tests/domain_composition_tests.rs`.
- Updated `paper.md`, `paper_claim_ledger.md`, `paper_rust_reference_map.yaml`, and `src/normal_forms/README.md`.

## v0.3.0 — 2026-12-26

- Migrated `relational/` (`schema.rs`, `chase.rs`, `decomposition.rs`, `six_nf.rs`) into [`src/normal_forms/`](../../src/normal_forms/README.md) with 5 falsifying integration tests in `tests/relational_tests.rs` (`3NF=true / BCNF=false`, 1NF–5NF negative controls, lossy-join rejection + Heath/Fagin splits, minimal cover + 6-permutation chase confluence with `early_exit = false` + `BudgetUnknown`, and 6NF heading-mismatch / maximal-proper / subsingleton-domain boundary).
- Handled 1-component identity decomposition cleanly in `is_lossless_decomposition` so Bernstein 3NF synthesis on an already-3NF schema returns `Ok(true)`.
- Drafted [`paper.md`](paper.md) covering `NF-01`–`NF-27`, all five regimes, known corpus/skill discrepancies, reproducibility receipts, and the 4-part Claim Hygiene Quadrant.
- Updated `paper_claim_ledger.md`, `paper_rust_reference_map.yaml`, and `src/normal_forms/README.md`.

## v0.2.0 — 2026-12-26

- Renamed `atlas/ANA-057-NORMAL-FORMS/docs/normal_forms/GROK_NORMAL_FORMS_ENCYCLOPEDIA_PROMPT.md` to lowercase `grok_normal_forms_encyclopedia_prompt.md` (reflecting the concurrent move out of `000_normal_forms/` into `docs/normal_forms/`).
- Promoted constructive 0NF parse-soundness, decidable FD soundness, `fd_implies_mvd`, Heath (1971) binary FD lossless join, and Fagin (1977) binary MVD lossless join from staged `lean4/NormalForms.lean` into canonical [`fm/lean/NormalForms/RelationalDecompositions.lean`](../../fm/lean/NormalForms/RelationalDecompositions.lean) (`NF-07`); registered in `fm/lean/lakefile.toml`; added `NF-27` (`OPEN`) for remaining classical obligations.
- Verified `lake build NormalForms` (cwd `fm/lean`, `leanprover/lean4:v4.35.0`): exit code `0`, `24` jobs completed, `0` warnings and `0` axioms on all 7 printed theorems in `RelationalDecompositions.lean`.
- Scaffolded standalone offline crate [`src/normal_forms/`](../../src/normal_forms/README.md) consolidating `contracts/` and `cochain/` (`bqnf_slice`, `exactness`, `bqnf_extrema`, `sign_packet`, `switching`, `hodge_zfnf`) with `#![forbid(unsafe_code)]`, `0` `.unwrap()`, `0` `.expect()`, `0` `f32`/`f64`, checked arithmetic, and 17 falsifying integration tests across 3 test suites (including live audit of the 112 distinct contract IDs in `dag/derivations/10_snf_retirement/contracts_json/`).
- Updated `paper_claim_ledger.md`, `paper_lean_reference_map.yaml`, `paper_rust_reference_map.yaml`, `fm/lean/NormalForms/README.md`, `atlas/ANA-057-NORMAL-FORMS/lean4/README.md`, and `src/normal_forms/README.md`.

## v0.1.0 — 2026-12-26

- Moved `AlephIR.lean` and `NormalForms.lean` from `atlas/ANA-053-SYMBOLGAME/lean/normal_forms/` to temporary staging directory `atlas/ANA-057-NORMAL-FORMS/lean4/` and removed the empty source folder.
- Consolidated `atlas/ANA-057-NORMAL-FORMS/docs/normal_forms/000_normal_forms/lean4/`: moved `SimplexNf.lean`, `SimplexNf/`, `lakefile.toml`, and `lake-manifest.json` into `atlas/ANA-057-NORMAL-FORMS/lean4/`; removed the 10 superseded duplicate `.lean` files canonically owned by `fm/lean/NormalForms/`; removed the empty `000_normal_forms/lean4/` folder.
- Established `fm/lean/NormalForms/` as the single canonical Lean 4 home: registered `[[lean_lib]] name = "NormalForms"` in `fm/lean/lakefile.toml` and added `fm/lean/NormalForms/README.md`.
- Verified canonical build with `lake build NormalForms` (cwd `fm/lean`, toolchain `leanprover/lean4:v4.35.0`): exit code `0`, `23` jobs completed, `0` active `sorry`/`admit`/custom `axiom`/`native_decide` across all 10 modules (19 Lean `v4.35.0` deprecation warnings in `SwitchingNormalForm.lean`, 1 warning in `SnfRetirement/ExternalBqnf.lean`).
- Populated initial `paper_claim_ledger.md` (`NF-01`..`NF-26`), `paper_lean_reference_map.yaml`, and `paper_rust_reference_map.yaml`.
- Added boundary READMEs at `atlas/ANA-057-NORMAL-FORMS/code/README.md` and `src/normal_forms/README.md` designating `src/normal_forms/` as the future canonical Rust implementation and test home.
- Left `paper.md` unpopulated pending user sign-off on the stock-take and `src/normal_forms/` buildout sequence.

