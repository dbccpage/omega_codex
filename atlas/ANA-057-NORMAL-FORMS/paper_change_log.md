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


## v0.5.0 — 2026-12-27

- Ported all of `atlas/ANA-057-NORMAL-FORMS/code/` into `src/normal_forms/`: new modules `rop/`, `contracts/{golden,parser}.rs`, `cochain/repair.rs`, `relational/extensions.rs`, `domain/forms.rs`, `tower/`, `ir/`, `composition/multi_hop.rs`, and `ai/`, with 22 new falsifying tests across 4 new suites (`rop_contracts_tests`, `cochain_relational_ext_tests`, `domain_tower_ir_tests`, `ai_multi_hop_tests`). Closed the `NF-14` planned CDC test (`bqnf_cdc_watermark_missing_before_image_refuses`) and the `NF-16` planned decoder tests.
- Promoted `lean4/AlephIR.lean` to canonical `fm/lean/NormalForms/AlephIR.lean` (`import Init` only, `#eval` chatter stripped, `#print axioms` for all 12 public theorems); added `FinitePipelineLaws.lean` (finite laws for the AI/ROP/composition/IR/contracts invariants) and `CoverageRegister.lean` (215 entries: 32 Rust modules + 121 index contracts + 62 obligation rows, status counts 33 `MECHANIZED_CANONICAL` / 1 `MECHANIZED_SIBLING_ALEPH` / 39 `TESTED_RUST_ONLY` / 142 `OPEN`); registered all three in `fm/lean/lakefile.toml`.
- Added claims `NF-28`–`NF-36` and synchronized `paper.md`, `paper_claim_ledger.md`, `paper_rust_reference_map.yaml` (including `source_port_coverage` for all 81 `code/` files), and `paper_lean_reference_map.yaml` (including `docs_normal_forms_accounting`).
- Verification (exact): `cargo +1.90.0 test --manifest-path src/normal_forms/Cargo.toml --offline` exit 0, 49 passed / 0 failed; same for `--release`; `cargo +1.90.0 clippy --manifest-path src/normal_forms/Cargo.toml --offline --all-targets -- -D warnings` exit 0; `lake build NormalForms` (cwd `fm/lean`, `leanprover/lean4:v4.35.0`) exit 0, 27/27 jobs. Local default `cargo` is 1.85.0, which cannot build the pre-existing `sha256.rs` `as_chunks` code, so the 1.90.0 toolchain was selected explicitly; `Cargo.lock` was downgraded offline to the cached `proc-macro2 1.0.107` / `quote 1.0.40` for the same reason.
- Fences: the general obligations under `NF-14`, `NF-26`, and `NF-27` remain `OPEN`; the staged `-- DRAFT` theorems in `lean4/NormalForms.lean` sections 2 and 5–18 were inspected and remain `OPEN` in the coverage register (finite counterparts for sign-switch composition and additive insert are in `FinitePipelineLaws.lean`); known discrepancies (BQNF wording, LCNF collision, duplicate `nf.physics.bqnf_fsign`, PROSE_ONLY/OPEN gaps) are preserved.
- PR #1718 review repairs (2026-12-27): restored `src/normal_forms/Cargo.lock` to `origin/main` (`proc-macro2 1.0.112`, `quote 1.0.47`); replaced unchecked `i64` CDC sums and `u32` tower index arithmetic with checked arithmetic; fixed `fsign` range refusal, `contract_paths_in` I/O error propagation, SQL type allowlist, live-corpus-aligned `REQUIRED_CONTRACT_FIELDS`, structured `WDNF`/`OBNF`/`CODA_MUR` checks, commutative 7-level `join_canonical_terminals`, local-superkey `tsou_fischer_tree`, SKNF/ETNF JD screens, PNF `nest`/`unnest` round-trip, and lossless `project_and_rejoin`; replaced vacuous `decode_list_correct` with inductive proof on `FunctionalPairs`, aligned `advanceWatermark` with Option refusal, added `WiringTerminal` semilattice laws, recorded `#print axioms` on all 17 `AlephIR` public theorems (0 `Classical.choice`) and removed `"admission"` wording; fixed duplicate YAML key on `NF-16`, reconciled `CoverageRegister.lean` statuses (`25` `MECHANIZED_CANONICAL` / `1` `MECHANIZED_SIBLING_ALEPH` / `52` `TESTED_RUST_ONLY` / `137` `OPEN`), synced `NF-12`/`NF-25`/`NF-34`, and tagged every `source_port_coverage` entry with explicit `port_grade`. Re-verified on `rustc 1.99.0`: `48 passed / 0 failed` (debug and `--release`), `clippy --all-targets -- -D warnings` exit `0`, `0` static hygiene hits, `lake build NormalForms` exit `0` (`27/27` jobs).
