# Change Log — `ANA-057-NORMAL-FORMS`

**AuthorityEffect:** None. `certified_implies_authorized: false`.

## v0.1.0 — 2026-12-26

- Moved `AlephIR.lean` and `NormalForms.lean` from `atlas/ANA-053-SYMBOLGAME/lean/normal_forms/` to temporary staging directory `atlas/ANA-057-NORMAL-FORMS/lean4/` and removed the empty source folder.
- Consolidated `atlas/ANA-057-NORMAL-FORMS/docs/normal_forms/000_normal_forms/lean4/`: moved `SimplexNf.lean`, `SimplexNf/`, `lakefile.toml`, and `lake-manifest.json` into `atlas/ANA-057-NORMAL-FORMS/lean4/`; removed the 10 superseded duplicate `.lean` files canonically owned by `fm/lean/NormalForms/`; removed the empty `000_normal_forms/lean4/` folder.
- Established `fm/lean/NormalForms/` as the single canonical Lean 4 home: registered `[[lean_lib]] name = "NormalForms"` in `fm/lean/lakefile.toml` and added `fm/lean/NormalForms/README.md`.
- Verified canonical build with `lake build NormalForms` (cwd `fm/lean`, toolchain `leanprover/lean4:v4.35.0`): exit code `0`, `23` jobs completed, `0` active `sorry`/`admit`/custom `axiom`/`native_decide` across all 10 modules (19 Lean `v4.35.0` deprecation warnings in `SwitchingNormalForm.lean`, 1 warning in `SnfRetirement/ExternalBqnf.lean`).
- Populated initial `paper_claim_ledger.md` (`NF-01`..`NF-26`), `paper_lean_reference_map.yaml`, and `paper_rust_reference_map.yaml`.
- Added boundary READMEs at `atlas/ANA-057-NORMAL-FORMS/code/README.md` and `src/normal_forms/README.md` designating `src/normal_forms/` as the future canonical Rust implementation and test home.
- Left `paper.md` unpopulated pending user sign-off on the stock-take and `src/normal_forms/` buildout sequence.

