# LGGR in Omega Codex

AuthorityEffect: None.

This directory holds the LGGR repository ([`dbccpage/local_green_global_red_lggr`](https://github.com/dbccpage/local_green_global_red_lggr)), imported whole at `771463b2eb1162bf31aea69c67b1e92f2112bf8f` on 2026-11-16. That revision is LGGR `main` plus the [audit repairs of PR #175](https://github.com/dbccpage/local_green_global_red_lggr/pull/175).

| Former LGGR path | Omega Codex path |
|---|---|
| `atlas/atlas.md`, `atlas_claim_ledger.md`, `atlas_change_log.md` | [`atlas/lggr/`](.) (the three files keep their names) |
| `atlas/archive/` (19 papers + source, 941 files) | [`atlas/archive/040_lggr/`](../archive/040_lggr/) |
| `atlas/retired_code/` (retired Python, pending Omega Engine) | [`atlas/archive/120_lggr_retired_code/`](../archive/120_lggr_retired_code/README.md) |
| `dag/derivation_dag.json` | [`dag/derivations/lggr/derivation_dag.json`](../../dag/derivations/lggr/derivation_dag.json) |
| `dag/derivations/` | [`dag/derivations/lggr/`](../../dag/derivations/lggr/) |
| `lean4/` | [`lean4/LGGR/`](../../lean4/LGGR/README.md) (standalone Lake package, toolchain v4.33.0) |
| `code/rust/` | [`code/rust/lggr/`](../../code/rust/lggr/README.md) (crate `lggr_derivations`, its own Cargo workspace and the original `Cargo.lock`) |
| `README.md`, `LICENSE`, `MANIFEST.sha256`, `provenance.json` | `atlas/lggr/LGGR_README.md`, `LICENSE`, `MANIFEST.sha256`, `provenance.json` |

**Paths inside imported files are the original LGGR paths.** That covers the DAG, the ledger, manifests and receipts, and it keeps hashed bytes intact. `lggr_derivations::repo::map` translates those paths, and the crate's tests resolve every one through it. `MANIFEST.sha256` likewise lists LGGR-relative paths.

Both the Lean package and the Rust crate stand alone. Omega's root `lakefile.toml` and `code/rust/Cargo.lock` are pinned by more than 100 custody receipts, so the import leaves them unchanged. CI gates `lggr_lean` and `lggr_rust` build and test both.

## Checks (2026-11-16, Lean 4.33.0)

- `lake -d lean4/LGGR build`: OK, with 0 `sorry`. The axioms used are only `propext`, `Quot.sound` and `Classical.choice`.
- `lean_census check`: 160 cited theorems, 0 errors, after the 3-theorem toolchain delta. `check-types`: 160 of 160 statements match their pins.
- `cargo test --locked --manifest-path code/rust/lggr/Cargo.toml`: 94 passed. That is the original 93 plus the path-map test.

## Not yet done

- No bulk registration in [the main DAG](../../dag/derivation_dag.json) is planned. LGGR results join it as Omega slices reconstruct or reuse them.
- 491 paper assertions remain `ARCHIVED_UNREPLAYED`, and 5 claims are `OPEN` (LGGR-O01–O05).
- `volume_i_audit` keeps its original bytes, because a replay receipt hashes them. It therefore still resolves paths in the old LGGR layout.
- The 91 live-benchmark records and `120_lggr_retired_code/` await relocation to Omega Engine.
