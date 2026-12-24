# LGGR in Omega Codex

AuthorityEffect: None.

This directory holds the LGGR sub-DAG, layer fixtures, receipts, Volume I review evidence, and repository custody files ([`dbccpage/local_green_global_red_lggr`](https://github.com/dbccpage/local_green_global_red_lggr)), imported whole at `771463b2eb1162bf31aea69c67b1e92f2112bf8f` on 2026-11-16 and integrated into the canonical Atlas and derivation DAG ([der_16001_lggr_atlas_integration.md](der_16001_lggr_atlas_integration.md)). That revision is LGGR `main` plus the [audit repairs of PR #175](https://github.com/dbccpage/local_green_global_red_lggr/pull/175).

| Former LGGR path | Omega Codex path |
|---|---|
| `atlas/documentation/claims_and_dag/atlas.md`, `atlas_claim_ledger.md`, `atlas_change_log.md` | Integrated into [`atlas/documentation/claims_and_dag/atlas.md`](../../../atlas/documentation/claims_and_dag/atlas.md), [`atlas/documentation/claims_and_dag/atlas_claim_ledger.md`](../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md), and [`atlas/documentation/claims_and_dag/atlas_change_log.md`](../../../atlas/documentation/claims_and_dag/atlas_change_log.md) (`dag/derivations/lggr/` removed) |
| `atlas/archive/papers/` (19 papers, 940 files; `source/research_response.txt` retired; combined with chord-square notes and `_support/monograph_2026_10_15/`, 961 files total) | [`atlas/archive/040_lggr/`](../../../atlas/archive/040_lggr/) |
| `atlas/retired_code/` (retired Python, pending Omega Engine) | [`atlas/archive/120_lggr_retired_code/`](../../../atlas/archive/120_lggr_retired_code/README.md) |
| `dag/derivation_dag.json` | [`dag/derivations/lggr/derivation_dag.json`](derivation_dag.json) (and registered as `DER-16001..16038`, `OWE-8101..8132` in [`dag/derivation_dag.json`](../../derivation_dag.json)) |
| `dag/derivations/` | [`dag/derivations/lggr/`](.) |
| `lean4/` | [`fm/lean/LGGR/`](../../../fm/lean/LGGR/README.md) (standalone Lake package, toolchain v4.33.0) |
| `code/rust/` | [`code/rust/lggr/`](../../../code/rust/lggr/README.md) (crate `lggr_derivations`, a member of the shared Cargo workspace using its `Cargo.lock`) |
| `README.md`, `LICENSE`, `MANIFEST.sha256`, `provenance.json` | `dag/derivations/lggr/lggr_readme.md`, `LICENSE`, `MANIFEST.sha256`, `provenance.json` |

**Paths inside imported files are the original LGGR paths.** That covers the sub-DAG, the ledger rows, manifests and receipts, and it keeps hashed bytes intact. `lggr_derivations::repo::map` translates those paths, and the crate's tests resolve every one through it. `MANIFEST.sha256` likewise lists LGGR-relative paths.

The Lean package has its own Lake target. The Rust crate participates in the shared Cargo workspace and uses its lockfile and target directory.

## Checks (2026-11-16, Lean 4.33.0)

- `lake -d lean4/LGGR build`: OK, with 0 `sorry`. The axioms used are only `propext`, `Quot.sound` and `Classical.choice`.
- `lean_census check`: 160 cited theorems, 0 errors, after the 3-theorem toolchain delta. `check-types`: 160 of 160 statements match their pins.
- `cargo test --locked --manifest-path code/rust/Cargo.toml -p lggr_derivations`: 94 passed. That is the original 93 plus the path-map test.

## Main DAG Registration & Open Obligations

- All 662 LGGR records are partitioned across 70 main-DAG nodes (`DER-16001..16038` and `OWE-8101..8132`); see [`der_16001_lggr_atlas_integration.md`](der_16001_lggr_atlas_integration.md).
- 491 paper assertions remain `ARCHIVED_UNREPLAYED` (`OWE-8114..8132`), 7 workflow records are `EMPIRICAL` (`OWE-8101..8107`), 44 Lean inventory theorems use `Classical.choice` under Lean 4.33.0 (`OWE-8113`), and 5 goals are `OPEN` (`LGGR-O01..O05`, registered as `OWE-8108..8112`).
- `volume_i_audit` keeps its original bytes, because a replay receipt hashes them. It therefore still resolves paths in the old LGGR layout.
- The 91 live-benchmark records and `120_lggr_retired_code/` await relocation to Omega Engine.
