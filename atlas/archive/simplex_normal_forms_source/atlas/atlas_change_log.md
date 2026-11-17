# Atlas change log

Dated shifts in scope, evidence, or status. AuthorityEffect on each entry is None.

## 2026-11-15

- Added the reader Atlas, this change log, and the claim ledger. The ledger has one row per node of `dag/derivation_dag.json`.
- Kept the ten papers in `atlas/archive/`. Corrected the BQNF contract path in paper 03 to `normal_forms/nf.change.bqnf.yaml`.
- Recorded contract obligations `bqnf.boundary_exactness` and `bqnf.boundary_repair_soundness` as `OPEN`. Their declared status remains `theorem_shaped`, and the contract `verification_status` remains `absent`. The Lean slice and the simulator replay do not discharge them.
- Recorded the developer skill's "BigQuery Normal Form" sentence as `src.disagreement.bigquery_wording`, separate from the contract definition.
- Pinned external evidence to anomalon `703dd6de38ecd1b244f19811f2957f781538e687`. The 249-case fixture is `evidence.frozen_python_rust_v1`: 191004 bytes, SHA-256 `18167a50d5cdea8cd24c0c7c09c88e4e6e7865baec2ff241d1b02592aed7ebfc`, kinds 177 relational, 8 relational_raw, 26 dpo, 16 bqnf, 12 micnf, 10 tsnf. Its `source_commit` field `eb5b7d675` resolves to `eb5b7d675e20b23a0af0f374d9f37e7f92078e75`. Status `ARCHIVED_UNREPLAYED`.
- Separated `bqnf.simulator_replay` (`TESTED_PYTHON`, receipt `python_simulator.json`) from that frozen comparison.
- Inventoried the vendored Lean declarations beyond `d1_d0_cancellation`: repair laws, circulation, a scalar-mean insufficiency example, SUM/COUNT examples, and route examples. `lake build` of those bytes passed on Lean 4.35.0. The copied header still says elaboration was not observed in the original edit.
- Added the first implementation slice: residual zero, circulation obstruction, declared-face `d₁d₀ = 0`, and a separate grouped integer SUM theorem in Lean; five exact fixtures in Rust; simulator recomputation and a missing-before-image refusal in Python.
- `bqnf.sum_update_agrees_with_recompute` has no dependency on `bqnf.d1_d0` or on any `ext.bqnf` node.
- Entered the corpus rows from `docs/`, `wiki/`, `web/`, `normal_forms/`, and `overnight/`. Sixty are `OPEN` declarations of `proof_obligations`. The prose records are `PROSE_ONLY`. The two BQNF obligations already in the DAG were not repeated. This material was not replayed, and it does not discharge an obligation.
- Kept those rows in `dag/derivations/corpus/` and left the BQNF slice in `derivation_dag.json`. The checker composes the files. Dropped the duplicated intake copies. The three repeated Home name rows are the one record `src.wiki.home_name_mismatches`.
- Appended those readings to papers 02 through 08. Home regime 5 names `nf.physics.schlafli_regge`, `nf.physics.wdw`, and `nf.physics.page_wootters`. The files are `nf.physics.schlafli_nf`, `nf.physics.wdwnf`, and `nf.physics.pwnf`.
