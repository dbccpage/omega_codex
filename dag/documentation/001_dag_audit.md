# 001: DAG audit (Sprint 0, light sample)

**AuthorityEffect:** None.

**Scope:** `dag/v2`, `dag/derivation_dag.json`, the `paper.md` files under `atlas/`, and a few documents in `dag/documentation/`. Measured at `98da71b0a4` with Python 3.13.18 by `python3 -I dag/documentation/001_dag_audit.py` (exit 0). This checks structure and path existence only. It does not replay a proof, compare file hashes, or read claims.

## Checked

| Item | Result |
| --- | --- |
| Nodes / edges | 4,802 / 11,231 |
| Buckets | DERIVED 2,096, OWED 2,696, IMAGINED 10 |
| Edge kinds | `supplies_terms` 4,982, `motivates_bridge` 2,837, `extends_to` 1,971, `derives` 1,441 |
| Duplicate ids, dangling edges, one-sided edge links | 0 |
| Cycles (all edges, and deductive edges) | none |
| Longest deductive chain | 147 edges |
| v1 and v2 | same node ids, same edge count |
| Empty `holds_on` | 0 |
| Edge `gate_status` | `LEGACY_UNATTESTED` on all 11,231 |
| Edges with a terms document | 0 |
| Node `gate_status` | LEGACY_UNATTESTED 2,377, OWED 1,427, APPROVED 998 |
| Lean paths named by nodes | 634 of 969 are not in the tree |
| Rust check paths named by nodes | 688 of 688 are not in the tree |
| Document paths named by nodes | 871 of 2,199 are not in the tree |
| Atlas papers that cite any node id | 12 of 54 (129 distinct ids) |

## What this means

1. **The graph is well formed. Its links to evidence are not.** There is no cycle or broken edge, but much of what nodes point to has moved or gone.
2. **The validator cannot run from this tree.** `dag/v2/README.md` and `AGENTS.md` use `code/rust`, which is absent. Rust moved to the root `src/` (the last commit touching `code/rust` is `a23389c7c7`, 2026-12-29, "rust code consolidation"). The v2 Python tooling directory named in the README is also absent.
3. **Edge terms are a stated rule with no data.** The README requires an approved terms document on deductive edges. None exists; every edge is tagged as legacy.
4. **Papers cannot yet be projected from the DAG.** Most do not cite it, and nodes hold a title and statement, not the prose, order or figures of a paper.
5. **59 DERIVED nodes sit below an open proof obligation** along deductive edges. The README lists 24 conditional ids. The difference may come from how `extends_to` is counted; Sprint 1 should settle it.

## Earlier measurements (not re-run here)

- At `4ffd93ccac`, with `locator_binding` in the PostgreSQL projection: 14,406 evidence locators, of which 1,594 match, 7,308 are stale, 3,319 name a missing path and 2,185 are unverified external. About 1,620 missing files had identical bytes at another path.
- The 2026-12-24 "Reference update" rewrote paths inside hash-pinned files. It is a likely cause of many stale entries (confirmed on two files).
- `dag/lean4_fm_placement.tsv` maps old `lean4/` paths to `fm/lean`; some destinations have since been merged.
- `omega_engine/pmo/plans/normal_forms_atlas_followup.md` lists F1 to F7. F1 (stale locators), F2 (dead links), F3 (claims-to-DAG audit) and F4 (stale policy) belong to this saga. F6 was fixed in PR #1895.
- `dag/documentation/01_dag_store_and_schema.md` already records: no edge kind for refutation, no record of failed arguments, sparse provenance fields.

## Constraints and noted mess

- `dag/v2/` receipt paths are bound by hashes. Do not rename or move them.
- Lean lives in `fm/lean`, which also holds a very large imported `Math/` tree. Any Lean inventory must separate project proofs from imported ones.
- All Rust is to live under the root `src/`, which is a mess now. Cleanup is deferred.
- A last known copy of most Rust from the Anomalon repository is in `omega_engine/crates_rs` (`b25aee1379`), placed to roughly match its old location. It is a source for recovery, not the final home. Its workspace lists two members that are not there (`omega_economics`, `omega_mub`), so Cargo cannot load it.
- Of the 688 Rust check paths named by nodes, 58 have a file of the same name somewhere in the tree (a name match only, not a content match). Older copies are in git history: the one path checked, `test_power_chart_selector.rs`, exists at `bf3e2750ec`.

## Open (not looked at)

Hash-level staleness at this commit, PostgreSQL contents, Aleph IR, Woland, taxonomy quality, and how many of the missing files can be recovered.
