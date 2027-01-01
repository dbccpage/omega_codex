# 001: DAG audit (Sprint 0, light sample)

**AuthorityEffect:** None.

**Scope:** `dag/v2`, `dag/derivation_dag.json`, the `paper.md` files under `atlas/`, and a few documents in `dag/documentation/`. Measured at `98da71b0a4` with Python 3.13.18 by `python3 -I dag/documentation/001_dag_audit.py` (exit 0). This records the original script's limited working-tree census, not the result of its revised version below. It did not replay a proof, compare hashes, inspect reverse links from nodes to edges, or establish claim validity.

## Original Sprint 0 measurements (historical)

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
| Lean paths named by nodes | 634 of 969 not found in the working tree |
| Rust check paths named by nodes | 688 of 688 not found in the working tree |
| Document paths named by nodes | 871 of 2,199 not found in the working tree |
| Atlas papers with a node-ID-shaped regex hit | 12 of 54 (129 distinct matches) |

## What this means

1. **No cycle, dangling edge or missing edge-to-node backlink was reported by the original census.** This is not a full schema, reverse-link, parity or receipt validation. A missing path is not proof of deletion; much of the evidence may have moved.
2. **The documented validator entry points are stale.** `dag/v2/README.md` and `AGENTS.md` use `code/rust`, which is absent. Rust moved to the root `src/` (the last commit touching `code/rust` is `a23389c7c7`, 2026-12-29, "rust code consolidation"). The v2 Python tooling directory named in the README is also absent. A replacement or recoverable validator has not been established; S1 must locate it without rebuilding Rust.
3. **No terms documents are linked from edges in the original census.** The README describes approved terms documents for strict deductive transitions. The census found no linked terms documents on edges; every edge is tagged as legacy. This is a recorded migrated baseline, not new authority or evidence of discharge.
4. **Paper projection is not established.** Regex hits are not claim-to-section bindings or even necessarily valid IDs. The existing claim ledgers, dossiers, artifact locators and builder must be surveyed before deciding what is missing.
5. **59 DERIVED nodes were reachable from an open proof obligation** along edges marked deductive. The README lists 24 conditional IDs. Reachability flags a review candidate, not a finding that its proof is invalid or that every alternative route requires that obligation. S1 must reconcile the actual IDs, route/term semantics and definitions.

## Earlier measurements (not re-run here)

- At `4ffd93ccac`, with `locator_binding` in the PostgreSQL projection: 14,406 evidence locators, of which 1,594 match, 7,308 are stale, 3,319 name a missing path and 2,185 are unverified external. About 1,620 missing files had identical bytes at another path.
- The 2026-12-24 "Reference update" rewrote paths inside hash-pinned files. It is a likely cause of many stale entries (confirmed on two files).
- `dag/lean4_fm_placement.tsv` maps old `lean4/` paths to `fm/lean`; some destinations have since been merged.
- `omega_engine/pmo/plans/normal_forms_atlas_followup.md` lists F1 to F7. F1 (stale locators), F2 (dead links), F3 (claims-to-DAG audit) and F4 (stale policy) belong to this saga. F6 was fixed in PR #1895.
- `dag/documentation/01_dag_store_and_schema.md` records no edge kind for refutation, partial countermodel representation and sparse provenance. Existing `claim_role`, `discrepancy_record`, `related_results`, and `EdgeTermsDoc.countermodels_and_excluded_scope` must be evaluated before adding fields.

## Constraints and noted mess

- `dag/v2/` receipt paths are bound by hashes. Do not rename or move them.
- Lean lives in `fm/lean`, which also holds a very large imported `Math/` tree. Any Lean inventory must separate project proofs from imported ones.
- All Rust is to live under the root `src/`, which is a mess now. Cleanup is deferred.
- A last known copy of most Rust from the Anomalon repository is in `omega_engine/crates_rs` (`b25aee1379`), placed to roughly match its old location. It is a source for recovery, not the final home. Its workspace lists two members that are not there (`omega_economics`, `omega_mub`), so Cargo cannot load it.
- Of the 688 Rust check paths named by nodes, 58 have a file of the same name somewhere in the tree (a name match only, not a content match). Older copies are in git history: the one path checked, `test_power_chart_selector.rs`, exists at `bf3e2750ec`.

## Open (not looked at)

Hash-level staleness at this commit, PostgreSQL contents, Aleph IR, Woland, taxonomy quality, and how many of the missing files can be recovered.

## Revised lightweight audit (review)

`python3 -I dag/documentation/001_dag_audit.py --self-test` exercises seven synthetic cases, including reverse/extra/duplicate backlinks, dangling endpoints, a same-count changed edge, mismatched statement/hash, cycles and duplicate IDs. Run the script without arguments from the repository root on a clean tracked DAG/paper checkout. It emits JSON with the revision, counts, exact committed path membership, resolved versus unresolved paper regex hits, deductive ancestor candidates, v1/v2 core content and edge multiset parity, statement hashes, and manifest v1 hash and node/edge count checks; it exits nonzero for structural/parity defects. It does not implement the schema/terms/gate validator or check artifact bytes, receipt bindings, theorem signatures, paper claim alignment, or every manifest field. The revised script passed all seven self-tests and a synthetic committed Git fixture (valid exit 0, dirty checkout refused, invalid backlink exit 1) on Python 3.12.16. On the full repository it first failed on v1 field names; after that fix it exits 0 at `8eff968a0a` (Python 3.13.18) with no structural or parity defect. The path, depth and ancestor counts match the table above. Its stricter paper pattern finds 128 distinct matches (129 before): 101 are node ids and 27 are not. S1 still reconciles the ancestor candidates.
