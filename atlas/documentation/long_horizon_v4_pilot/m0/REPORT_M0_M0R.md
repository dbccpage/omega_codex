# Long-horizon v4 — M0 + M0-R (scoped staging, no push)

Date: 2026-12-24. Repo `dbccpage/omega_codex`. Method: GitHub CLI
`/opt/hatch/bin/github call-read-tool` only, strictly sequential, 2.5 s throttle,
abort-on-429 fence (never triggered; 56 read calls, all exit 0). Raw receipts in `raw/`.
No repository mutation, no push, no DB access.

## Drift (baseline → current main)
- Baseline `35f96c06c7cbf825f10268437195fbb3448cf0f4` (PR #1586 merge) **is an ancestor**
  of current main head `abd3e1832081ea790b022d5b080ca07a5a802384` ("housecleaning (#1589)",
  2026-12-24T10:41:39Z). Drift = 6 commits: #1587 Delete _ow, #1588 cogops consolidation,
  #1589 housecleaning (each merge + branch commit). See `drift.tsv`.
- Scoped effect: `atlas/` root 45→46 entries (`atlas/999_consolidation` added,
  `atlas/ANA-006-COGOPS` tree changed); `atlas/documentation/{anomalon_cosmos,claims_and_dag}`,
  `dag/`, `dag/v2/` listings **byte-identical tree/blob SHAs baseline vs main** (all UNCHANGED
  in `relocation_relation.tsv`). Re-pin to `abd3e183` (or later authorized HEAD) before M1;
  do not reset to baseline.

## Coverage — PARTIAL by construction
`get_file_contents` returned listings (path/type/size/blob SHA) and, for single files, only
"successfully downloaded (SHA: …)" — **no file bodies**. Blob SHAs match Appendix A prefixes
(e.g. anomalon README `3178c1b81c2e`, claims README `b91ada3197da`, dag README `3977a3f3a77e`,
v2 README `4481b418eef2`), so existence/identity at main is verified; content claims are not.
`PROVENANCE.json` (2,280,817 B) too large for CLI display. Large payloads inventoried by
size/SHA only: `atlas_claim_ledger.md` 10.5 MB, `atlas_claim_map.yaml` 9.2 MB,
`derivation_dag.json` 16.9 MB. Every row is labelled PARTIAL in the TSVs; a listing is not a review.
Recursive subtree coverage (dag/v2 nodes/edges, anchor subdirs, taxonomy files) was **not**
enumerated — scoped to atlas/documentation + dag anchors per task. M0 exit is therefore
**PARTIAL**, not complete.

## Anchors (all 11 exist at main; `anchors.tsv`)
ANA-000/007/008/200/300/301/302/310/311/320/999 all present. Notable: ANA-302 and ANA-320 and
ANA-310/311 top levels show no `paper.md` in listing (subdirs/code/docs; ANA-310 has
`PATH_MAP.tsv` + `PROVENANCE_AND_CREDITS.md`); ANA-999 has only the two research subdirs
(consistent with Appendix B). Directory existence ≠ conceptual equivalence (v4 M0-R).

## Relocation relation (`relocation_relation.tsv`, 70 rows)
Scoped base→main rows are all UNCHANGED. Historical rows are Appendix-A-derived and marked
AMBIGUOUS/RELOCATED with old blob SHAs **unknown** (pre-relocation tree at `a70bfa18` not
fetched in this scope) — byte identity is not claimed for ANA-666→ANA-000. Historical
citations must keep old path + commit; active refs re-anchor; hash-bound dag/v2 receipts
must not be rewritten to look current.

## Broken / historical references (`broken_historical_refs_scoped.tsv`)
Code search at main (sample ≤30/file-list per query, no line context — classification is
candidate, not adjudicated):
- `atlas/papers` in `atlas/documentation`: **9 files** (incl. both READMEs, claim_ledger,
  crosswalk.tsv, canonical_aleph_verification, classify_ana_education.py) — candidate
  broken-active or intentional-historical, unresolved without bodies.
- `atlas/papers` in `dag`: **385 files** total (30 sampled) — the dominant reference debt;
  many are likely v2 node/receipt locators (hash-bound: preserve + add current equivalent,
  never launder).
- `ANA-666` in atlas/documentation: 2 files (alignment + README) — intentional-historical candidate.
- `ANA-666` in dag: 29 files — historical IDs inside DAG records; renumbering forbidden.
- Repo-wide context: `atlas/papers` 739 files, `ANA-666-ONE-AND-ALEPH` 33 files.
- False-zero guard: OR-queries returned 0 (unsupported syntax) and were rerun as single terms;
  `eschaton_lean` exact term = 0 hits at main (schema name may not appear in code).

## Writers matrix (`writers_matrix.tsv`, 11 fact classes)
Confirmed by search/listing: `dag_v2_gate.rs` + `validate_derivation_dag.rs`
(`code/rust/checks/checks_g03/bin/`), `PostgresGitDagSync`
(`omega_engine_applications/.../postgres_git_dag_sync.py`, tests
`test_git_dag_receipt_bindings.py`, `test_direct_git_dag.py`), anomalon generators/checker
in-dir, `dag/taxonomy/` (19 entries). **Unresolved:** actual generator/writer for
claims_and_dag ledger/map/PROVENANCE and reconstruction artifacts; authored-vs-generated
for dag v1/v2; `migrate_v1_to_v2`/`derivations_pg_prep` appear only in docs (no writer
file in sample); `git_dag_projection.py` not in its own search sample (docs+sync+tests only);
which code actually runs in CI; search/embedding/API writers; conflict rules beyond Git.
v4 §2.3 contracts (projection reads v1, validates v2 binding; reciprocal adjacency;
migrated-baseline ≠ strict; path-bound receipts) are **supplied, not re-verified** — bodies
were not returned. v2 manifest counts (4,802 nodes / 11,231 edges; 23,661 vs 23,668 Lean
checks) likewise supplied, not recomputed; manifest blob at main `7c719d659660`.

## Database — BLOCKED
No DB access. `db_inventory.tsv`: codex_studio (45 code hits), omega_memory (58),
omega_library (31) documented-in-code; codex_derivations/eschaton_lean only via appendix/
supplied catalog (15/23/9 tables, SHA-256 `8324c54f…`, historical). Migrated/deployed/
populated/actively-written all BLOCKED. Deliverables: `db_inspection_readonly.sql`
(read-only transaction, catalog/constraint/index/trigger/RLS/function inventory, exact-count
templates gated on discovered columns) and `db_staging_fixture.sql` (synthetic, labelled,
antijoin + path-migration mechanics; **unrun** — no psql locally; not staging parity).

## Minimal repair proposal (M3 work item, needs owner authorization — not done here)
1. Fetch bodies (checkout or raw) for the 9 atlas/documentation `atlas/papers` files;
   classify each hit active vs historical; repair active ones at their generator, regenerate.
2. For dag's 385: separate hash-bound receipts/nodes (preserve + alias table) from active
   docs/code locators (re-anchor); Q16 denominator = captured active links only.
3. Identify claims_and_dag + dag v1/v2 generators before editing any generated file.
4. Re-pin authorized HEAD; fetch pre-relocation tree at `a70bfa18` to fill old blob SHAs.

## Files
`drift.tsv` · `source_manifest_scoped.tsv` (141) · `anchors.tsv` (11) ·
`relocation_relation.tsv` (70) · `broken_historical_refs_scoped.tsv` (130 sample rows) ·
`writers_matrix.tsv` (11) · `db_inventory.tsv` (5) · `db_inspection_readonly.sql` ·
`db_staging_fixture.sql` · `fetch_m0.py`/`fetch_m0b.py`/`build_m0.py` · `raw/` receipts.

## Live DB supplement (2026-12-24)

Live inspection executed read-only; see `DB_LIVE_INSPECTION.md` and
`db_catalog_counts.tsv`. Supersedes the BLOCKED database section
above except omega_memory population recomputation, which remains
BLOCKED by row security with zero policies (19/23 tables invisible
to non-owner roles). Nodes 4,802 and edges 11,231 reconciled exact;
studio dag_edge 11,233 = +2 rev-13 derives edges. Lean-check
23,661/23,668 not present in DB, still unreconciled.

## HOLD repair supplement (2026-12-24)

Exhaustive Git-tree verification at pinned commits: relocation
UNCHANGED 66/66, anchors 11/11, source manifest 141/141;
atlas/documentation reference grep exhaustive at abd3e183
(atlas/papers 14 files, ANA-666 2) with dispositions in
`broken_historical_refs_scoped.tsv`. dag/ reference counts remain
search-sampled (exhaustive grep incomplete, promisor timeout) and
are labelled PARTIAL. db_inventory/db_catalog_counts carry per-row
observed provenance; inspection SQL P0 catalog columns fixed with
static control in `m0/tests/check_m0_static.py`. See REPAIR_NOTES.md.
