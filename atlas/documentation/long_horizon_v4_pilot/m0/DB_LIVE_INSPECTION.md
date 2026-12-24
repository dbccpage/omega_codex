# Live DB M0 inspection — PR #1590 supplement

Observed 2026-12-24T11:01Z, read-only role `arlo_ro`, PostgreSQL 19.0
(x86_64-windows), database `omega_codex`, 10,280,712,735 bytes.
Extensions: vector 0.8.7, btree_gist 1.9, plpgsql. No writes/DDL.
Exact counts: `db_catalog_counts.tsv` (count(*) per table, same session).

## Schemas (exact)

| schema | tables | views | functions | state |
|---|---:|---:|---:|---|
| codex_derivations | 15 | 0 | 2 search | populated |
| codex_studio | 36 (+1 partitioned receipt, 5 partitions) | 6 | 2 | populated, alembic `0002_corpus_and_atlas` |
| eschaton_lean | 9 | 0 | 0 | populated |
| omega_library | 9 | 1 | 4 | populated |
| omega_memory | 23 | 0 | 2 hybrid search | populated but RLS-hidden (below) |
| codex_search | 0 | 0 | 6 fused/lane search | functions only |
| public | 0 | 0 | — | empty |

Constraints: 957 total (PK 92, FK 117, check 152, unique 9,
exclusion 18 temporal gist in codex_studio, not-null rest).
Indexes 180. Triggers 0. Only cross-schema FK:
`omega_memory.git_dag_sync_manifests → codex_studio.snapshot_rev`.

## omega_memory RLS finding (P0 for inspection)

19 of 23 omega_memory tables have row security ENABLED with **zero
policies** in pg_policies. Non-owner roles therefore see 0 rows
regardless of population: claim_versions, inference_steps,
step_premises, evidence_links, verification_runs, edge_transitions,
motivation_links, artifact_locators, retrieval_chunks, snapshots,
term_versions etc. all count 0 to arlo_ro while reltuples estimates
are 10^4–10^5 and heap sizes are hundreds of MB. Visible tables:
claim_sections 136,750 exact, dag_receipt_refs 31,985,
dag_receipt_blobs 2,193, git_dag_sync_manifests 28.
**Zero here is visibility, not emptiness.** Owner action to unblock:
`ALTER ROLE arlo_ro BYPASSRLS;` or SELECT policies per table.
Manifest counts (below) are the only current population evidence
for the hidden tables; they are supplied-by-writer, not recomputed.

## Reconciliation 4,802 / 11,231 / 23,661 vs 23,668

- Nodes 4,802 exact in three places: codex_studio.dag_node,
  codex_derivations.dag_claim_object, manifest claim_versions.
- Edges: derivations dag_morphism 11,231 exact
  (supplies_terms 4,982 + motivates_bridge 2,837 + extends_to 1,971
  + derives 1,441); studio dag_edge 11,233 exact = 11,231 at rev 1
  + 2 at rev 13, kinds derives 1,443. The +2 derives edges are the
  entire discrepancy; temporal valid_during rows, not duplicates.
- Lean checks 23,661/23,668: no DB relation carries either number.
  Nearest: proof_anchor lean4 current 29,311 / total 31,248;
  eschaton claim_binding 2,017. Both manifest figures remain
  UNRECONCILED against live DB; denominator must come from Git v2
  manifest generation, not DB.

## Writers / snapshots evidence

- codex_studio.snapshot_rev: 9 revs (1,2,5,7,10,11,12,13,18),
  parent chain, 2026-11-28 → 2026-12-07. Temporal tables carry
  valid_during exclusion constraints; node_statement rev distribution
  4,802@1 + 558@18 etc. Receipt partitions exist, all 0 rows:
  receipt writing is not active in DB.
- omega_memory.git_dag_sync_manifests: 28 syncs, projection
  `omega_codex.direct_git_dag/1`, each pinning snapshot_revision,
  input/projection/database sha256 and studio rev. Latest
  2026-12-07: claim_versions 4,802, edge_transitions 11,231,
  inference_steps 6,680, step_premises 8,394, evidence_links 4,930,
  verification_runs 2,191, gate_receipts 0, edge_terms_docs 0.
  Physical claim_sections 136,750 ≈ 28 snapshots × ~4,880:
  snapshots accumulate, not replace. Same for dag_receipt_refs.
- eschaton_lean feeds complete: inventory 195,860, internal 133,706,
  external 3,984,687 decl rows; decl exact 4,118,393
  (external 3,984,687 + internal 133,706). source exact 199,671
  (external 190,117, omega_codex 4,932, genesis collections 749,
  release rows with origin paths). disposition 195,860
  (reference 191,568; retained 4,021; identical/CRLF archival 364).
  import_edge 433,893. kernel_record 0, graph_feed 2.
- omega_library: work 11,493, span 547,378, text_body/embedding
  533,751 each, model BAAI/bge-small-en-v1.5 dim 384;
  embed_job/embed_claim/neighbor 0.
- codex_derivations: derivation_object 11,416, section 63,123,
  text_body 11,296, claim_morphism 10,854
  (cites 7,419, receipt_for 2,005, owns 1,429, ledger 1),
  object_relocation_morphism 1,308, derivation_embedding 0.
- Activity at observation: only arlo_ro + pgAdmin sessions.
  No application writer connected; actively-written = not evidenced
  at observation time, last writes 2026-12-07 by manifest/snapshot.

## Answers to §2 questions (scoped)

- claim_versions/snapshots/edge_transitions: RLS-hidden; manifest
  counts only. Distinct statements/revisions NOT recomputed — BLOCKED
  on RLS bypass.
- inference_steps/step_premises/motivation_links/edge_terms_docs:
  hidden; manifest: steps 6,680, premises 8,394, motivation 2,837,
  edge_terms_docs 0 in every manifest (genuinely empty per writer).
- evidence_links/verification_runs/gate_receipts/artifact_locators:
  hidden; manifest evidence 4,930, verification 2,191,
  gate_receipts 0 always, locators 14,455.
- derivations objects/sections/morphisms/relocations: exact above;
  text bodies present (354 MB total relation).
- eschaton source/decl/disposition/import_edge/claim_binding/
  kernel_record: exact above; kernel_record empty — no kernel
  receipts in DB. claim_binding 2,017 rows / 1,987 claims / 999 paths.
- Studio temporal relvars: exclusion-constrained valid_during,
  as-of functions kwik_kwio_as_of + artifact_receipt_freshness_at.
- Embeddings: library + studio node_embedding 4,802 populated;
  derivations embedding empty. codex_search fused_search lanes exist
  as functions; no tables.

## Remaining BLOCKED

omega_memory population recomputation (RLS), 23,661/23,668
denominator, writer code identity (no app session; Git-side),
receipt/gate authority (0 rows), kernel_record authority (0 rows).

## omega_memory recomputation after BYPASSRLS (2026-12-24T11:16Z)

Owner granted `arlo_ro` BYPASSRLS; rolbypassrls verified true.
Read-only exact counts now in `db_catalog_counts.tsv`. Physical rows
are snapshot accumulation, not distinct mathematical objects:
29 snapshots (2026-11-28→2026-12-07, all published), 28 manifests;
first snapshot `48ea15d4…` has no manifest and anomalous bulk
(sections 54,461, chunks 68,130, evidence 23,014 vs ~4,880/5,135/
4,880 later).

| table | physical | distinct / per-edition |
|---|---:|---|
| claim_versions | 139,258 | 29×4,802 claims; statement_sha 5,364; content_sha 5,373 |
| inference_steps | 193,720 | 29×6,680 step_ids; 4,770 conclusions |
| step_premises | 243,478 | 26×8,396 + 3×8,394; all jointly_required |
| evidence_links | 159,764 | 27,944 evidence_ids; 4,802 claims; 839 source blobs |
| verification_runs | 61,323 | 25×2,190 + 3×2,191 run_ids; 1,986 claims |
| edge_transitions | 314,468 | 28×11,231; 11,233 distinct edge_ids |
| motivation_links | 82,221 | 26×2,835 + 3×2,837 |
| artifact_locators | 404,690 | 25×14,453 + 3×14,455; 4,802 targets |
| retrieval_chunks | 212,032 | 29 snapshots; 79,024 record_sha |
| claim_subjects | 321,941 | 28×11,102 + 11,085 |
| claim_version_terms | 152,569 | 29×5,261 |
| term_versions | 3,480 | 29×120 terms; 250 content_sha |
| gate_receipts / edge_terms_docs | 0 / 0 | genuinely empty, confirms writer |
| neighbor_edge/research_notes/storage_objects | 0 | empty |
| subject_systems | 7 | — |

Claim revision reality: 4,233/4,802 claims have one content payload
across all 29 editions, 567 have two, 2 have three; statement
payloads 4,240 single / 562 double. `claim_version` is the snapshot
revision hash, not a per-claim mathematical revision. Latest edition
status: ESTABLISHED 2,072, OPEN 1,352, DISCHARGED 1,279, rest 99.
Terms: 110/120 have two content payloads, 10 have three.

Inference: grouping declared_derivation vs structural_dag_inferred
both present (structural ≈25,630/edition-equivalent rows physical
share); methods stated_derivation, edge_extends_to,
lean4_constructive_derivation, registered_rust_check_unverified,
recorded_execution_check, rust_executable_verification. Premises per
step_id across editions are multiples of 29; no exact duplicate
premise tuples. Repeated lemma applications are preserved as rows
but premise slot/order is not in schema (no ordinal column).

Evidence: roles dag_statement 139,177, derivation_prose 9,396,
canonical_card 2,370, rust_check 2,184, lean_proof 1,985,
lean_receipt 1,985, registered_mention 1,803, asserted_section 864.
Verification: RETAINED stored_receipt byte_binding 56,062;
PASS source_bound_rust_receipt 5,261; 2,048 receipt_sha, 67 commits.
Gate receipts remain 0: no gate authority in DB. Edge gate_status
all LEGACY_UNATTESTED. Artifact health: PRESENT local_disk 285,203,
lean_decl 53,945; MISSING local 2,674 + lean 1,638;
UNVERIFIED_EXTERNAL rust 55,434 + uri 56; truncated/omitted flags 0.

Manifest reconciliation: writer counts are per-edition and match
physical per-edition rows exactly for claim_versions, inference,
premises, evidence (except first snapshot), verification, edges,
motivation, artifacts, chunks, subjects, terms. Physical totals =
sum over editions; no contradiction. Remaining BLOCKED: 23,661/
23,668 denominator (Git-side), writer code identity, gate/kernel
authority (0 rows).
