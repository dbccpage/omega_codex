# M1 — Schema crosswalk (additive only; live state observed 2026-12-24, cells unreconciled)

Existing-relation names below are taken from prompt §2 (M0 inventory
leads) and §3. Live schema was later observed read-only 2026-12-24
(../m0/DB_LIVE_INSPECTION.md, ../m0/db_catalog_counts.tsv), but **no cell
below has been reconciled against those observed relations yet**. Every "existing" cell is
therefore a hypothesis to verify at M0 (documented / migrated /
deployed / accessible / populated / actively written are distinct
states, §2.5). The candidate delta is additive: new schema
`m1_candidate`, no alteration of existing relations, no DAG v3, no
new canonical graph files (§2 M0 exit, §6). Where an existing
relation already carries a distinction, the correct move is to
extend/verify it and shrink the candidate, not to duplicate it.

| Distinction (§3) | Prompt-named existing lead | Candidate delta | Verify at M0 |
|---|---|---|---|
| Program/paper/membership, aliases | Atlas flat `ANA-*` dirs; historical mappings; taxonomy (`SourceTaxonomy.tsv`) | `program`, `paper`, `program_paper_membership`, `alias` | Is membership anywhere relational, or only directory-implied? Alias history for `ANA-666-…`? |
| Manuscript revision / span | `codex_derivations` objects/sections/text bodies/relocations; source maps | `manuscript_revision`, `source_span`, `span_reanchor` | Truncation? Path reuse? Byte/line anchors or path-only? |
| Occurrence / assertion unit | local + Atlas claim ledgers; `atlas_claim_map.yaml` | `occurrence`, `occurrence_span`, `asserted_unit` | Clause-level units anywhere, or paragraph/claim-level only? |
| Claim / mathematical revision | `omega_memory.claim_versions`, `term_versions`, `snapshots`, `edge_transitions` | `claim`, `claim_revision`, `term_revision` | Does claim_version→snapshot_revision mint revisions on publication/evidence? Context stored? |
| Binding / registration | `source_crosswalk.py`, `reviewed_language_pairs.json`, DAG v2 nodes/edges/proposals | `candidate_link`, `registration_alternative`, `alternative_target`, `fidelity_admissibility_policy` (35-table candidate) | Candidate vs reviewed separated? Joint (AND) vs alternative (OR) representable, or flat edges? |
| Context / terms | `edge_terms_docs` (v2 manifest: zero terms documents at pin), `term_versions` | `context`, `context_binder`, `context_assumption` | Binder scope/sort, definition versions, theory/logic recorded? |
| Lineage / equivalence / aliases | `edge_transitions`, relocations, historical Atlas mappings | `lineage_event/input/output`, `alias` | Split vs rename distinguishable? Retraction/tombstone? |
| Proofs / evidence / review | `inference_steps`, `step_premises`, `motivation_links`, `evidence_links`, `verification_runs`, `gate_receipts`, `dag_receipt_refs`, `artifact_locators`, `eschaton_lean.{source,decl,disposition,import_edge,claim_binding,kernel_record}` | `inference`, `premise_use`, `evidence_run`, `artifact`, `review_decision`, `support_route`, `route_obligation`, `attribution` | Set keys losing repeated premise uses? Grouping origin/approval? Custody states? Issuer/policy on receipts? |
| Release | Studio snapshots, temporal relvars, v1/v2 manifest + reciprocal adjacency, migrated vs strict gates | `release`, `release_claim`, `release_component` | Component pinning (policy/projector/schema) or commit-only? Same-commit re-evaluation? |
| Ideas/questions/objections (§1 durable outcome) | research notes, proposals (`dag/v2/proposals/`) | reuse `claim` kinds `question`/`conjecture` + `attribution`; no separate idea store in candidate | Searchable with origin/maturity/scope? Links to later formalization? |

Alternatives considered (§2 M0 exit criteria — smallest reversible
change): (a) keep present split + compatibility views — preferred
where M0 shows the distinction already carried; the candidate
relations then become views, not tables. (b) extend Studio — viable
if its snapshot/temporal semantics match §3.9 and its FK from
`codex_derivations` indicates it is the live hub; unverified.
(c) refactor Memory in place — rejected for the pilot: destructive,
and §6 requires additive/reversible. (d) database-primary registry
with deterministic Git export — deferred past pilot; Git remains
source for paper words and code, database for projections/queries,
per §1. Rollback of the candidate as staged: drop the isolated
`m1_candidate` schema; nothing existing was touched.
