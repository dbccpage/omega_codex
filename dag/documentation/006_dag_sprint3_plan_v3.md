# 006: DAG Sprint 3 — Plan v3: projection (papers from the DAG)

**AuthorityEffect:** None.

**Base revision:** `63bf4c312ac4ecd2c93c265f04f9c1abd212234a` (main; Sprint 2 PR #1997 merged).
**Inputs:** `002` architecture §S3 and Decisions item 1, `003` backlog §S3, `004` Plan v1 (census), `005` Plan v2 (object/edge/presentation contract), owner design ruling of 2027-01-01 (below).
**Trace data:** `dag/documentation/sprint3_pilot_trace.json` — the pilot's section trace and binding-apparatus census at the base revision.
**Scope:** Sprint 3 only. A projection *design*, tried on paper against one pilot paper. No paper, ledger, node or tool is modified; no binding is written; no index is built. Additions are documentation only, under `dag/documentation/`.

## 0. The owner's design ruling (2027-01-01, binding on this plan)

The owner, reviewing the `atlas/000-ATLAS-DAG` bridge-table design, ruled in substance: *papers should be projections of the DAG; a paper's claims should carry DAG IDs directly — claims and DAG nodes many-to-many — with no hand-maintained intermediate layer, because every hand-synced layer (paper → ledger → code/Lean files) is a place a busy human or an LLM will silently corrupt. An intermediate layer is acceptable only if it is generated and checkable, never hand-maintained.* The owner also recorded the standing pain this sprint must answer: `dag/derivations/` holds more good material than the papers, in a form nobody can survey from memory.

This plan adopts that ruling as its center: **the only hand-maintained binding record lives in the paper itself; every ledger, map and index downstream of it is a generated view with a `--check` mode.**

## 1. Pilot selection (confirmed)

`002`'s candidate is confirmed as the pilot: **PO-000, "Projection Obstruction for Factorized States"**, at `atlas/ANA-021-PROJ-OBS/000_projection_obstruction`, canonical version `v6.9.26` (`release_identity.json`: schema `po000.release_identity.v1`, status "republication candidate; not deposited"). `paper.md` blob `d7f78ab6…`, ledger blob `d49ee1a0…` at the base revision. It is the right pilot precisely because it is the estate's most developed paper: if the projection design works against its apparatus, it works against simpler papers; where it fails, the failures are the design's real requirements.

## 2. The trace: every section, bound or missing (`003` §S3 done-when, first clause)

The pilot's binding apparatus, censused at the base revision — five binding documents, all hand-maintained today:

| Document | Content | DAG IDs |
| --- | --- | --- |
| `paper.md` (~3,850 lines, 16 top-level sections) | the paper | **0** |
| `paper_claim_ledger.md` | 98 claim rows (53 in the 4-column table format; ~45 as republication bullet entries), local IDs (Q-*, EP-*, V6926-*), statuses PROVED/CHECKED/ASSUMED/OPEN/NOT COMPILED, evidence = prose sections, Lean files, tests, receipts | **0** |
| `paper_claim_ledger.yaml` | **147 claims**, a *different* local ID scheme (A1-style) | **0** |
| `paper_lean_reference_map.yaml` | claim → Lean references | **0** |
| `paper_rust_reference_map.yaml` | claim → Rust references | **0** |

Two facts deserve emphasis. First, **no binding document of the pilot references a DAG node ID at all** — the paper↔DAG binding is not stale or partial; it is absent. Second, the pilot's own two ledgers disagree with each other (98 vs 147 claims, disjoint ID schemes): the hand-maintained intermediate layer has already drifted *within one paper folder*, which is the owner's objection demonstrated on the pilot itself.

Section trace (table-format claims bound per section, from the trace data; every section's **DAG binding: missing**):

| Section | Ledger claims citing it | Kind |
| --- | --- | --- |
| Abstract | 0 | framing |
| 1. Introduction | 2 | mixed |
| Mechanism inventory | 0 | framing |
| 2. Structural Framework | 2 | claims |
| 3. Affine-Chart Criterion | 2 | claims |
| 4. Conditional Additive ℓ¹ Diagnostic | 2 | claims |
| 5. Exact Short-Time Density Production | 12 | claims (the paper's core) |
| 6. Worked Examples | 7 | claims |
| 7. Observer Visibility and the LGGR Gap | 7 | claims |
| Appendices A–C | 0 | apparatus |
| Data and Code Availability / Acknowledgments / References | 0 | apparatus |
| Supplemental formalization (2026-10-23) | 0 | claims, unbound even to the ledger tables |

16 of the 53 table claims carry no section reference at all. Per the done-when, this trace is the deliverable, not an embarrassment to soften: **at the base revision, a faithful projection of PO-000 from the DAG can produce the paper's framing and nothing else, because no claim in it is bound to the DAG.** Plan v3 therefore specifies the binding record (§3) whose absence the trace measures, the generator that consumes it (§4–§5), and the reporting that keeps every unbound claim visible until it is bound (§5.3).

## 3. The binding record (the one hand-maintained layer)

**Proposal Q1: claims carry their DAG binding inline in `paper.md`, at the claim site.** A claim statement in the paper is followed by a binding line in a fixed format:

```
<!-- bind: claim=Q-DUAL nodes=DER-#####,DER-##### stmt_sha=<node statement_sha256> rev=<node revision> -->
```

Contract:

- **Many-to-many, as the owner specified.** One claim may bind several nodes (a paper claim that assembles a route); one node may be bound by several claims in several papers (a lemma used everywhere). Neither side is a key for the other.
- **The local claim ID stays** (Q-DUAL, EP-ALG, A1…) as the paper-local label — deposits and external citations already use them — but it identifies the *claim in this paper*, nothing more. The binding line is the claim's only bridge to the DAG, and it lives where the claim lives, so editing a claim without touching its binding is a visible, checkable event (§4), not a silent drift in a separate folder.
- **The binding pins content, not just identity:** node ID + the node's `statement_sha256` + `revision` at bind time. If the node's statement later changes, the pin mismatches and §5.3 reports it — the paper is never silently re-pointed at a different claim than the one its author bound (Freeze, Decision A, applied to bindings: a changed node does not rewrite the paper's pin; it raises an unresolved item).
- **Framing binds nothing.** Sections that are framing or apparatus (Abstract, Mechanism inventory, Appendices in the trace) carry no binding lines, and the projection (§5) treats them as authored text, not as missing claims. Ordering and framing are the paper's own; proof edges never reorder a paper (`002`: "framing and ordering are distinct from proof edges").

Why this cannot be a computed view: the judgment "this prose claim *is* that DAG node" is an authorial act; no text similarity recovers it reliably (Sprint 2's NC1: same statement shape over different terms is a different claim). Why it is not the bridge table the owner rejected: there is no second document. The bridge folder's function — joining claims to the DAG — is performed by a line inside the paper and by generated views (§4); nothing else is hand-maintained.

## 4. The generated ledger (the intermediate layer, demoted to a receipt)

**Proposal Q2: `paper_claim_ledger.md` and the reference maps become generated files.** One generator (Sprint 4 package; specified here) takes exactly two inputs — the paper folder at a pinned revision and the DAG at a pinned revision — and emits:

- the claim ledger (every claim in paper order, its binding, the bound nodes' current statement hashes, buckets, three-axis presentation status per `005` §4, and evidence availability per the Sprint 1 classes);
- the Lean and Rust reference maps (derived from the bound nodes' artifacts — the maps stop being separate hand-kept documents and become two columns of the same generation);
- an unresolved-items section (§5.3).

`--check` mode regenerates and diffs against the committed copies: any difference fails the check. A human who edits a generated ledger has edited a receipt; the check exposes it at the next run. The md/yaml duplication is resolved by generation: both formats, if both are wanted, are emitted from the same run — they can never again disagree with each other, because neither is authored. (Whether the YAML survives at all is an owner item, §9: deposits may cite it.)

Precedent inside the estate: the TFQM atlas ledger is already generated from its DAG by `ops/dag_reports/build_atlas.py --write/--check`, and the wall atlas rebuilds from a pinned revision (`refresh_wall_atlas.py --revision`). Q2 generalizes a pattern the owner already trusts to the v2 DAG and to paper folders.

## 5. The projection spec

**Proposal Q3: a paper projection is a deterministic function of three pinned inputs** — (paper source revision, DAG revision, projection spec version) — recorded in a projection header emitted with the output:

```
projection: {paper: PO-000, paper_version: v6.9.26, paper_rev: <sha>, dag_rev: <sha>, spec: proj/1, generated: <generator version>}
```

- **Determinism:** same three inputs → byte-identical output. No timestamps, no model calls, no network. (The generator is a deterministic script in the `001_dag_audit.py` lineage.)
- **What the projection emits:** the paper's own text in the paper's own order (framing untouched), with each bound claim annotated by its binding's live status at the DAG revision (bound / pin-mismatch / node-missing / evidence availability / route conditionality per `005`), and the generated ledger of §4. **The projection generates no claims.** Text that is not in the paper does not appear; a claim whose binding fails appears with its failure, not with a substitute.
- **Dissent is preserved:** a bound node carrying a `refutes` link or a `discrepancy_record` (`005` §5.2, NC4) surfaces in the projection's Challenges annotation for that claim. A projection that drops a live challenge fails its acceptance test (§8).
- **Unresolved-item reporting (§5.3):** every projection run emits the full unresolved list, in the output, never only in a log: unbound claims (in the paper, no binding line), pin mismatches (bound, statement changed), missing nodes (bound ID not in the DAG at the pinned revision), stale/missing evidence on bound nodes (Sprint 1 classes), conditional routes (interim definition, `005` §5.4). For PO-000 at the base revision the honest first projection reports: **98 md-ledger claims and 147 yaml-ledger claims, 0 bound** — the unresolved list *is* the migration work list for Sprint 4, sized exactly.

## 6. Website views as query contracts

**Proposal Q4: the five views are contracts over the same two stores (papers + DAG) and the §7 index — no view owns data.** Existing machinery (the `codex_search/atlas` builders: `build_reader_site.py`, `build_dag_file_index.py`, `build_reconstruction_edition.py`, `refresh_wall_atlas.py`) already generates sites from pinned revisions; these contracts state what each view must answer, whichever builder serves it.

| View | Query contract | Inputs |
| --- | --- | --- |
| **Spine** | "Show the classification: nodes by rung/band, counts, the unaddressed set." | `codex_spine.json` + DAG at a revision |
| **Atlas** | "Show the papers: folders, versions, release status, per-paper binding coverage (bound/unbound counts)." | atlas tree + §7 index |
| **Frontier** | "What is open: OWED nodes by status (open/priced obligations), the conditional set (interim definition), unbound paper claims." | DAG + index |
| **Explorer** | "One node, whole context: statement, terms, routes (Sprint 2 output shape), challenges, and every paper claim that binds it." | DAG + index (node→paper direction) |
| **Papers** | "One paper, projected: §5 output at a chosen DAG revision, with its unresolved list." | paper folder + DAG + index (paper→node direction) |

Each view displays the revision it was built from; a view built from a stale index must say so (§7's control makes this checkable rather than aspirational).

## 7. The paper↔node index and its rebuild

**Proposal Q5: one rebuildable index, specified here, built by Sprint 4.** The index is the Sprint 2 P6 projection extended with bindings: entries `(paper_id, claim_id, section_anchor) ↔ (node_id, statement_sha256, node_revision)`, plus per-node reverse entries, plus per-paper coverage counts. Rebuild procedure (deterministic): scan all `atlas/**/paper.md` for binding lines at a pinned revision; read the DAG at the same revision; emit the index with both revisions recorded in its header; sort keys; byte-compare on re-run (rebuild twice, diff — the rebuild is the test).

**Stale-revision negative control (required by `003` §S3):** an index built at revision A, queried against a DAG at revision B ≠ A, must answer `STALE_INDEX` (with both revisions named) for any entry whose node's statement hash differs between A and B, and must refuse to present itself as current. Worked on paper: rebuild the index at the base revision; take DER-12300 (hypothetically bound by a future claim); at any later revision where DER-12300's statement changes, a Papers-view query through the old index returns the claim flagged `pin-mismatch / STALE_INDEX`, never the new statement silently substituted. The control fails — and the index design fails — if any code path returns B-content under an A-header.

## 8. The unclaimed-nodes report (the derivations survey)

**Proposal Q6: the reverse census.** From the same index: every DERIVED node bound by *no* paper claim, grouped by spine assignment and layer, with statement first-lines — a surveyable table of contents for the corpus the owner cannot hold in memory. At the base revision the report degenerates honestly (PO-000 binds 0 nodes; estate-wide binding coverage is whatever other papers carry inline, which today is also zero in the v2-DAG ID scheme — the report's first real run will show ~4,802 unclaimed, and that number *is* the finding). Its value compounds as Sprint 4 binding packages land: each package's acceptance includes the report's delta. This is the discovery instrument for `dag/derivations/`'s dark matter: not a search box, a *map of what exists and is unclaimed*.

## 9. What this sprint does not do; owner items

No paper is edited; no binding line is written anywhere (PO-000's binding migration is a Sprint 4 package, sized by §5.3's unresolved list); no ledger is regenerated; no index is built; the bridge folder `atlas/000-ATLAS-DAG` is untouched (its generated-ledger function is superseded *by this design* for v2-DAG papers; retiring or re-pointing the folder itself is an owner decision, not a sprint act). No PostgreSQL anything (discard ruling). Sprint 4 (packaging) is the next sprint and is **not** authorized by this plan.

Owner items: (1) the YAML ledger — keep as a second generated format, or retire it once generation lands? (2) Binding-line syntax (HTML comment as proposed, vs a visible footnote style) — the comment keeps the paper clean for deposit; a visible marker makes bindings auditable by eye. (3) Whether the first binding package should be PO-000 itself (largest, most valuable, hardest) or a small paper first (the saga's usual pilot-small rule argues small; PO-000's unresolved list argues it is the only honest test).

## 10. Receipts

Pilot census and section trace at the base revision (this PR: `sprint3_pilot_trace.json`); Sprint 1 census (`004`) for availability classes; Sprint 2 contract (`005`) for status vocabulary, route output and conditional definition. Changed files: exactly two new files under `dag/documentation/`.
