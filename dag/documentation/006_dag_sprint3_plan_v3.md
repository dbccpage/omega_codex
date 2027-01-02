# 006: DAG Sprint 3 — Plan v3.1: projection (papers from the DAG)

**AuthorityEffect:** None.

*Revision note (v3.1): contract corrections per the owner review of PR #2028 (AMBER, 2027-01-01). The trace census is corrected and fully accounted (§2); the binding contract is rebuilt with independent pins, paper-side hashes and typed roles (§3); migration is lossless by invariant (§4.3); freshness, stability and validity are separated (§7); the generator implementation is pinned (§5); dissent propagates over routes (§5.4); owner decisions remain open, with recommendations labelled as recommendations (§9).*

**Base revision:** `63bf4c312ac4ecd2c93c265f04f9c1abd212234a` (main; Sprint 2 PR #1997 merged).
**Inputs:** `002` architecture §S3 and Decisions item 1, `003` backlog §S3, `004` Plan v1 (census), `005` Plan v2 (object/edge/presentation contract), owner design ruling of 2027-01-01 (§0), owner review of PR #2028 (AMBER).
**Trace data:** `dag/documentation/sprint3_pilot_trace.json` — the pilot's section trace, legacy-ledger accounting and binding-apparatus census at the base revision.
**Scope:** Sprint 3 only. A projection *design*, tried on paper against one pilot paper. No paper, ledger, node or tool is modified; no binding is written; no ledger is regenerated; no index is built. Additions are documentation only, under `dag/documentation/`.

## 0. The owner's design ruling (2027-01-01, binding on this plan)

The owner, reviewing the `atlas/000-ATLAS-DAG` bridge-table design, ruled in substance: *papers should be projections of the DAG; a paper's claims should carry DAG IDs directly — claims and DAG nodes many-to-many — with no hand-maintained intermediate layer, because every hand-synced layer (paper → ledger → code/Lean files) is a place a busy human or an LLM will silently corrupt. An intermediate layer is acceptable only if it is generated and checkable, never hand-maintained.* The owner also recorded the standing pain this sprint must answer: `dag/derivations/` holds more good material than the papers, in a form nobody can survey from memory.

The review of this plan's v3.0 added the invariant that governs every contract below: **mathematical content is maintained at its authoritative source; every derived representation is generated, reproducible, traceable and independently checkable.**

This plan adopts both as its center: **the only hand-maintained binding record lives in the paper itself; every ledger, map and index downstream of it is a generated view with a `--check` mode.**

## 1. Pilot selection (confirmed)

`002`'s candidate is confirmed as the pilot: **PO-000, "Projection Obstruction for Factorized States"**, at `atlas/ANA-021-PROJ-OBS/000_projection_obstruction`, canonical version `v6.9.26` (`release_identity.json`: schema `po000.release_identity.v1`, status "republication candidate; not deposited"). `paper.md` blob `d7f78ab6…`, ledger blob `d49ee1a0…` at the base revision. It is the right pilot precisely because it is the estate's most developed paper: if the projection design works against its apparatus, it works against simpler papers; where it fails, the failures are the design's real requirements.

## 2. The trace: every section, bound or missing (`003` §S3 done-when, first clause)

The pilot's binding apparatus, censused at the base revision — five binding documents, all hand-maintained today:

| Document | Content | DAG IDs |
| --- | --- | --- |
| `paper.md` (~3,850 lines, 16 top-level sections) | the paper | **0** |
| `paper_claim_ledger.md` | **112 legacy records** (accounting below) | **0** |
| `paper_claim_ledger.yaml` | **147 claims**, a *different* local ID scheme (A1-style) | **0** |
| `paper_lean_reference_map.yaml` | claim → Lean references | **0** |
| `paper_rust_reference_map.yaml` | claim → Rust references | **0** |

**Full accounting of the md ledger** (corrected in v3.1; the v3.0 figures of "98 rows / 53 table rows" were artifacts of a strict 4-column regex and are withdrawn): 116 table rows parse, of which 6 are header/meta rows, leaving **110 table claim rows** (column formats across all 116: 91×7-col, 22×4-col, 2×5-col, 1×6-col) plus **2 bullet records** (V6926-SIGNED-CYCLE-ONSET, V6926-EXACT-RING-CONTROLS) = **112 records**. Of the 110 claim rows, 31 carry no section reference. Four rows (V69-JORDAN, V69-SELECTOR, V6914-TRACE, V6914-CENTER) cite **§13.8 of the sibling package `finite_quantum_mechanics` (formerly this paper's Appendix E)** — cross-package claims, a category the projection and the index must represent (a paper's claim may rest on material whose home is a different package); v3.0's trace dropped them silently, which is exactly the failure mode this sprint exists to eliminate.

Stated with their evidence classes. **CHECKED:** no binding document of the pilot references a DAG node ID — the paper↔DAG binding is not stale or partial; it is absent. **CHECKED:** the two ledgers differ in record count (112 vs 147) and use disjoint local ID schemes. **UNPROVED:** the extent of *semantic* disagreement between them — differing counts are equally consistent with different granularity, decomposition, aliases, scope or historical coverage. No claim of missing claims is made or implied anywhere in this plan; reconciliation (§4.3) is the instrument that will establish the actual relationship, record by record.

Section trace (per-section detail in the trace data; every section's **DAG binding: missing**): §5 carries the core, §§6–7 the worked examples and the LGGR gap, §§1–4 the framework claims; the Abstract, Mechanism inventory, Appendices A–C, Data/Code Availability, Acknowledgments and References carry no table-claim citations (framing and apparatus), and the Supplemental formalization carries claims bound to no table at all — the undeclared-claim case §3.1 exists to catch. Per the done-when, this trace is the deliverable, not an embarrassment to soften: **at the base revision, a faithful projection of PO-000 from the DAG can produce the paper's framing and nothing else, because no claim in it is bound to the DAG.**

## 3. Claim declarations and the binding contract

### 3.1 Claims are declared, not inferred

A Markdown parser cannot reliably distinguish a mathematical claim from ordinary prose, and this plan does not claim otherwise. **Proposal Q1a: every claim in a paper is explicitly declared** by a marker at the claim site:

```
<!-- claim: Q-DUAL sha256=<paper-claim-hash> -->
```

The claim's *span* is the text from its declaration marker to the next heading or the next claim declaration, whichever comes first — a deterministic boundary rule over the paper's own structure, not a semantic inference. The `sha256` is taken over the canonicalized span (§3.3). This produces four mechanically distinct conditions, none of which can silently vanish:

| Condition | Meaning |
| --- | --- |
| **Undeclared** | Claim inventory not established for this paper (the state of every paper today; reported per paper, never per guessed claim) |
| **Declared, unbound** | An explicit migration obligation, listed by ID |
| **Bound, invalid** | A binding obstruction (§3.2 checks fail) — reported with the failing check |
| **Bound, validated** | The binding contract is satisfied |

### 3.2 Bindings: one pin per node, typed, two-sided

**Proposal Q1b: each bound node gets its own binding line**, immediately following the claim declaration:

```
<!-- bind: Q-DUAL DER-00001 sha256=<node statement hash> rev=<node revision> role=direct -->
<!-- bind: Q-DUAL DER-00002 sha256=<node statement hash> rev=<node revision> role=premise -->
<!-- bind: Q-DUAL DER-00003 sha256=<node statement hash> rev=<node revision> role=composition -->
```

The v3.0 syntax (one hash and one revision shared by a list of nodes) is withdrawn: nodes differ in statement and revision, so each pin is independent. Every binding carries **five** components:

| Component | Detects / states |
| --- | --- |
| Paper claim hash (§3.1) | Modification of the authored claim itself — node-side pinning alone provably cannot detect paper-side drift (a paper edited from *x > 0* to *x > 1* leaves every node pin valid) |
| DAG statement hash | Modification of the bound node's statement |
| DAG node revision | Which revision of the node was bound |
| Binding role (§3.4) | The relationship asserted between claim and node |
| Binding evidence | The justification for that relationship, recorded at bind time (a note, a route reference, or a receipt) — a binding is an authored judgment and must carry its grounds |

Hash equality establishes **content stability, not mathematical equivalence**: a validated binding says "this exact paper text was bound to this exact node statement, with this role, for this stated reason" — it does not say the node proves the claim. Equivalence is the role's claim, checked by the processes that check roles (§3.4), never by the hash.

Freeze (Decision A) applies to bindings: if a node's statement later changes, the pin mismatches and §5.3 reports it; the paper is never silently re-pointed.

### 3.3 Canonicalization

Hashes are computed over a canonical form: the span's text with line endings normalized to LF, trailing whitespace stripped per line, and the declaration/binding marker lines themselves excluded. The canonicalization rule is part of the projection spec version (§5): change the rule, change the spec version. Anything outside the declared spans (framing, ordering, apparatus) is the paper's own and is not hashed, ordered or validated by this contract — framing and ordering are distinct from proof edges (`002`).

### 3.4 Typed binding roles — binding is not proof

**Proposal Q1c: binding lines carry one of seven roles**, and the projection reports claim support *per role*, never collapsing them:

| Role | Meaning |
| --- | --- |
| `direct` | The node establishes the paper claim |
| `premise` | The node supplies a necessary premise |
| `composition` | The node participates in a derivation route toward the claim |
| `specialization` | The claim specializes the node's more general result |
| `example` | The node supplies an example of the claim |
| `counterexample` | The node limits or refutes the claim (dissent, §5.4) |
| `context` | Relevant, establishing nothing |

A claim is reported as *established* only when its `direct` bindings (or a completed `composition` route whose every premise is itself bound) validate; a claim bound only by `premise`/`example`/`context` nodes is reported as exactly that. A paper claiming *A ∧ B* bound to a node proving only *A* is a valid reference and an invalid proof — the contract keeps those apart, because Aleph IR's retrieval and composition machinery will consume these roles and must not inherit a collapsed notion of support.

## 4. The generated ledger (the intermediate layer, demoted to a receipt)

### 4.1 Generation

**Proposal Q2: `paper_claim_ledger.md`, its YAML form, and the reference maps become generated files.** One generator (Sprint 4 package; specified here) takes exactly two inputs — the paper folder at a pinned revision and the DAG at a pinned revision — and emits: the claim ledger in both formats (every declared claim in paper order, its bindings with roles, the bound nodes' current statement hashes, buckets, three-axis presentation status per `005` §4, evidence availability per the Sprint 1 classes); the Lean and Rust reference maps (derived from the bound nodes' artifacts — columns of the same generation, not separate documents); and an unresolved-items section (§5.3). `--check` regenerates and diffs: any difference fails. A human who edits a generated ledger has edited a receipt; the check exposes it.

Precedent inside the estate: the TFQM atlas ledger is already generated from its DAG by `ops/dag_reports/build_atlas.py --write/--check`, and the wall atlas rebuilds from a pinned revision (`refresh_wall_atlas.py --revision`). Q2 generalizes a pattern the owner already trusts.

### 4.2 The YAML question

Both formats are emitted from the same run, so they can never disagree with each other. Whether the YAML continues to exist at all is an owner item (§9); the review's recommendation — keep it as the generated machine-readable form during migration — is recorded there as a recommendation, not adopted here.

### 4.3 Lossless legacy migration (the accounting invariant)

Generation must not destroy what the legacy ledgers know. PO-000's ledgers hold Lean declarations and compilation receipts, Python test references, assumptions and scope restrictions, superseded results, aliases and historical identifiers, and explicit evidence ceilings — none of which is recoverable from DAG bindings (today: from nothing, since no bindings exist). **The migration invariant, binding on every Sprint 4 migration package:**

> *L*<sub>legacy</sub> = *L*<sub>reconciled</sub> ⊔ *L*<sub>unresolved</sub> — every legacy record receives exactly one reconciliation disposition.

Dispositions: *bound* (the record's claim is declared and bound, §3), *merged-alias* (the record is an alias/decomposition of another reconciled record — with the target named), *carried-unresolved* (the record is preserved verbatim in the generated ledger's unresolved section, with its legacy evidence intact), *retired-with-reason* (superseded, with the superseding record named). **No legacy ledger file is deleted until every one of its records carries a disposition**, and the reconciliation table is itself a generated, checkable artifact of the migration package. This is an accounting invariant, not an assertion that all legacy records are mathematically distinct (§2, UNPROVED).

## 5. The projection spec

**Proposal Q3 (corrected): a paper projection is a deterministic function of four pinned inputs** — paper source revision, DAG revision, projection spec version, and the **generator implementation hash**:

*P* = *F*(*R*<sub>paper</sub>, *R*<sub>DAG</sub>, *V*<sub>spec</sub>, *H*<sub>generator</sub>)

The spec version subsumes the generator hash only if that version immutably identifies one implementation; until the generator exists and its versioning is fixed, both are recorded in the projection header:

```
projection: {paper: PO-000, paper_version: v6.9.26, paper_rev: <sha>, dag_rev: <sha>, spec: proj/1, generator: <name>@<sha256>}
```

- **Determinism:** same four inputs → byte-identical output. No timestamps, no model calls, no network.
- **What the projection emits:** the paper's own text in the paper's own order (framing untouched), each declared claim annotated with its binding state (§3.1's four conditions), per-role support (§3.4), bound nodes' live status at the DAG revision, and the generated ledger of §4. **The projection generates no claims.** A claim whose binding fails appears with its failure, not with a substitute.
- **Unresolved-item reporting (§5.3):** every projection run emits the full unresolved list *in the output*, never only in a log: declared-unbound claims, pin mismatches on either side (paper hash or node hash), missing nodes, stale/missing evidence on bound nodes (Sprint 1 classes), conditional routes (interim definition, `005` §5.4), and undeclared papers (inventory not established). For PO-000 at the base revision the honest first projection reports: **112 md records and 147 yaml records to reconcile, 0 claims declared, 0 bound** — the unresolved list *is* the migration work list for Sprint 4, sized exactly.

### 5.4 Dissent propagates over routes

Checking challenges attached to directly bound nodes is insufficient. If a paper binds *C* and the selected derivation route runs *A → B → C* while *A* carries an unresolved `refutes` link or `discrepancy_record` (`005` §5.2), the projection must expose the challenged dependency **on that route**. Route-level validity and node-level validity are distinct: a challenged route does not invalidate the node if an independent route establishes it, and the projection reports both — the challenged route flagged, the independent route shown clean. A projection that drops a live challenge anywhere on a selected route fails its acceptance test (§10).

## 6. Website views as query contracts

**Proposal Q4: the five views are contracts over the same two stores (papers + DAG) and the §7 index — no view owns data.** Existing machinery (the `codex_search/atlas` builders: `build_reader_site.py`, `build_dag_file_index.py`, `build_reconstruction_edition.py`, `refresh_wall_atlas.py`) already generates sites from pinned revisions; these contracts state what each view must answer, whichever builder serves it.

| View | Query contract | Inputs |
| --- | --- | --- |
| **Spine** | "Show the classification: nodes by rung/band, counts, the unaddressed set." | `codex_spine.json` + DAG at a revision |
| **Atlas** | "Show the papers: folders, versions, release status, per-paper claim conditions (§3.1 counts)." | atlas tree + §7 index |
| **Frontier** | "What is open: OWED nodes by status (open/priced obligations), the conditional set (interim definition), declared-unbound claims." | DAG + index |
| **Explorer** | "One node, whole context: statement, terms, routes (Sprint 2 output shape), challenges, and every paper claim that binds it, with roles." | DAG + index (node→paper direction) |
| **Papers** | "One paper, projected: §5 output at a chosen DAG revision, with its unresolved list." | paper folder + DAG + index (paper→node direction) |

Each view displays the revisions it was built from and the index freshness state (§7); a view served from a stale index must say so.

## 7. The paper↔node index, freshness, and the negative controls

**Proposal Q5: one rebuildable index, specified here, built by Sprint 4.** Entries: `(paper_id, claim_id, section_anchor, paper_claim_hash) ↔ (node_id, statement_sha256, node_revision, role)`, plus per-node reverse entries, plus per-paper condition counts (§3.1). Rebuild: scan all `atlas/**/paper.md` for declaration and binding markers at a pinned revision; read the DAG at the same revision; emit with both revisions in the header; sorted keys; rebuild twice and byte-compare (the rebuild is the test).

**Three properties, kept separate** (v3.0 conflated the first two):

| Property | Question it answers |
| --- | --- |
| Index freshness | Was this index built from the current revisions of its inputs? |
| Statement stability | Are the pinned statement hashes still the nodes' hashes? |
| Evidence validity | Does the evidence behind the nodes still stand (proofs present, receipts valid, no new challenges)? |

**Freshness rule:** any revision mismatch between the index header and the queried inputs marks the index **STALE**, regardless of statement-hash equality — an index can go stale with no statement changing (a Lean proof removed, evidence invalidated, a status downgraded, a new counterexample or conditional premise introduced). Historical queries *against the original pinned revision* remain legitimate and are served as historical; current queries require a current index.

**Negative controls (all required; the design fails if any passes silently):**

1. *Statement change:* rebuild at A; change a bound node's statement at B; query → pin mismatch reported (v3.0's control).
2. *Evidence removal:* at B, remove a bound node's Lean artifact without touching its statement → index STALE on revision mismatch; the claim's evidence axis reports the removal.
3. *Status downgrade:* at B, downgrade a bound node's status with statement unchanged → STALE; projection annotates the downgrade.
4. *New challenge:* at B, add a `refutes` link against a node on a selected route → STALE; §5.4 route reporting exposes it.
5. *Paper-side edit:* at B, edit a declared claim's span without touching any node → paper-claim hash mismatch; binding reported invalid, never silently re-validated.

## 8. The unclaimed-nodes census (the derivations survey)

**Proposal Q6: the reverse census, with the review's expanded classification.** From the same index, every node and artifact classified:

| Classification | Meaning |
| --- | --- |
| Unbound | No paper references the node |
| Referenced | At least one paper references it (any role) |
| Used as evidence | Participates in an asserted derivation (route membership) |
| Challenged | Has unresolved counterevidence |
| Conditional | Depends on outstanding obligations (interim definition) |
| Orphaned artifact | Evidence exists with no corresponding node (e.g. a derivation folder no node cites) |
| Unresolved paper claim | A declared claim lacking adequate DAG support (from the paper side) |

Directly bound nodes, evidence dependencies and genuinely unclaimed nodes are reported as **separate sets** — route membership is not binding, and binding is not route membership. The headline number is the DERIVED-and-unbound set, grouped by spine assignment and layer with statement first-lines: a surveyable table of contents for the corpus the owner cannot hold in memory. **The estate-wide figure (~4,802) is UNVERIFIED until the scan runs** — at the base revision PO-000 binds 0 nodes, but estate-wide coverage is a measurement, not an extrapolation from the pilot, and this plan asserts no number for it. Each Sprint 4 binding package's acceptance includes the census delta it produces.

## 9. What this sprint does not do; owner items (open)

No paper is edited; no claim is declared and no binding line is written anywhere (the first declaration/binding package is Sprint 4 work, sized by §5.3's unresolved list); no ledger is regenerated or retired; no index is built; the bridge folder `atlas/000-ATLAS-DAG` is untouched and is **not** retired until migration parity is demonstrated; no PostgreSQL anything (discard ruling). Sprint 4 (packaging) is **not** authorized by this plan.

Owner items, with the review's recommendations recorded *as recommendations* — none adopted without the owner's word:

| Item | Recommendation (review) | Status |
| --- | --- | --- |
| YAML ledger | Keep, as a generated machine-readable representation during migration | **Open** |
| Binding syntax | HTML comments, explicit claim declarations, independent per-node pins | **Open** (adopted as this plan's *proposal*; the syntax remains negotiable, the independent pins do not) |
| First implementation pilot | A small paper first, then PO-000 immediately after | **Open** |
| Bridge folder retirement | Only after migration parity is demonstrated | **Open** |
| Unclaimed-nodes census | Build it; prioritize it | **Open** |

## 10. Acceptance-test matrix

Each proposal is accepted only when its tests pass in its Sprint 4 package; the negative controls are the point.

| Proposal | Positive tests | Negative controls |
| --- | --- | --- |
| Q1a declarations | Declared claim detected; span boundary deterministic; four conditions each produced on fixtures | Undeclared paper reported as inventory-not-established, never as zero claims; prose theorem without declaration is *not* auto-claimed |
| Q1b bindings | Multi-node claim with independent pins validates; paper-side and node-side pins each verified | Paper-span edit → invalid (§7 control 5); node statement edit → invalid (control 1); one pin of three broken → only that binding invalid |
| Q1c roles | Support reported per role; `direct`-only establishment rule enforced | Claim bound only by `example`/`context` never reported established; *A ∧ B* claim on *A*-only node reported as reference-valid, proof-invalid |
| Q2 generated ledger | `--check` passes on a clean regeneration; md and yaml emitted from one run agree | Hand-edit to a generated ledger → `--check` fails with the diff |
| §4.3 migration | Every legacy record of the pilot carries exactly one disposition; reconciliation table regenerates | A migration package proposing deletion with any record undispositioned is rejected |
| Q3 projection | Byte-identical output on re-run with identical four inputs; framing order preserved | Different generator hash with same three other inputs → different header, never silently identical; challenged route → §5.4 exposure (route flagged, independent route clean) |
| Q4 views | Each view answers its contract query at a stated revision | View served from a stale index displays the staleness |
| Q5 index | Rebuild twice → byte-identical; both lookup directions answer | All five §7 controls |
| Q6 census | Seven classes each populated or explicitly empty on the pilot scan; bound/evidence/unclaimed sets disjoint as defined | Estate-wide count asserted without the scan → rejected as UNVERIFIED |

## 11. Receipts

Pilot census, legacy accounting and section trace at the base revision (this PR: `sprint3_pilot_trace.json`); Sprint 1 census (`004`) for availability classes; Sprint 2 contract (`005`) for status vocabulary, route output and the conditional definition; owner review of PR #2028 for the v3.1 corrections (items 1–12 of its repair prompt, each addressed in the section noted). Changed files: exactly two files under `dag/documentation/`, both already in this PR.
