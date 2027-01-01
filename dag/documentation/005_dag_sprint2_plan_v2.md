# 005: DAG Sprint 2 — Plan v2: the research-object contract (Meaning)

**AuthorityEffect:** None.

**Base revision:** `fa749ab4d979684bffdb57c242b69ff0c4af66ca` (main; Sprint 1 PR #1985 merged).
**Inputs:** `001` audit, `002` architecture §"Contract questions", `003` backlog §S2, `004` Plan v1 (Sprint 1 census at pin `e85a7694`), owner decisions recorded in `004` §4a.
**Trial data:** `dag/documentation/sprint2_reference_trials.json` — full extracted records for the ten trial objects at the base revision (node fields, edges, spine assignment, statement hash, revision, node path), with locator classes **recomputed at the base revision** under the Sprint 1 rules (for these ten objects the classes are identical to the Sprint 1 pin's).
**Scope:** Sprint 2 of `003_dag_muse_backlog.md` only. This is a contract tried on paper. No schema migration, no node or edge record is modified, no address is written to the store, no derivation is asserted. Additions in this PR are documentation only, under `dag/documentation/`.
**Review:** this plan was reviewed before delivery by an RGB team (attack / independent verification / done-when adjudication) plus a dedicated falser; two fatal findings and one partial falsification were sustained and repaired. The full disposition is §10.

## 1. What Sprint 2 must settle (from `003` §S2 and `002`)

A contract for research objects, link kinds and presentation status, such that: every proposed field or relation names the failing use case it answers and why an existing field, relation or computed view cannot serve it; the contract is exercised against eight reference objects bound to real IDs; negative controls cover different terms, alternative vs joint premises, stale/unverified receipts, conflicting claims, and nonmathematical N/A; and the expected L1→L2 and Bell retrieval outputs are shown, with no assertion of physical derivation.

Two owner decisions bind this design (recorded in `004` §4a, 2027-01-01):

- **Decision A — Freeze.** Receipts and pinned hashes are never rewritten; *stale* is a permanent availability state, never an edit trigger.
- **Decision B — Stored address.** Each node gets a Dewey-like hierarchical address, assigned per node and stored as its own field; existing classifications may seed the assignment but never define it. (This supersedes `002`'s "no new numbering scheme yet", which predates the ruling; `002`'s rule "classification is an address, never the key" is retained and is exactly what a stored address satisfies: the permanent ID stays the key.)

## 2. The eight reference objects (real IDs, bound at the base revision)

| # | Object the saga names | Bound ID (path, revision) | What it is in the store |
| --- | --- | --- | --- |
| R1 | Primitive difference | `DER-01` (`dag/v2/nodes/47/der-01.json`, rev 2) | "Primitive Difference, Soundness Equivalence, and Two-Slot Counterpart Involution", characterization, DERIVED |
| R2 | One additive L1 derivation | `DER-11040` (`57/der-11040.json`, rev 1) | "A gauge additive on disjoint supports and homogeneous on each axis is a weighted L1…", characterization, DERIVED; reaches R3 by an `extends_to` edge |
| R3 | The quadratic (L2) selection theorem | `DER-12300` (`4e/der-12300.json`, rev 1) | Named in `002`. "A two-sector power chart keeps weight under the exchange (a, b) → (a + b, a − b) exactly when its weights are equal and its exponent is 2", DERIVED, `LEAN4_AND_RUST_VERIFIED` |
| R4 | The owed mixing-conservation premise | `OWE-15` (`b8/owe-15.json`, rev 1) | "Witness Capacity Conservation Admission Bridge (Move 2)", OWED, `PRICED_PROOF_OBLIGATION`; deductive ancestor of R3 via `DER-82`; its statement records that DER-14600 prices it as NEEDED and that the proposed conservation equation fails at two basis vectors without an additional term |
| R5 | One Bell / local-to-global obstruction | `DER-12611` (`53/der-12611.json`, rev 2) | "Milestone 6.3: Exact Bipartite Marginal No-Signalling, Local Product CHSH Bound, PR-Box Separation, and Signalling Control", claim_role `verification`, DERIVED |
| R6 | One counterexample | `DER-80` (`f3/der-80.json`, rev 1) | "Readout Non-Uniqueness: Quartic Conservation Failure and Z[√2] Galois Conjugate Plurality", claim_role `countermodel`, in R3's deductive cone |
| R7 | One computable Lean definition | `DER-24507` (`81/der-24507.json`, rev 1) | "Quantum trace of identity is quantum dimension, by rfl", claim_role `definition`, `LEAN4_VERIFIED`; spine-unaddressed (one of the 1,401) |
| R8 | One nonmathematical object | `OWE-04` (`05/owe-04.json`, rev 1) | "Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1–M3)", claim_role `design-choice`, OWED/`UNFREEZING_CHOICE` |

Two further real objects are used as controls: `DER-82` (`36/der-82.json`, rev 1; "Conditional Closure Under the Two Moves", `DERIVED_CONDITIONALLY`, the joint-premise and conditional-route control) and `TFQ-0571` (`61/tfq-0571.json`, rev 1; the store's only `discrepancy_record`, the conflicting-claims control). Statement hashes for all ten are in the trial data file.

Headline trial finding, stated exactly: **8 of the 10 trial objects carry a `lean_decl` locator, and all 8 classified `missing` at the base revision; the other two (OWE-15, OWE-04) have no Lean artifact at all. Every `rust_check` locator present across the ten (17 instances) is likewise `missing`.** Several of the eight read `LEAN4_AND_RUST_VERIFIED` in `status_detail`. The store's single status string therefore conflates "was verified at some revision" with "evidence is presently bound and replayable". That conflation is the presentation contract's failing use case (§4).

Spine assignments of the trial objects today (`dag/codex_spine.json`, one value per node — a single-assignment classification, many nodes to one value): DER-01→R1, DER-11040→B-GEO, DER-12300→B-PHYS, OWE-15→R4, DER-12611→B-PHYS, DER-80→R4, OWE-04→R3, DER-82→R4, TFQ-0571→R5, DER-24507→unaddressed. One value per node, shared with thousands of others (B-INTAKE alone: 2,473 nodes) — a classification, not an address (§3.2). Subjects, by contrast, are a genuinely many-to-many external classification.

## 3. Object contract

### 3.1 Identity (no change proposed)

- **Key:** the permanent node ID (`DER-`/`OWE-`/`TFQ-`/`IMG-…`), unchanged, never reused.
- **Statement identity:** `statement` + `statement_sha256` + `revision`, unchanged. A hash fingerprints an exact payload; it is not evidence of semantic equivalence between two statements.
- **`code`:** the unique human slug (4,802 distinct, no duplicates — Sprint 1). Retained as a display label. It is not hierarchical and not an address; nothing may parse structure out of it.

### 3.2 Address (proposed stored field — Decision B)

**Proposal P1: a stored field `address` on the node object.** Failing use case: there is no stable, hierarchical, per-node location. Reclassification is routine and *observed*: subject bindings drift (725 subject refs in the store carry a `statement_sha256` different from their node's current hash), and a layer value has already been renumbered (`MINIMAL_CHAIN_CORE` exists under both `1_` and `2_`). Any address *derived* from those fields renumbers nodes when classification changes — an address that moves is a second classification, not an address. Why existing machinery cannot serve: `code` is a slug with no hierarchy; spine assignment is one shared value per node (max sharing 2,473); subjects are external schemes (MSC2020 etc.) not owned by this store, and do not cover every node in a parseable scheme (34 nodes have no primary subject; 114 have a PhySH primary subject whose codes include UUIDs). A computed view cannot serve because the value must survive the inputs it was computed from changing. The review's falser attempted the derived construction in three variants (layer×subject, spine×subject, code-prefix) and it broke on exactly these points (§10) — at best 410 distinct classes for 4,802 nodes, with suffix collisions across ID prefixes.

Contract for the field (design only; assignment is execution work for a later, separately authorized package — no address is written by this sprint):

- **Form:** dot-separated decimal segments, most-significant first: `⟨domain⟩.⟨class⟩.⟨serial⟩` with optional deeper segments for sub-classes, e.g. `4.2.017`. Segments are assigned from the segment table below, not parsed for meaning beyond ordering; gaps are permitted and expected (Dewey property: insertion without renumbering neighbours).
- **Segment table (proposed, seeded by the spine's domains):** the first segment is a broad domain; the spine's 7 rungs and 7 bands are the seed set, collapsed where a band is a sub-domain of a rung's area. Fixing the final table — and validating it against all 4,802 nodes — is the first Sprint 4 package's job; §9 item 1 records this as a conscious narrowing of Decision B's "design in Sprint 2" to *form + seed table* here, full table there.
- **Uniqueness and stability:** one address per node; an address, once assigned, never changes and is never reused for a different node, even if the node is retired. Reclassification changes spine/subjects/layer only — never the address.
- **Assignment heuristic (initial population only):** propose from spine rung/band, then layer, then primary subject; a checker confirms uniqueness and parseability; the confirmed value is then frozen as data. The heuristic is multi-level because no single level suffices: the flagship pair DER-11040/DER-12300 carries *different* spine values (B-GEO vs B-PHYS) and would be separated by a spine-only seed; they share layer `4_LOCAL_GLOBAL_AND_L1_GEOMETRY` and primary subject MSC 15, which is what shelves them adjacently. The heuristic is a bootstrap, not a definition.
- **Relation to other identifiers:** ID = key (identity), address = location (shelving), code = label (display), spine/subjects = classification. No field substitutes for another.

### 3.3 Terms

`holds_on` (host terms a claim is stated over) and `defines_terms` are retained as-is; `supplies_terms` edges are retained. Contract rule: **terms are part of retrieval identity.** Two objects with near-identical statements over different `holds_on` terms are different objects for retrieval and routing (negative control NC1, §7). The store already knows terms are load-bearing: OWE-10310 records that five equivalent operational terms supply the additivity `q(1,1) = q(1,0) + q(0,1)` "while OWE-10300, OWE-14, and OWE-15 do not" — term supply is per-object and per-term, never inferred from topic similarity.

### 3.4 The uniform node presentation (view, not a second store)

Per the owner's form priority (uniform format per file kind), the contract defines **one canonical markdown presentation of a node object**, generated from the JSON store, never hand-maintained as a parallel copy (two editable copies would drift — `002`'s own rule for the database applies here). The presentation's header carries, in fixed order, the node's stored fields: `id`, `address` (when assigned), `code`, `title`, `statement`, `statement_sha256`, `holds_on`, `defines_terms`, `subjects`, `layer`, `artifacts`, `gate_status`, `status_detail`, `claim_role`, `taxonomy_review`, `research_map_refs`, `incoming_edge_ids`, `outgoing_edge_ids`, `revision`, `schema_version`, `bucket` — Sprint 1's 20 universal fields plus `address` — with the spine assignment shown alongside (sourced from `dag/codex_spine.json`, not a node field), followed by the presentation table of §4 and the edge list grouped by kind and route (§5). The JSON in `dag/v2/nodes/` remains the only stored form in this saga; whether a markdown file per node is ever materialized is a Sprint 3 (projection) question, not settled here.

## 4. Presentation contract

The eight views of `002` (DAG, Prose, Equations, Lean, Aleph IR, Executable witness, Receipts, Challenges) are views or obligations, not mandatory files. The contract scores **each view on three independent axes**:

| Axis | Values | Source |
| --- | --- | --- |
| Applicability | `required` / `optional` / `not_applicable` / `undecided` | claim_role defaults (table below), overridden by the bound-artifact rule |
| Availability | `matching` / `stale` / `missing` / `external_unverified` / `uncheckable` | Sprint 1 locator classes, recomputed per revision |
| Check status | `verified` / `conditional` / `owed` / `historical_unreplayed` / `unattested` | gate/status fields + route computation (§5.4) |

**Bound-artifact rule (overrides role defaults):** if an artifact is bound for a view, that view's applicability is at least `optional` — never `not_applicable` — whatever the claim_role default says. Role defaults govern only views with nothing bound. (Review finding: OWE-04, the store's only `design-choice` node, carries a bound `rust_check` witness; a role-only rule would have reported its missing witness as N/A and hidden a real defect. Under the rule, OWE-04's Executable-witness view is `optional`/`missing` — a finding, correctly.)

**Proposal P2: presentation status is a computed view, specified here — not a new stored field.** Why a computed view *can* serve (the done-when test cuts both ways): every input already exists — artifact locators and their recorded hashes (availability, by the Sprint 1 classifier), `claim_role` (applicability), gate/status fields (check status). What is missing is not data but the *rule* that keeps the three axes separate; a stored field would freeze one revision's computation into a new string that drifts exactly like `status_detail` did. The failing use case the rule answers: R3 DER-12300 reads `LEAN4_AND_RUST_VERIFIED` while at the base revision its Lean locator is `missing` and both Rust locators are `missing`. Under this contract its Lean view reports applicability `required`, availability `missing`, check status `historical_unreplayed` — three facts, no contradiction, and (Decision A) no receipt is rewritten to make the string comfortable.

Applicability defaults by claim_role — all 19 roles in the store (node counts at base):

| claim_role (count) | Lean | Equations | Executable witness | Receipts |
| --- | --- | --- | --- | --- |
| theorem (591) | optional* | required | optional | required |
| characterization (424) | optional* | required | optional | required |
| verification (276) | required | optional | required | required |
| bound (194) | optional* | required | optional | required |
| impossibility (75) | optional* | required | optional | required |
| finite-census (75) | optional | optional | required | required |
| countermodel (308) | required | optional | required | required |
| construction (102) | optional | optional | optional | required |
| definition (3) | required | optional | optional | required |
| projection-of-terms (30) | optional | optional | optional | required |
| reduction (3) | optional | optional | optional | required |
| representation (6) | optional | optional | optional | optional |
| open-obligation (1,371) | optional | optional | optional | required |
| obligation-record (1,275) | optional | optional | optional | required |
| supplied-terms (17) | optional | optional | optional | required |
| planned-target (10) | optional | optional | optional | optional |
| catalogue-record (34) | not_applicable | not_applicable | not_applicable | required |
| empirical-workflow (7) | not_applicable | not_applicable | not_applicable | required |
| design-choice (1) | not_applicable | not_applicable | not_applicable | required |

*`optional` becomes `required` when a lean_decl artifact is bound. A countermodel that cannot be exhibited is a claim, not a countermodel — hence `required` on two views. Challenges view: `required` whenever (a) a `refutes` link (§5.2) touches the object, (b) the object carries a `discrepancy_record`, or (c) the object's own statement binds a countermodel or separation component (R5 DER-12611's PR-box separation qualifies on this clause); else `optional`. DAG and Prose views are `required` for every object (identity and meaning are never N/A).

Trial result for the ten objects (availability at the base revision; applicability/status per this contract): all eight objects with a Lean view show availability `missing` for Lean — including R7, whose entire content is a Lean definition holding by `rfl`. The contract does not call these objects unverified; it calls their evidence *not presently bound*, which is the true and useful statement, and it routes the repair to Sprint 1's relocation map (611 exact-byte candidates) rather than to status edits.

## 5. Edge contract

### 5.1 Existing kinds (retained, semantics fixed)

The schema (`EdgeTransitionV2`) defines five kinds; four are populated. In the current store `is_deductive` is exactly kind-determined (derives 1,441/1,441 true; extends_to 1,971/1,971 true; supplies_terms 4,982/4,982 true; motivates_bridge 2,837/2,837 false; discharges 0 edges) — the per-edge flag governs by contract, and there are today no exceptions to hunt for.

| Kind | Meaning | Deductive | Acyclicity |
| --- | --- | --- | --- |
| `derives` | target's statement follows from source (with its route's other premises, §5.3) | yes | must be acyclic (with the other deductive kinds) |
| `supplies_terms` | source supplies terms the target's statement is read over | yes (route-bearing) | must be acyclic |
| `extends_to` | target extends/generalizes source's result | yes | must be acyclic |
| `motivates_bridge` | source motivates target as a bridge/obligation; no deduction claimed | no | may cycle |
| `discharges` | target establishes, for its own instance, a hypothesis that a premise's conditional result requires (§5.3a) | yes (route-bearing) | must be acyclic |

The audit's cycle checks apply to the deductive subgraph only. Discovery, similarity and dispute relations are not dependencies and are never routed over.

**Edge terms docs — contract position.** Every edge today is `LEGACY_UNATTESTED` and `edge_terms_docs` is empty on all 11,231 edges (Sprint 1). The contract does not pretend otherwise: populating `terms_applied`/`edge_terms_docs` is packaged together with premise-group population (§5.3) in Sprint 4, since both are per-edge recording passes over the same routes. Until then, route outputs (§6) must carry the flag `terms: unattested` whenever they traverse an edge whose terms docs are empty — which today is always.

### 5.2 Refutation and objection (proposed relation)

**Proposal P3: one new edge kind, `refutes`.** Failing use case: R6 DER-80 is a countermodel in R3's cone, and TFQ-0571's `discrepancy_record` records that a previous statement "is not the conclusion of any cited theorem" — but neither challenge is a *challenge-typed link between objects*. Retrieval today cannot answer "what challenges this claim or this route?" except by prose search. The practice exists exactly once in prose: a `motivates_bridge` note from DER-503 records that it "refutes the givenA half of OWE-41 as worded" — refutation carried in a note, on an edge whose kind means the opposite (motivating a bridge). Across all 11,231 edges, that is the only note using "refutes" as a relation. Why existing machinery cannot serve: `claim_role: countermodel` describes what DER-80 *is*, not what it defeats; `discrepancy_record` is a field on the challenged node itself, exists on exactly 1 of 4,802 nodes, and records a self-correction (a distinct mechanism — see below), not a between-objects challenge; edge `note` is free prose with a hash, untyped and unqueryable. A computed view cannot manufacture a relation nobody recorded in typed form.

Contract: `refutes` is non-deductive, may be cyclic, and carries three required payload fields — `target` (a node ID, or a premise group of a node, §5.3), `challenged_inference` (which step or reading is defeated, in terms), `disposition` (`open` / `upheld` / `withdrawn`), with provenance (who recorded it, at which revision). A `refutes` link never changes the target's bucket by itself; it changes the target's Challenges view to `required` and appears in every route output that traverses the target (§6).

Worked instance (on paper): DER-80 `refutes` → target `DER-82`; challenged inference: the reading of DER-82's integer polar uniqueness *without* a declared scalar embedding, and any extension of the two-sector conservation from the quadratic total (conserved on [3,4,0], 50 = 50) to the quartic (1348 ≠ 2402); disposition `open`. Note DER-80's dual role, which is the sharpest illustration that the kinds differ: DER-80 is *also* a deductive premise of DER-82 (a `derives` edge whose note records that DER-80 *scopes* DER-82's uniqueness claim). One object, two typed relations, opposite polarities — today only the supportive one is representable. TFQ-0571's `discrepancy_record` is **not** a `refutes` instance: it is a self-challenge record (a node correcting its own previous statement), kept as its own mechanism under NC4; the contract does not conflate the two.

### 5.3 Joint premises, alternative routes

**Proposal P4: give the existing `premise_group_ids` field its semantics and a population rule — no new field.** The field is in the schema and populated on 0 nodes and 0 edges, while the store's flagship results are conditional. Failing use case: DER-12300 has three incoming route-bearing edges (from DER-11040, DER-82, OWE-01). Nothing in the field records whether those premises are joint (all needed) or alternative (any suffices), so no route output can honestly state what R3 depends on.

The review narrowed this proposal on evidence, and the narrowing is part of the contract: grouping is **not** uniformly absent. For DER-82 it is recoverable deterministically — its statement names its joint conditions with IDs ("conditional on presentation-observation reciprocity (OWE-14), witness capacity conservation (OWE-15), and quadratic-surd scalar action (OWE-16)"), and the three reach it by `supplies_terms` edges carrying exactly those `terms_applied`. For DER-12300 no such record exists. So: the field's *semantics* are fixed here; its *population* (Sprint 4) proceeds by a recovery rule — statement-named conditions + `terms_applied` corroboration first, human review where neither exists — and until a node's groups are populated, route outputs for it must say `groups: unrecorded` rather than guessing.

Semantics: for a target node, a **premise group** is a set of source node IDs that must *jointly* hold for one route to the target. Multiple groups are **alternative routes** (OR between groups, AND within a group). **Host term-suppliers are never route premises:** a `supplies_terms` source with claim_role `supplied-terms` / status `SUPPLIED_HOST_TERMS` (the OWE-01 class) supplies the language a statement is read in; it appears in route output as `term_supply`, never in a premise group and never in `open_obligations`. Worked instance (on paper, recovered per the rule above): DER-82's route group is {OWE-14, OWE-15, OWE-16} — one group, not three routes.

### 5.3a Discharge in instance

**Proposal P4a: adopt the schema's dormant `discharges` kind as the discharge relation.** Failing use case, found by the review in the store's own data: the `DER-82 → DER-12300` edge note records that "DER-12300 builds a TwoMoves.Comparison on the integer line and applies DER-82 law_implies_reciprocity, whose capacity-conservation hypothesis it establishes for that instance; DER-82 own conditional status is not used." That is a third relation beyond joint/alternative: the target *uses a conditional premise's implication while discharging its hypothesis itself*. Blind ancestor counting misreads this route (it is the known false positive of §5.4's interim definition). Why existing machinery cannot serve: the information lives in one edge note's prose; the schema already names the kind (`discharges`, 0 populated) but no semantics or population rule exists. Contract: a `discharges` edge from T to a premise P's group member M records that T establishes M's condition for T's instance; route computation (§5.4) then treats M as closed *for that route only* — M remains open everywhere else, and P's own conditional status is untouched. Population is Sprint 4 work, seeded from edge notes that record in-instance establishment.

### 5.4 Conditional status is computed, not stored

**Proposal P5: `DERIVED_CONDITIONALLY` becomes a computed route property; the stored `status_detail` is retained as the historical claim, never edited (Decision A applied to status).** Failing use case, measured in Sprint 1 and recomputed at the base revision: the stored conditional status has **24** nodes; the audit's open-ancestor candidate set has **59**; and the two sets are not nested (DER-23 is stored-conditional but outside the 59; 36 of the 59 are not stored). The contract fixes one definition:

- **Full definition:** *conditional(node) ⇔ bucket = DERIVED ∧ every premise group of the node contains at least one member that is open (an OWED node whose status is an open or priced proof obligation), after discharge edges (§5.3a) close the members they discharge for that route.*
- **Interim definition (until groups and discharges are populated):** the audit predicate, verbatim — *a DERIVED node with at least one deductive ancestor whose `status_detail` is `OPEN_PROOF_OBLIGATION`* — which computes exactly **59** nodes at the base revision. (An earlier draft of this plan defined the interim set by OWED-*bucket* ancestry; the review computed that this yields 2,096 nodes — every DERIVED node — because host term-suppliers are OWED-bucket ancestors of nearly everything. That definition is rejected, on the record, in §10.) The interim definition's known false positive is discharge-in-instance (§5.3a): it flags DER-12300 conditional although the DER-82 leg's capacity hypothesis is discharged in-instance — DER-12300's conditional verdict under the interim definition in fact rests on OWE-16, its sole `OPEN_PROOF_OBLIGATION` ancestor (of 98 deductive ancestors). Route outputs must carry the definition tag (`interim` / `full`) so the two are never silently mixed.

### 5.5 Comparison class, route cost, and what "minimum" may claim

`002` assigns these definitions to this sprint. **Comparison class:** a set of routes to the same target node, over the same `holds_on` terms, under the same definition tag (§5.4). Routes over different terms are in different classes and are never compared (NC1). **Route cost** is a vector, not a scalar: *(open obligations on the route, priced obligations on the route, deductive depth of the route)*, compared lexicographically in that order unless the claimant states another ordering. **Depth ≠ lift ≠ obstruction count:** deductive depth is the longest deductive chain (147 store-wide at the Sprint 1 pin — a graph property, not a derivation's merit); a *lift* is one admissible upward step in the sense of the research programme (a route may contain many edges and few lifts, or the reverse); an *obstruction count* is the number of distinct obstruction records (countermodel/impossibility objects) a route depends on or is challenged by. A claim that a route is "minimal" is well-formed only if it names its comparison class, its cost vector and its ordering; the store asserts no minima today, and this contract licenses none by default.

## 6. Demand–obstruction index and retrieval (contract, computed view)

**Proposal P6: specify the demand–obstruction signature as a rebuildable computed index — no new stored data.** Sprint 1 found no such index exists. Entry per node: `(demand terms, holds_on, obstruction class, expected witness/result, node ID, address-or-null, revision)`, where obstruction class is read from claim_role (`impossibility`/`countermodel` nodes *are* obstruction records) and bucket. `address` is nullable until P1 assignment exists, so Sprint 3's index-rebuild demonstration is not blocked on Sprint 4 assignment work. Why a computed view serves: all other inputs are stored already; the index is a projection, rebuildable at any revision, read-only against the canonical store (`002`'s search/replay interface). Building it is Sprint 3/4 work; this sprint fixes its input/output contract via two worked retrievals. Retrieval returns *mathematical objects, their terms, evidence availability and open obligations* — it asserts no physical derivation (`003` §S2).

**Output shape (fixed by this contract):** `demand`, `route` (premises as a set of parallel legs, never a fabricated chain), per-object three-axis presentation summary in §4 vocabulary only, `route_status` with definition tag, `open_obligations` (ancestors with status `OPEN_PROOF_OBLIGATION`), `priced_obligations` (ancestors with status `PRICED_PROOF_OBLIGATION`), `term_supply` (host suppliers, listed separately, never as obligations), `discharges` (in-instance discharges on the route), `challenges`, `terms: unattested` flag (§5.1), and the closing line separating the mathematical result from any physical claim.

**Worked retrieval 1 — L1→L2.** Query: demand "cost on two-sector records, additive on disjoint supports; which exponent survives exchange?" Values computed at the base revision (DER-12300: 98 deductive ancestors; OWED ancestors {OWE-01, OWE-02, OWE-03, OWE-04, OWE-14, OWE-15, OWE-16}, of which exactly one, OWE-16, carries `OPEN_PROOF_OBLIGATION`):

```
demand: additive cost, two-sector exchange
route (parallel legs into DER-12300):
  - DER-11040  weighted-L1 characterization   [extends_to leg · Lean: missing · Rust: missing · check: historical_unreplayed]
  - DER-82     conditional closure, Two Moves [derives leg · Lean: missing · Rust: missing · check: conditional]
  - DER-12300  exponent = 2 ∧ equal weights   [Lean: missing · Rust: missing · check: historical_unreplayed]
route_status: CONDITIONAL (definition: interim — audit predicate)
open_obligations: [OWE-16]
priced_obligations: [OWE-14, OWE-15]
term_supply: [OWE-01, OWE-02, OWE-03]
discharges: DER-12300 establishes DER-82's capacity-conservation hypothesis (OWE-15)
            for its own instance (edge note, DER-82 → DER-12300); DER-82's
            conditional status is not inherited
challenges: DER-80 refutes the unscoped-uniqueness / quartic reading on this cone (disposition: open)
terms: unattested
answer: exponent 2 with equal weights — a conditional mathematical result; no physical claim
```

**Worked retrieval 2 — Bell.** Query: demand "local bound for a CHSH-type report; where does the local reading fail?" DER-12611's own cone and artifacts, same output shape:

```
demand: local product bound for CHSH-type report; failure locus of the local reading
route:
  - DER-12611  no-signalling core · local product CHSH bound · PR-box separation
               [Lean: missing · Rust: missing (×2) · local_disk: missing ×1, stale ×1 ·
                check: historical_unreplayed]
route_status: CLOSED as a mathematical object (no OWED deductive ancestor with
              OPEN_PROOF_OBLIGATION status on its recorded cone);
              evidence availability is a separate axis and is NOT closed
open_obligations: []
priced_obligations: []
term_supply: [OWE-01] (its only deductive ancestor)
challenges: the PR-box separation is the object's own bound countermodel component
            (Challenges view: required, §4 clause (c)) — the local bound is proved
            for the declared class and the separation exhibits a report outside it
terms: unattested
answer: the local product bound holds for the declared no-signalling class and the
        PR-box report separates from it — mathematical facts about declared classes;
        no physical derivation or empirical claim is asserted
```

## 7. Negative controls (the contract must refuse or flag, never silently pass)

- **NC1 — Different terms.** A retrieval keyed to DER-12300's statement text but over different `holds_on` terms must return *no route*, not R3's route. The store's own witness: OWE-10310's additivity is supplied by five named terms and explicitly *not* by OWE-10300/OWE-14/OWE-15 — same equation shape, different terms, different truth. Terms are identity (§3.3), and comparison classes (§5.5) never span terms.
- **NC2 — Alternative vs joint premises.** Encoding DER-82's {OWE-14, OWE-15, OWE-16} as three alternative routes would report DER-82 closed if any one bridge landed; the contract's group semantics reports it conditional until the group closes (subject to §5.3a discharges). The converse error — merging separable obligations into one group — is controlled by DER-14600, which prices the two bridges *per term*: its countermodel retires `capacity_conservation_terms` on OWE-15 and `reciprocity_terms` on OWE-14 independently, as NEEDED obligations of distinct terms. Jointness is a property of a target's route (DER-82's statement), not of the obligations themselves; the control passes iff the two encodings give different route statuses for DER-82 — they do, by the group semantics, and the DER-82 statement is the independent evidence that the joint encoding is the true one.
- **NC3 — Stale/unverified receipts.** DER-12300 under a naive status read: "verified". Under this contract: availability `missing`/`stale`, check status `historical_unreplayed`, route output carries both flags and the `terms: unattested` flag, and (Freeze) no record is edited. A route that hides the flags fails the control.
- **NC4 — Conflicting claims.** TFQ-0571 carries a current statement and a `discrepancy_record` keeping the previous statement as an explicitly unsupported claim. The contract requires both to remain addressable, the current one authoritative, the superseded one reachable only through the Challenges view with its disposition — never deleted, never silently authoritative. (Deletion is also barred by the standing no-deletion rule for this saga.)
- **NC5 — Nonmathematical N/A.** OWE-04 (design-choice): its Lean and Equations views are `not_applicable` (nothing bound, role does not demand them) and the availability axis must not report them as `missing` defects. Its *bound* Rust witness, however, is an Executable-witness view scored `optional`/`missing` under the bound-artifact rule — a genuine finding the control object itself supplies. A census that counts OWE-04's absent Lean file as broken evidence fails the control; a contract that hides its missing witness fails it too. Sprint 1's census is explicitly *not* re-scored here — applicability is a Sprint 2 overlay on its availability classes.

## 8. What this sprint does not do

No schema migration; no node, edge, receipt or status record is edited; no address is assigned in the store (P1 is a design with a seed segment table); `premise_group_ids` is given semantics but not populated; the `refutes` kind is specified but no edge is written; `discharges` is given semantics but not populated; no Lean or Rust is built; no physical derivation is asserted anywhere in the worked retrievals. Execution of P1–P6 belongs to Sprint 4 packaging, after Sprint 3 (projection) confirms the contract can produce a paper.

## 9. Decisions and open items for the owner

1. **Address segment table** — §3.2 fixes the form and the spine-seeded domain table; validating the full table against all 4,802 nodes is deferred to the first Sprint 4 package. This is a conscious narrowing of Decision B's "design in Sprint 2", recorded here for the owner's confirmation rather than passed over.
2. **`refutes` payload** — the three required fields in §5.2 are the minimum; adding a severity or a review gate is an owner choice.
3. **Interim conditional definition** (§5.4) — the audit predicate (59-set) governs until premise groups and discharges are populated; the alternative (freeze the 24 stored strings as canonical) was rejected in §5.4's reasoning but is the owner's to reinstate.
4. Sprint 3 (projection) is the next sprint and is **not** authorized by this plan.

## 10. Review record (RGB + falser, pre-delivery)

The draft of this plan was reviewed by four independent reviewers against the store at the base revision. Sustained findings and their repairs:

- **FATAL (Red; confirmed by Green):** the draft's interim conditional definition (OWED-bucket ancestry) computes 2,096 nodes, not 59 — every DERIVED node qualifies, via OWED-bucket host term-suppliers. Repaired in §5.4 (audit predicate verbatim; host-supplier exclusion in §5.3); the rejected definition is named in §5.4 so the error is on the record.
- **FATAL (Red):** the draft's worked route drew DER-11040 and DER-82 as a chain into DER-12300 and asserted a premise group for DER-12300 that no record supports. The store has them as parallel legs, and DER-11040's leg is `extends_to`. Repaired in §2, §5.3 and §6 (route rendered as parallel legs; DER-12300's groups honestly marked unrecorded).
- **Partial falsification (Falser), accepted:** DER-82's premise group *is* recoverable from its statement + `terms_applied`, contradicting the draft's "exists nowhere" claim for the flagship case; and the DER-82→DER-12300 edge note records discharge-in-instance, which the draft's route output ignored. Repaired: P4 narrowed (§5.3 recovery rule), discharge adopted as P4a (§5.3a) on the schema's dormant `discharges` kind, retrieval 1 rewritten with computed sets (sole open obligation: OWE-16).
- **Falsification attempts that failed (negative results, recorded because they are evidence for P1/P3):** a derived address was attempted in three variants and broke on uniqueness (≤410 classes for 4,802 nodes; 88 cross-prefix numeric-suffix collisions; 34 nodes with no primary subject) and on observed reclassification churn (725 drifted subject bindings; a layer value already renumbered). Refutation-by-existing-kinds was attempted and broke on polarity (DER-80's only recorded relation to the route is supportive), on the relation being unrecorded for DER-80 at all, and on the payload having no typed home (exactly one prose precedent in 11,231 edges: DER-503).
- **Major/minor repairs also applied:** §2 headline corrected (8 of 10, not 10 of 10); applicability table completed to all 19 claim_roles (the draft omitted R5's own role, `verification`); bound-artifact rule added (§4) after the review showed role-only defaults hide OWE-04's bound missing witness; spine described correctly as single-assignment (subjects are the many-to-many scheme); §3.4 header enumeration completed to the 20 universal fields; `refutes` worked instance retargeted to a node ID with DER-80's dual role stated; `discrepancy_record` separated from `refutes` as a self-challenge mechanism; Bell retrieval rendered in the fixed output shape; worked outputs restricted to §4's vocabulary; availability axis aligned to the Sprint 1 class name `matching`; P6's `address` made nullable; lift/cost/comparison-class definitions added (§5.5, an `002` assignment the draft had omitted); edge-terms-docs position stated (§5.1); trial-data file's spine assignments corrected (the draft extraction had them empty; the plan's table was right).
- **Adjudication (Blue) on the repaired plan:** done-when criteria 2 (failing use cases), 3 (negative controls) and 5 (no physical derivation) were MET in the draft; criteria 1 (binding completeness) and 4 (retrieval outputs) were PARTIAL and are closed by the trial-data file, the base-revision locator recomputation, and the structured Bell retrieval above.

**Receipts:** this plan + `sprint2_reference_trials.json` at the base revision (this PR); Sprint 1 census and Plan v1 (`004`) for all availability classes; audit predicate reproduced from `001_dag_audit.py`. Changed files: exactly two new files under `dag/documentation/`.
