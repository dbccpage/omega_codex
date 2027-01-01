# 002: DAG renovation, saga plan and direction (Sprint 0)

**AuthorityEffect:** None. Proposals here are for review. Nothing is implemented.

## Goal

The DAG is the primary research index and dependency ledger. Evidence and authored presentations remain in their canonical Git locations; each paper in `atlas/` should eventually be reproducible as an ordered projection of verified bindings plus authored framing, not copied into node JSON. The immediate goal is to recover and find prior research reliably, not generate every paper.

## Saga: five planning sprints, then execution

Each sprint's output is a plan that refines the one before at a named Git revision. No sprint here migrates data. Acceptance of this PR authorizes the direction only: advance one sprint at a time with a separate review and explicit go-ahead. Use cheap deterministic inventory first; no automatic escalation to expensive models.

| Sprint | Question | Output |
| --- | --- | --- |
| 0. Shape (this) | What are the sprints? | This saga plan, light audit, sprint backlog |
| 1. Ground truth | What exists, what is broken, what is bound? | Full audit receipt; **Plan v1** with a policy for stale and missing evidence |
| 2. Meaning | What is a research object and what do its links mean? | **Plan v2**: object and edge contract, tried on paper against eight reference objects |
| 3. Projection | What must the DAG hold to produce a paper? | **Plan v3**: paper projection design, storage and index, one pilot paper chosen |
| 4. Packaging | How is it built safely? | **Plan v4**: small work packages with tests and rollback, for Muse |

Execution starts after a person accepts Plan v4 and the first bounded work package. Size it then. Claude's next task, if authorized, is S1 only; the remainder can be handed to Muse with the evidence and open decisions, not started speculatively.

Five sprints accepted by ooutwire on 2027-01-01.

Why five: evidence links (1) must be understood before meaning is changed (2); the object contract must exist before a paper can be generated from it (3); packages (4) need all three. Sprints 2 and 3 could merge to save tokens, at the risk of designing objects that cannot produce a paper.

## Working direction (to be tested, not decided)

These come from the project brief. Each addition must name what the current store cannot do.

| Direction | Obstruction in the current store | Decided in |
| --- | --- | --- |
| Keep `dag/v2`, extend rather than replace | no replacement justified by the limited census; full invariants need checking | 2 |
| Git is the source of truth, PostgreSQL a rebuildable index | two editable copies would drift | 3 |
| A node is a research object with several presentations (prose, equations, Lean, Aleph IR, code, receipts) | existing artifact locators and correspondence records do not yet establish complete aligned presentations | 2, 3 |
| Missing and unnecessary presentations are marked differently | absence is ambiguous today | 2 |
| Demand and obstruction as a search index beside the permanent id | demand/obstruction retrieval and reusable solution shape are not yet established | 2 |
| Typed links for refutation and objection; records of failed arguments | no explicit refutation edge; partial existing countermodel/provenance and discrepancy records must be reused first | 2 |
| Only deductive links need to be acyclic | discovery and dispute links are not dependencies | 2 |
| Derivations needing several premises together | existing optional `premise_group_ids` and term supply need a documented, tested joint-route interpretation | 2 |
| Classification is an address, never the key | reclassifying must not renumber; reuse spine and taxonomy | 2 |
| Prefer computable Lean; Rust and Python only when they meet another demand | duplicate implementations diverge; executable Lean is not itself a runtime-performance or execution receipt | 2 |
| A paper is an ordered traversal plus its own framing prose | the graph has no reading order | 3 |

## Contract questions to resolve (S2; not a schema migration)

- **Identity and discovery.** Retain permanent node IDs and revision-bound statement hashes. A hash fingerprints an exact payload, not proof of semantic equivalence. Index by demand, carrier/presentation, obstruction and expected witness/result; retain existing spine/band, MSC/PhySH/PhilPapers and other taxonomy addresses as disambiguating, many-to-many classifications. A new demand or distinct scope may point to a related claim, not overwrite it. Start with `dag/codex_spine.json`, `dag/taxonomy/`, `dag/terms_ledger.md` and existing Aleph IR shapes; no new numbering scheme yet.
- **Dependencies vs exploration.** A deductive graph is a strict DAG. Define AND-premise groups and OR-alternative support routes on the same terms before assigning a derived/conditional result or calculating depth. Discovery, similarity and disputes are separate typed relations, possibly cyclic; do not reinterpret existing edge kinds or parity rules without an approved migration. Distinguish graph path length (147 in the original census) from lift count, obstruction count and abstraction layer; a topological depth is not a minimal derivation. Define comparison class and costs for any claimed minimum.

### Presentation contract

A research object is a demand/claim, terms, scope, dependencies, and precise bound evidence. The following are views or obligations, not mandatory duplicate files:

| View | What it supplies |
| --- | --- |
| DAG | Identity, terms, typed prerequisites/routes, demands, obstructions, status, addresses |
| Prose | Meaning, scope, argument, explanation, citations |
| Equations | Mathematical statement and notation when meaningful |
| Lean | Formal statement, exact declaration(s), terms, theorem/proof and allowed trust scope when meaningful |
| Aleph IR / normal form | Loss-aware canonical representation, bindings, and independently checked reuse/equivalence where available |
| Executable witness | Computable Lean preferred when appropriate; Rust/Python/other host only to satisfy distinct checking, performance or interoperability needs |
| Verification receipts | Source, revision, hashes, toolchain/command, checked statement or output, limitations; fresh replay vs historical receipt vs unverified |
| Challenges and alternatives | Counterclaims, countermodels, dissent and failed lifts with terms, provenance, exact inference challenged and disposition |

Separate applicability (required, optional, not applicable, undecided) from availability (bound, missing, stale, external/unverified) and proof/check status. A Lean file alone is not a proof of the intended claim: check statement alignment, terms, trust, dependencies, and receipts. Compilation does not prove physical or empirical adequacy; Rust/Python examples do not substitute for an unbounded proof. When no mathematics is required, preserve the argument, source, counterclaim and review without forcing a formalization.

### Epistemic status and continuation

 Separate claims, supplied terms, proof obligations, witnesses, candidate moves, empirical reports and opinions; an objection may remain open or have different terms. Preserve minority routes and failed attempts without declaring them valid or implying that disagreement alone refutes a claim. Distinguish structural obstruction, admissible lift, and witnessed result; reuse the existing claim/receipt and gate vocabulary. No approval or status promotion follows from an index hit, a model response, a path relocation or a successful finite check.

### Search/replay interface

 By demand and terms, find candidate claims or missing subdemands; return revision-bound evidence, alternate routes, opposing claims and unresolved obligations, then choose continue/lift/refuse. An index is rebuildable, read-only with respect to canonical research; no Woland orchestration or Aleph IR integration during this saga.

## Eight reference objects for Sprint 2

Primitive difference; one additive L1 derivation; the quadratic (L2) selection theorem (`DER-12300`); the owed mixing-conservation premise; one Bell or local-to-global obstruction; one counterexample; one computable Lean definition; one nonmathematical object. Bind each chosen example to its actual existing ID/path and statement revision in S2 (do not invent IDs). The first benchmarks are L1 to L2 and Bell depth: find the results, their explicit terms, dependencies, unresolved obligations and alternative routes; if no adequate route exists, return the obstruction, not a fluent continuation. At least one counterexample must challenge a purported route and at least one object must show why mathematics or executable code is not applicable.

## Out of scope for this saga

New mathematics, research runs, Rust cleanup under `src/`, and building Woland or Aleph IR integration. Sprint 2 may state the contract they would need (demand, retrieve, normalize, find obstruction, reuse, verify, update, then continue, lift or refuse).

## Decisions for review

1. Pilot paper: candidate `atlas/ANA-021-PROJ-OBS/000_projection_obstruction`; confirm the current canonical location and claim bindings in S1, select in S3.
2. Stale and missing evidence (candidate relocation, replay, or retain unresolved): decide at the end of Sprint 1 with counts in hand. No receipt rewriting or authority promotion. Confirm route semantics, representation applicability and minimal lift/cost definitions in S2; do not settle them by inventing fields now.
