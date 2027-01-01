# 002: DAG renovation, saga plan and direction (Sprint 0)

**AuthorityEffect:** None. Proposals here are for review. Nothing is implemented.

## Goal

The DAG is the primary research artifact. Each paper in `atlas/` becomes a projection of it: choose a paper, and it is generated from stored pieces. Not required soon.

## Saga: five planning sprints, then execution

Each sprint's output is a plan that refines the one before. No sprint here migrates data.

| Sprint | Question | Output |
| --- | --- | --- |
| 0. Shape (this) | What are the sprints? | This saga plan, light audit, sprint backlog |
| 1. Ground truth | What exists, what is broken, what is bound? | Full audit receipt; **Plan v1** with a policy for stale and missing evidence |
| 2. Meaning | What is a research object and what do its links mean? | **Plan v2**: object and edge contract, tried on paper against eight reference objects |
| 3. Projection | What must the DAG hold to produce a paper? | **Plan v3**: paper projection design, storage and index, one pilot paper chosen |
| 4. Packaging | How is it built safely? | **Plan v4**: small work packages with tests and rollback, for Muse |

Execution starts after a person accepts Plan v4. Size it then.

Why five: evidence links (1) must be understood before meaning is changed (2); the object contract must exist before a paper can be generated from it (3); packages (4) need all three. Sprints 2 and 3 could merge to save tokens, at the risk of designing objects that cannot produce a paper.

## Working direction (to be tested, not decided)

These come from the project brief. Each addition must name what the current store cannot do.

| Direction | Obstruction in the current store | Decided in |
| --- | --- | --- |
| Keep `dag/v2`, extend rather than replace | none; it is well formed | 2 |
| Git is the source of truth, PostgreSQL a rebuildable index | two editable copies would drift | 3 |
| A node is a research object with several presentations (prose, equations, Lean, Aleph IR, code, receipts) | nodes carry no prose or equations a paper can use | 2, 3 |
| Missing and unnecessary presentations are marked differently | absence is ambiguous today | 2 |
| Demand and obstruction as a search index beside the permanent id | nodes do not say why they were needed | 2 |
| Typed links for refutation and objection; records of failed arguments | no such edge kind or record | 2 |
| Only deductive links need to be acyclic | discovery and dispute links are not dependencies | 2 |
| Derivations needing several premises together | pairwise edges do not say which premises are jointly needed | 2 |
| Classification is an address, never the key | reclassifying must not renumber | 2 |
| Prefer computable Lean; Rust and Python only when they meet another demand | duplicate implementations diverge | 2 |
| A paper is an ordered traversal plus its own framing prose | the graph has no reading order | 3 |

## Eight reference objects for Sprint 2

Primitive difference; one additive L1 derivation; the quadratic (L2) selection theorem (`DER-12300`); the owed mixing-conservation premise; one Bell or local-to-global obstruction; one counterexample; one computable Lean definition; one nonmathematical object. The first benchmarks are L1 to L2 and Bell depth: find the results, their dependencies, unresolved terms and other routes.

## Out of scope for this saga

New mathematics, research runs, Rust cleanup under `src/`, and building Woland or Aleph IR integration. Sprint 2 may state the contract they would need (demand, retrieve, normalize, find obstruction, reuse, verify, update, then continue, lift or refuse).

## Decisions for review

1. Is five the right number of sprints, or should 2 and 3 merge?
2. Pilot paper: recommended `atlas/ANA-021-PROJ-OBS/000_projection_obstruction`, since it is the example the goal names.
3. Stale and missing evidence (relocate, replay, or record as STALE): decide at the end of Sprint 1, with counts in hand.
