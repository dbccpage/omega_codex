# The Genesis ladder

> After this page you can picture a tower built one floor at a time, where every floor is justified by the floors below and everything fetched from outside is written on a bill. You will know what "Genesis" and a "level" mean in this project, and where the teaching folders for it live.

## The toy

Take a box of LEGO bricks, all of one kind, and a notepad. You will build a tower on a table. The rule is strict. You start with one brick on the table. Each new floor must be justified by what is already in the tower. Any brick you take from the box, or any rule you invent, goes on a bill: write it down with a price. LEGO has many bricks and studs and colours. The mathematics starts with only one mark and gives you none of those for free, so treat the box as "things you must pay for".

## Play with it

1. Put one brick on the table and call it "the mark". Do not count its studs. Ask: how many things are here? The honest answer is one. The studs are just how the brick is printed, so they do not give you "two".
2. Put a second brick next to the tower, but not on it. Is the tower any taller? No. Showing a brick is not the same as building it in. Write on the notepad: "brick on the table, not admitted".
3. Now actually build it in. Snap the second brick onto the tower. Write on the bill: "one brick, fetched from the box". Floor 2 exists because you paid for it.
4. Try to tell the two bricks apart using only the tower. Both are the same colour and shape, so there is nothing to say. This is the step that fails. To tell them apart you must add something, for example stick a flat tile on one brick.
5. Count the price of the tile. One tile on its own tells you nothing. You first need a rule such as "tiles can sit on bricks" (item one) and then you place a tile on one brick (item two). Write "two items" on the bill. One item was not enough.
6. Ask a friend to do the same in a different way: a different way of marking one brick, such as a bridge between the two bricks. Both ways cost two items and both separate the bricks. Which cheaper way is "the" right one? Neither is. You chose how to count the cost.

## What you just noticed

Putting something in front of you is not the same as adding it to the tower. In this project that is called **supply is not admission**. Only an **admission** builds a thing into the structure.

A **level** is one floor of the teaching ladder: a single lesson about one small structure, with its assumptions named, its exact statement, and what kind of evidence stands behind it. The bill is the list of **supplied assumptions** for that level.

A **regime** is the whole tower at one moment: what has been admitted so far, and the separations still demanded. A **cost measure** is the way you count the bill, for example the number of items. A **minimum** is only a minimum for one way of counting, in one allowed set of moves.

## What the project actually establishes

The project's wording of Genesis comes from a study called 19L57G1 (called "Genesis" in the repository catalogue). A second study, H3V7N5QF, is called "Genesis ongoing".

| Plain statement | Status | Where it lives |
| --- | --- | --- |
| Showing a token leaves the regime unchanged (`supply_no_op`, `stepE r (.supply t) = some r`). | NOT YET IN THE REPOSITORY as Lean here. The sealed theorem is in the external 19L57G1; the education folder restates it. | Level 00 (`primitives__levels__level_00_presentation_void.md`, historical path, not in current tree), genesis_19L57G1.md (`foundations__genesis_19L57G1.md`, historical path, not in current tree) |
| With one-item responses and no forms or instances, no single item separates the target pair; a form plus one instance costs two. | NOT YET IN THE REPOSITORY as Lean here (named `cost1_insufficient_general` in 19L57G1). The cost of two belongs to one declared grammar. | Level 06 (`primitives__levels__level_06_minimal_candidate_response.md`, historical path, not in current tree) |
| The count of tied cheapest answers depends on the cost measure chosen (6 valid in 3 classes for reading L, 10 in 5 for F, at bounds 2 and 2). | ADMITTED (the measures are declared, not derived) plus a bounded computation in the source. | Level 06 (`primitives__levels__level_06_minimal_candidate_response.md`, historical path, not in current tree), genesis.md (`primitives__genesis.md`, historical path, not in current tree) |
| Which reading is right (is the first mark itself admitted?) is not decided; both are carried. | OWED (the source calls it unresolved). | genesis_19L57G1.md (`foundations__genesis_19L57G1.md`, historical path, not in current tree) |

## What this does not say

- The 33 level numbers are teaching milestones. They are not the S(n) stages, not the MSS indices, and not an order of discovery. The index says so itself.
- Folders 4 and 5 are a reference import. The repository's own education README says it is not a standalone course, not a newly verified implementation and not an active build target. Old test receipts there are history, not fresh results.
- Folders 6 and 7 were written in this repository. They are not part of the import.
- A "minimum of two" is a minimum for the declare-then-assert grammar, compared among responses in that grammar, counted in items. It is not a universal constant.
- Nothing here derives physics or says the mark "contains" structure. Level 100 lists what remains open.

## Try this next

Build the tower again with three bricks and ask for every pair to be told apart. A single tile on one brick leaves two bricks still alike. Count how many items the bill needs. Then change the counting rule (count tile sizes too) and see whether the cheapest answer changes.

## Words used here

- **Genesis**: the project's name for a derivation that starts from the opaque mark `<>` and adds one primitive at a time, each with a stated cost.
- **Level**: one teaching floor, a short lesson page with assumptions, statement and evidence class.
- **Regime**: the list of what has been admitted so far.
- **Admission**: building something into the regime, as opposed to merely showing it.
- **Bill**: the supplied assumptions, written out.
- **Cost measure**: a declared way to count what an answer costs.

## Where this lives

Start with the current Atlas Floor (`../../../../atlas/atlas.md#chapter-1`, historical path, not in current tree). DER-401 (`../../../../atlas/atlas_claim_ledger.md#der-401`, historical path, not in current tree) treats two-ness as supplied in its declared comparison classes. DER-500 (`../../../../atlas/atlas_claim_ledger.md#der-500`, historical path, not in current tree) uses a supplied pointed step to recover composition and counting under its stated clauses. The question of supplying a step internally is OWE-07 (`../../../../atlas/atlas_claim_ledger.md#owe-07`, historical path, not in current tree).

The five folders at a glance.

**Folder 4, the levels** (a reference import). The README (`primitives__README.md`, historical path, not in current tree), the curriculum (`primitives__curriculum.md`, historical path, not in current tree), the reading guide (`primitives__reading_guide.md`, historical path, not in current tree) and the account of Genesis (`primitives__genesis.md`, historical path, not in current tree). The levels index (`primitives__levels__README.md`, historical path, not in current tree) lists 33 levels. A guided tour, grouped by theme:

| Levels | What the group is about, in one sentence | Examples |
| --- | --- | --- |
| 00 to 05 | The opaque mark, supply versus admission, the first difference, form arities, instances, and the regime itself. | 00 (`primitives__levels__level_00_presentation_void.md`, historical path, not in current tree), 02 (`primitives__levels__level_02_primitive_difference_separation.md`, historical path, not in current tree), 05 (`primitives__levels__level_05_metatheoretic_regime_state.md`, historical path, not in current tree) |
| 06 to 09 | The price of telling two things apart, what an observer can see, renaming, and the two readings. | 06 (`primitives__levels__level_06_minimal_candidate_response.md`, historical path, not in current tree), 07 (`primitives__levels__level_07_observational_context_profiles.md`, historical path, not in current tree), 09 (`primitives__levels__level_09_readings_branch_closure.md`, historical path, not in current tree) |
| 10 to 12 | What axioms a proof uses, when two orders of steps agree, and replaying a history byte for byte. | 10 (`primitives__levels__level_10_epistemic_quarantine.md`, historical path, not in current tree), 11 (`primitives__levels__level_11_trace_algebra_confluence.md`, historical path, not in current tree) |
| 13 to 15 | Obstructions, bounded search that may end "unknown", and who may authorize a step. | 14 (`primitives__levels__level_14_search_exhaustion_gate.md`, historical path, not in current tree), 15 (`primitives__levels__level_15_progress_licensing_contract.md`, historical path, not in current tree) |
| 16 and 17 | Maps that recover the base but can erase extra information, and digests versus real identity. | 16 (`primitives__levels__level_16_presentation_descent_coherence.md`, historical path, not in current tree), 17 (`primitives__levels__level_17_digest_identity_compression.md`, historical path, not in current tree) |
| 18 to 21 | Models that someone supplies (cochains, finite spectra, reflection, a four-simplex), fenced so supplied is not derived. | 18 (`primitives__levels__level_18_discrete_cochain_fencing.md`, historical path, not in current tree), 21 (`primitives__levels__level_21_combinatorial_simplex_ceiling.md`, historical path, not in current tree) |
| 22 and 23 | Embedding families of structures, and gluing two overlapping views only when they agree. | 22 (`primitives__levels__level_22_conservative_family_embedding.md`, historical path, not in current tree), 23 (`primitives__levels__level_23_observer_descent_gluing.md`, historical path, not in current tree) |
| 29 to 66 | Costs around loops, a fixed-capacity local observer, exact supplied arithmetic and marginals, translations that preserve observations, and signed products. | 29 (`primitives__levels__level_29_native_structure_separations.md`, historical path, not in current tree), 55 (`primitives__levels__level_55_no_signaling_marginal_bounds.md`, historical path, not in current tree), 65 (`primitives__levels__level_65_quantum_gravity_bridge_commuting.md`, historical path, not in current tree), 66 (`primitives__levels__level_66_signed_sum_character_refusal.md`, historical path, not in current tree) |
| 80 to 100 | What holds at every reachable state, translations checked by search, and a final ledger of what is still open. | 80 (`primitives__levels__level_80_scoped_authorization_invariants.md`, historical path, not in current tree), 93 (`primitives__levels__level_93_compiler_preservation_translation.md`, historical path, not in current tree), 100 (`primitives__levels__level_100_open_horizon_claim_ledger.md`, historical path, not in current tree) |

**Folder 5, reading notes** (a reference import). A reading of the second study, H3V7N5QF ("Genesis ongoing"), which uses a different little language: terms, an assertion written `xry`, and four changes (identify, remove, add a term, add an assertion). The folder README lists 25 manuscripts and 22 level pages. Start at the README (`reading_notes__README.md`, historical path, not in current tree), then genesis_ongoing.md (`reading_notes__genesis_ongoing.md`, historical path, not in current tree).

**Folder 6, foundations** (written in this repository). Three inventories that sort every claim by how it is backed: proved in Lean, computed exactly, stated in prose only, or imported. this_repo.md (`foundations__this_repo.md`, historical path, not in current tree) covers what this repository holds, genesis_19L57G1.md (`foundations__genesis_19L57G1.md`, historical path, not in current tree) covers the first study, genesis_ongoing.md (`foundations__genesis_ongoing.md`, historical path, not in current tree) the second. These were written from clones that were read, not rebuilt.

**Folder 7, language** (written in this repository). One file, [spec.md](language_spec.md), a small formal language for "only say what you have admitted". The companion page is [A language for saying only what you have](12b_a_language_for_saying_only_what_you_have.md).

**Folder 999, external publications.** Two sub-folders, each answering one public paper or post: one about a claimed proof of the Aaronson-Ambainis conjecture, one about a holographic brain paper and a social-media post. Each has a README, a plan graph, a plain-language dissection and checking scripts. They show the project's habit of checking a claim on its record. See the Aaronson-Ambainis README (`../../../../experiments/product_paper_ripper/aaronson_ambainis_proof_claim/1_README.md`, historical path, not in current tree) and the holographic brain README (`../../../../experiments/product_paper_ripper/threads_simulation_and_consciousness/1_README.md`, historical path, not in current tree).

Also: the education README (`../README.md`, historical path, not in current tree) for the import limits, and the archival copy of Genesis (`../../../../atlas/papers/000_genesis/docs/provenance_crosswalk.md`, historical path, not in current tree) (read-only).
