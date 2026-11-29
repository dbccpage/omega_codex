# From U0 to computation and its meaning

**Authoring workspace:** `experiments/computation/`

**Graph:** [dag/computation_dag.json](dag/computation_dag.json) (`computation-research-0.1`, status `SOURCE_REVIEW_IN_PROGRESS`)

**AuthorityEffect:** None

This manuscript is the index for the local computation research map. It does not discharge the thirty-two nodes. Checked arguments stay on their cards and in the two companion manuscripts named below.

## Statement

Record the local route from a supplied U0 occurrence and a witnessed irreflexive relation through naming, rewriting, machines, cost, counting, multiway histories, quantum readout, and physical interpretation. Each node remains an open review obligation. An incoming edge is either a proposed research prerequisite or a comparison. Neither kind transfers a proof.

## Holds On (Terms)

The graph's term catalog supplies these names. A result on this map has force only on the terms named by its own card.

Fifteen terms are marked `SUPPLIED_OR_TO_BE_CONSTRUCTED`: `HOST`, `REL`, `ORBIT`, `REFERENCE`, `RESOURCE`, `RULES`, `COST`, `ALGEBRA`, `PHYSICS`, `RANDOMNESS`, `ENDPOINT_READOUT`, `FORMAL_POLYNOMIAL`, `COUNTING_DOMAIN`, `MACHINE_ENCODING`, `VERIFIER_INPUT`.

Seven terms are marked `SUPPLIED_FOR_THIS_COMPARISON`: `TERM_UNORDERED_PAIR_WITH_REPETITION`, `TERM_DECIDABLE_EQUALITY_ON_H`, `TERM_DIRECTED_NONINJECTIVE_STEP`, `TERM_EQUAL_INITIAL_CONDITION`, `TWO_QUBIT_PRODUCT_RETRACTION`, `XX_QUARTER_TURN`, `COMPUTATIONAL_BASIS_READOUT`.

## Discharges / Extends

Review remains open. This edition records the graph census below and points at existing cards. It adds no proof edge and changes no node bucket.

On this checkout the graph file records:

- 32 nodes, every bucket `OWED`, every `authority_effect` `None`
- 73 edges
- 22 terms
- edge kinds `requires_review_of` and `provides_comparison` only
- guide path `dag/derivation_dag.json` at repository revision `25f6b6b2db89bb77b968e6746528e0d95a805cb0`
- review totals `inventory` 2529, `reviewed_in_full` 1808, `partially_reviewed` 4, `pending` 717

Those review totals are the numbers stored in the graph. This edition did not re-read the inventory row by row.

## Counterexamples / Excluded Scope

`countermodel:` none added in this edition.

`obstructs:` treating a `requires_review_of` edge, a `provides_comparison` edge, a source-file hash, or a full reading mark as a proof of the target node. The graph's own edge notes say a prerequisite carries no proof or authority transfer, and a comparison does not become part of the target definition.

Companion manuscripts are separate ledgers. [From U0 to Computation](from_u0_to_computation/paper.md) and [Witnessed-Difference Erasure](witnessed_difference_erasure/paper.md) keep their own claim rows. Citing them here does not move a `CMP-*` node out of `OWED`. `OWE-51` stays open in those manuscripts.

Card prose was not rewritten. Relative links inside [dag/derivations](dag/derivations) that step up to `code/`, `rust/`, or the repository root are one directory short of those targets. A link to `../computation_dag.json` still reaches the graph.

## Lean / Rust / Receipt Pointers

The node table is the receipt index. Each card is the obligation. Local Lean and Rust checks named by a card stay on that card. This file does not replay them.

| Node | Obligation | Card |
| --- | --- | --- |
| `CMP-000` | Formal host and checks | [cmp-000.md](dag/derivations/cmp-000.md) |
| `CMP-001` | Inscription and supplied U0 | [cmp-001.md](dag/derivations/cmp-001.md) |
| `CMP-002` | Witnessed irreflexivity | [cmp-002.md](dag/derivations/cmp-002.md) |
| `CMP-003` | Relational and involution presentations | [cmp-003.md](dag/derivations/cmp-003.md) |
| `CMP-004` | Relative binary naming | [cmp-004.md](dag/derivations/cmp-004.md) |
| `CMP-005` | Supply copying and composition | [cmp-005.md](dag/derivations/cmp-005.md) |
| `CMP-006` | Boolean coupling and NAND | [cmp-006.md](dag/derivations/cmp-006.md) |
| `CMP-007` | Rewriting and reach | [cmp-007.md](dag/derivations/cmp-007.md) |
| `CMP-008` | Continuation sufficiency | [cmp-008.md](dag/derivations/cmp-008.md) |
| `CMP-009` | Completion retention and erasure | [cmp-009.md](dag/derivations/cmp-009.md) |
| `CMP-010` | Binary tape simulation | [cmp-010.md](dag/derivations/cmp-010.md) |
| `CMP-011` | Universal interpreter | [cmp-011.md](dag/derivations/cmp-011.md) |
| `CMP-012` | Halting and diagonalization | [cmp-012.md](dag/derivations/cmp-012.md) |
| `CMP-013` | Cost and encoding | [cmp-013.md](dag/derivations/cmp-013.md) |
| `CMP-014` | P on declared terms | [cmp-014.md](dag/derivations/cmp-014.md) |
| `CMP-015` | NP and verification | [cmp-015.md](dag/derivations/cmp-015.md) |
| `CMP-016` | Reductions and Cook Levin | [cmp-016.md](dag/derivations/cmp-016.md) |
| `CMP-017` | P versus NP | [cmp-017.md](dag/derivations/cmp-017.md) |
| `CMP-018` | Counting and cancellation | [cmp-018.md](dag/derivations/cmp-018.md) |
| `CMP-019` | Irreducibility | [cmp-019.md](dag/derivations/cmp-019.md) |
| `CMP-020` | Multiway histories | [cmp-020.md](dag/derivations/cmp-020.md) |
| `CMP-021` | Ruliad research target | [cmp-021.md](dag/derivations/cmp-021.md) |
| `CMP-022` | Boundary algebra and readout | [cmp-022.md](dag/derivations/cmp-022.md) |
| `CMP-023` | Quantum states and gates | [cmp-023.md](dag/derivations/cmp-023.md) |
| `CMP-024` | QFT and uniform algorithms | [cmp-024.md](dag/derivations/cmp-024.md) |
| `CMP-025` | BQP error and fault tolerance | [cmp-025.md](dag/derivations/cmp-025.md) |
| `CMP-026` | Physical meaning and realization | [cmp-026.md](dag/derivations/cmp-026.md) |
| `CMP-027` | Engine continuation loop | [cmp-027.md](dag/derivations/cmp-027.md) |
| `CMP-028` | External VP VNP | [cmp-028.md](dag/derivations/cmp-028.md) |
| `CMP-029` | External ETH | [cmp-029.md](dag/derivations/cmp-029.md) |
| `CMP-030` | Google Cogentic integer factorization | [cmp_030.md](dag/derivations/cmp_030.md) |
| `CMP-031` | Randomized computation and expected cost | [cmp_031.md](dag/derivations/cmp_031.md) |

The package [README](README.md) keeps the projection examples and the source-inventory reading rule. A full reading of a source file is not a discharge of the node that cites it.

The monograph edition that would carry this index from U0 through quantum readout to an open intelligence question is planned in [comp_merge_epic_plan.md](comp_merge_epic_plan.md). This file remains the index until that edition is reviewed.

[Claim ledger](paper_claim_ledger.md) | [Change log](paper_change_log.md)
