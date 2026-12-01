# From U0 to computation and its meaning

**Authoring workspace:** `experiments/computation/`

**Graph:** [dag/computation_dag.json](dag/computation_dag.json) (`computation-research-0.1`, status `SOURCE_REVIEW_IN_PROGRESS`)

**AuthorityEffect:** None

This file is the live manuscript for the local computation research map. Chapters 1 and 2 open this edition. The node table remains the index of open obligations. Checked arguments stay on their cards and in the two historical manuscripts named below. This edition does not discharge the thirty-two nodes.

## 1. How to read

`CMP-G06`. This file is the only live manuscript. [From U0 to Computation](from_u0_to_computation/paper.md) and [Witnessed-Difference Erasure](witnessed_difference_erasure/paper.md) are historical editions. Their claim rows stay on those files. Citing a companion does not discharge a node on this map.

[monograph_disposition.jsonl](monograph_disposition.jsonl) records those three roles and one row for each tracked file under `experiments/computation` and `experiments/z_jhc`. [code/monograph_disposition.py](code/monograph_disposition.py) is the witness for that register. The row count is the tracked-file count at the revision under check. It is not a permanent census.

AuthorityEffect on this manuscript is None. A result here has force only on the terms named by its own row.

[code/check_live_manuscript.py](code/check_live_manuscript.py) checks this file against [paper_claim_ledger.md](paper_claim_ledger.md). The claim ids match one to one. Node rows `CMP-000` through `CMP-031` stay `OPEN`. Edition rows stay `RECORDED`.

## 2. A draft definition

`CMP-G07`. The draft [what_is_computation.md](intake/z_jhc/pfp_classical_computation/what_is_computation.md) is not accepted. Its opening wording is not a theorem. AuthorityEffect on that draft is None. Accepting the opening sentence would settle manuscript wording only. It would not move a CMP node.

The draft withdraws the previous four-slot form. That form said a computation exists only inside the form. The draft calls that a castle. The withdrawal stays. This edition does not restore the four-slot form.

The draft's opening wording, quoted and not accepted, is:

> Computation is foundational. From the two-ended floor upward, the cosmos proceeds by finite local rewrites of witnessed distinctions. That proceeding is a computation. It is not a machine added after the cosmos is already there, and it is not a status granted when a form is filled.

The draft's tape sentence, quoted and not accepted, is:

> A tape and a head are one priced computation, with a grammar and a supply of marks. They are not the foundation, and their absence is not the absence of computation.

A tape is one priced case in the draft. It is not a theorem of this edition.

The draft still names `experiments/z_jhc/chatgpt_vs_jeremy_what_is_a_computation.md` and section 1 of `experiments/z_jhc/gemini_carbon_high.md` as the source of the pressure. Those bytes are now at [chatgpt_vs_jeremy_what_is_a_computation.md](intake/z_jhc/chatgpt_vs_jeremy_what_is_a_computation.md) and [gemini_carbon_high.md](intake/z_jhc/gemini_carbon_high.md). They are wording pressure. They are not an authority.

Questions 2 through 5 in the draft stay closed until the opening sentence is accepted. This edition does not answer them.

Question 2. What is a quantum computation?

Question 3. What is computational irreducibility?

Question 4. Where does Wolfram overclaim?

Question 5. How do qubits and the QFT meet the Chalmers experiments?

## Statement

Record the local route from a supplied U0 occurrence and a witnessed irreflexive relation through naming, rewriting, machines, cost, counting, multiway histories, quantum readout, and physical interpretation. Each node remains an open review obligation. An incoming edge is either a proposed research prerequisite or a comparison. Neither kind transfers a proof.

## Holds On (Terms)

The graph's term catalog supplies these names. A result on this map has force only on the terms named by its own card.

`CMP-G05` records the status marks below. The marks are stored. This edition does not construct a term.

Fifteen terms are marked `SUPPLIED_OR_TO_BE_CONSTRUCTED`: `HOST`, `REL`, `ORBIT`, `REFERENCE`, `RESOURCE`, `RULES`, `COST`, `ALGEBRA`, `PHYSICS`, `RANDOMNESS`, `ENDPOINT_READOUT`, `FORMAL_POLYNOMIAL`, `COUNTING_DOMAIN`, `MACHINE_ENCODING`, `VERIFIER_INPUT`.

Seven terms are marked `SUPPLIED_FOR_THIS_COMPARISON`: `TERM_UNORDERED_PAIR_WITH_REPETITION`, `TERM_DECIDABLE_EQUALITY_ON_H`, `TERM_DIRECTED_NONINJECTIVE_STEP`, `TERM_EQUAL_INITIAL_CONDITION`, `TWO_QUBIT_PRODUCT_RETRACTION`, `XX_QUARTER_TURN`, `COMPUTATIONAL_BASIS_READOUT`.

## Discharges / Extends

Review remains open. This edition records the graph census below and points at existing cards. It adds no proof edge and changes no node bucket.

On this checkout the graph file records:

- `CMP-G01`. 32 nodes, 73 edges, and 22 terms. Every bucket is `OWED`. Every `authority_effect` is `None`. The file status is `SOURCE_REVIEW_IN_PROGRESS`.
- `CMP-G02`. The only edge kinds are `requires_review_of` and `provides_comparison`.
- `CMP-G03`. Review totals are `inventory` 2529, `reviewed_in_full` 1808, `partially_reviewed` 4, and `pending` 717.
- guide path `dag/derivation_dag.json` at repository revision `25f6b6b2db89bb77b968e6746528e0d95a805cb0`

Those review totals are the numbers stored in the graph. This edition did not re-read the inventory row by row.

## Counterexamples / Excluded Scope

`countermodel:` none added in this edition.

`obstructs:` treating a `requires_review_of` edge, a `provides_comparison` edge, a source-file hash, or a full reading mark as a proof of the target node. The graph's own edge notes say a prerequisite carries no proof or authority transfer, and a comparison does not become part of the target definition.

`CMP-G04`. Companion manuscripts are separate ledgers. [From U0 to Computation](from_u0_to_computation/paper.md) and [Witnessed-Difference Erasure](witnessed_difference_erasure/paper.md) keep their own claim rows. This index does not import their rows as discharges of `CMP-000` through `CMP-031`. Citing them here does not move a node out of `OWED`. `OWE-51` stays open in those manuscripts.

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

Chapters 1 and 2 are the opening of this edition. The node table remains the index of open obligations. Later chapters stay scheduled in [comp_merge_epic_plan.md](comp_merge_epic_plan.md) and are not written in this edition. No node is discharged.

[Claim ledger](paper_claim_ledger.md) | [Change log](paper_change_log.md)
