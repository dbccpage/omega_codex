# Claim ledger: From U0 to computation and its meaning

Each row is a claim in [paper.md](paper.md). Node rows repeat the open obligation on the card. They do not add a proof. Package rows record the graph census read for this edition.

Status words used here: `RECORDED` means the cited file contained that count or pointer when this edition was written. `OPEN` means the node bucket is `OWED` and this edition does not discharge it.

`CMP-G06` and `CMP-G07` record the file register and the unaccepted draft. They do not discharge a node.

| Claim ID | Section | Claim | Status | Node | Witness | Limit |
| --- | --- | --- | --- | --- | --- | --- |
| `CMP-G01` | Discharges / Extends | The graph file has 32 nodes, 73 edges, and 22 terms. Every node bucket is `OWED`. Every node `authority_effect` is `None`. The file status is `SOURCE_REVIEW_IN_PROGRESS`. | `RECORDED` | - | [dag/computation_dag.json](dag/computation_dag.json) | Census of that file on this checkout. Not a replay of each source. |
| `CMP-G02` | Discharges / Extends | The only edge kinds are `requires_review_of` and `provides_comparison`. | `RECORDED` | - | [dag/computation_dag.json](dag/computation_dag.json) `edge_kinds` | A prerequisite edge carries no proof. A comparison edge does not enter the target definition. |
| `CMP-G03` | Discharges / Extends | The graph records review totals `inventory` 2529, `reviewed_in_full` 1808, `partially_reviewed` 4, `pending` 717. | `RECORDED` | - | [dag/computation_dag.json](dag/computation_dag.json) `review_totals` | Stored totals. This edition did not re-count the inventory. |
| `CMP-G04` | Counterexamples / Excluded Scope | The companion manuscripts keep their own ledgers. This index does not import their rows as discharges of `CMP-000`-`CMP-031`. | `RECORDED` | - | [from_u0_to_computation/paper_claim_ledger.md](from_u0_to_computation/paper_claim_ledger.md); [witnessed_difference_erasure/paper_claim_ledger.md](witnessed_difference_erasure/paper_claim_ledger.md) | `OWE-51` remains open in those manuscripts. |
| `CMP-G05` | Holds On (Terms) | Fifteen terms are `SUPPLIED_OR_TO_BE_CONSTRUCTED`. Seven terms are `SUPPLIED_FOR_THIS_COMPARISON`. | `RECORDED` | - | [dag/computation_dag.json](dag/computation_dag.json) `terms_catalog` | Status marks as stored. Not a construction of any term. |
| `CMP-G06` | 1. How to read | This file is the only live manuscript. The two companion paper.md files are historical editions. The register records those three roles and one row for each tracked file under experiments/computation and experiments/z_jhc. | `RECORDED` | - | [monograph_disposition.jsonl](monograph_disposition.jsonl); [code/monograph_disposition.py](code/monograph_disposition.py) | The row count is the tracked-file count at the revision under check. It is not a permanent census. |
| `CMP-G07` | 2. A draft definition | The draft is not accepted. Its opening wording is not a theorem. AuthorityEffect is None. The four-slot castle stays withdrawn. Questions 2 through 5 stay closed. In the draft, a tape and a head are one priced case. | `RECORDED` | - | [what_is_computation.md](intake/z_jhc/pfp_classical_computation/what_is_computation.md) | Accepting the opening sentence would settle manuscript wording only. It would not move a CMP node. |
| `CMP-000` | Node table | Formal host and checks. | `OPEN` | `CMP-000` | [dag/derivations/cmp-000.md](dag/derivations/cmp-000.md) | Card states that review remains open. |
| `CMP-001` | Node table | Inscription and supplied U0. | `OPEN` | `CMP-001` | [dag/derivations/cmp-001.md](dag/derivations/cmp-001.md) | Card states that review remains open. |
| `CMP-002` | Node table | Witnessed irreflexivity. | `OPEN` | `CMP-002` | [dag/derivations/cmp-002.md](dag/derivations/cmp-002.md) | Card states that review remains open. |
| `CMP-003` | Node table | Relational and involution presentations. | `OPEN` | `CMP-003` | [dag/derivations/cmp-003.md](dag/derivations/cmp-003.md) | Card states that review remains open. |
| `CMP-004` | Node table | Relative binary naming. | `OPEN` | `CMP-004` | [dag/derivations/cmp-004.md](dag/derivations/cmp-004.md) | Card states that review remains open. |
| `CMP-005` | Node table | Supply copying and composition. | `OPEN` | `CMP-005` | [dag/derivations/cmp-005.md](dag/derivations/cmp-005.md) | Card states that review remains open. |
| `CMP-006` | Node table | Boolean coupling and NAND. | `OPEN` | `CMP-006` | [dag/derivations/cmp-006.md](dag/derivations/cmp-006.md) | Card states that review remains open. |
| `CMP-007` | Node table | Rewriting and reach. | `OPEN` | `CMP-007` | [dag/derivations/cmp-007.md](dag/derivations/cmp-007.md) | Card states that review remains open. |
| `CMP-008` | Node table | Continuation sufficiency. | `OPEN` | `CMP-008` | [dag/derivations/cmp-008.md](dag/derivations/cmp-008.md) | Card states that review remains open. |
| `CMP-009` | Node table | Completion retention and erasure. | `OPEN` | `CMP-009` | [dag/derivations/cmp-009.md](dag/derivations/cmp-009.md) | Card states that review remains open. |
| `CMP-010` | Node table | Binary tape simulation. | `OPEN` | `CMP-010` | [dag/derivations/cmp-010.md](dag/derivations/cmp-010.md) | Card states that review remains open. |
| `CMP-011` | Node table | Universal interpreter. | `OPEN` | `CMP-011` | [dag/derivations/cmp-011.md](dag/derivations/cmp-011.md) | Card states that review remains open. |
| `CMP-012` | Node table | Halting and diagonalization. | `OPEN` | `CMP-012` | [dag/derivations/cmp-012.md](dag/derivations/cmp-012.md) | Card states that review remains open. |
| `CMP-013` | Node table | Cost and encoding. | `OPEN` | `CMP-013` | [dag/derivations/cmp-013.md](dag/derivations/cmp-013.md) | Card states that review remains open. |
| `CMP-014` | Node table | P on declared terms. | `OPEN` | `CMP-014` | [dag/derivations/cmp-014.md](dag/derivations/cmp-014.md) | Card states that review remains open. |
| `CMP-015` | Node table | NP and verification. | `OPEN` | `CMP-015` | [dag/derivations/cmp-015.md](dag/derivations/cmp-015.md) | Card states that review remains open. |
| `CMP-016` | Node table | Reductions and Cook Levin. | `OPEN` | `CMP-016` | [dag/derivations/cmp-016.md](dag/derivations/cmp-016.md) | Card states that review remains open. |
| `CMP-017` | Node table | P versus NP. | `OPEN` | `CMP-017` | [dag/derivations/cmp-017.md](dag/derivations/cmp-017.md) | Card states that review remains open. |
| `CMP-018` | Node table | Counting and cancellation. | `OPEN` | `CMP-018` | [dag/derivations/cmp-018.md](dag/derivations/cmp-018.md) | Card states that review remains open. |
| `CMP-019` | Node table | Irreducibility. | `OPEN` | `CMP-019` | [dag/derivations/cmp-019.md](dag/derivations/cmp-019.md) | Card states that review remains open. |
| `CMP-020` | Node table | Multiway histories. | `OPEN` | `CMP-020` | [dag/derivations/cmp-020.md](dag/derivations/cmp-020.md) | Card states that review remains open. |
| `CMP-021` | Node table | Ruliad research target. | `OPEN` | `CMP-021` | [dag/derivations/cmp-021.md](dag/derivations/cmp-021.md) | Card states that review remains open. |
| `CMP-022` | Node table | Boundary algebra and readout. | `OPEN` | `CMP-022` | [dag/derivations/cmp-022.md](dag/derivations/cmp-022.md) | Card states that review remains open. |
| `CMP-023` | Node table | Quantum states and gates. | `OPEN` | `CMP-023` | [dag/derivations/cmp-023.md](dag/derivations/cmp-023.md) | Card states that review remains open. |
| `CMP-024` | Node table | QFT and uniform algorithms. | `OPEN` | `CMP-024` | [dag/derivations/cmp-024.md](dag/derivations/cmp-024.md) | Card states that review remains open. |
| `CMP-025` | Node table | BQP error and fault tolerance. | `OPEN` | `CMP-025` | [dag/derivations/cmp-025.md](dag/derivations/cmp-025.md) | Card states that review remains open. |
| `CMP-026` | Node table | Physical meaning and realization. | `OPEN` | `CMP-026` | [dag/derivations/cmp-026.md](dag/derivations/cmp-026.md) | Card states that review remains open. |
| `CMP-027` | Node table | Engine continuation loop. | `OPEN` | `CMP-027` | [dag/derivations/cmp-027.md](dag/derivations/cmp-027.md) | Card states that review remains open. |
| `CMP-028` | Node table | External VP VNP. | `OPEN` | `CMP-028` | [dag/derivations/cmp-028.md](dag/derivations/cmp-028.md) | Card states that review remains open. |
| `CMP-029` | Node table | External ETH. | `OPEN` | `CMP-029` | [dag/derivations/cmp-029.md](dag/derivations/cmp-029.md) | Card states that review remains open. |
| `CMP-030` | Node table | Google Cogentic integer factorization. | `OPEN` | `CMP-030` | [dag/derivations/cmp_030.md](dag/derivations/cmp_030.md) | Card states that review remains open. The card filename uses an underscore. |
| `CMP-031` | Node table | Randomized computation and expected cost. | `OPEN` | `CMP-031` | [dag/derivations/cmp_031.md](dag/derivations/cmp_031.md) | Card states that review remains open. The card filename uses an underscore. |
