# PFP and computation

AuthorityEffect: None.

The deposit's own introduction is [Paper 000](../../../../experiments/pfp/atlas/archive/pfp/000_pfp_introduction/README.md). Its first ledger row says S(n), MSS-N, and runtime execution are distinct. That row is a PFP gap, not an Omega status. The grammars remain [S(n)](../../../../education/002_sn/README.md) and [MSS-N](../../../../education/003_mssn/README.md).

Four records stay separate, matching the action surface in [code/rust/three_role_gate](../../../code/rust/three_role_gate/action.rs):

| Record | What it holds | What it is not |
| --- | --- | --- |
| Passed locally | The proposer's candidate id and lineage | A joint check |
| Holds jointly | Joint witness, contradiction, or unresolved | Authorization |
| Authorized | One license for one state change | Evidence that the change ran |
| Actually ran | The execution record after the license is consumed | A second use of that license |

What was requested is the candidate and its constraints. What was proposed is that candidate plus its lineage. What was performed is the execution record. What was checked is the evaluator's result on those exact bytes. A missing constraint is unresolved. An altered byte string is not the candidate that was submitted.

The [computation band](../../../atlas/papers/007_computation_and_information/README.md) still names the computation records in their own folders. This page does not rerun them. Counts for the PFP ledger are in the [index](../index/INDEX.md).
