# Stage 29 authorization records

<!-- markdownlint-configure-file { "MD013": false } -->

TFQM records TFQ-1328 through TFQ-1364 trace what a report, machine trace or terminal decision can establish on the terms supplied for it. The paper and claim ledger give the original claims. The graph extract preserves each audited statement, status, route and outstanding obligation. [Current manuscript](../../../../experiments/0_u0_u1_genesis_results/authorization_incompleteness/paper.md) · [Recovered prospectus](../../../../experiments/0_u0_u1_genesis_results/authorization_incompleteness/sources/authorization_incompleteness_theory.md) · [Claim ledger](../../../../experiments/0_u0_u1_genesis_results/authorization_incompleteness/sources/authorization_incompleteness_theory_claim_ledger.md) · [Graph extract](computation_authorization.json)

## What the records establish

The 37 source nodes comprise 18 marked `PROVED_LEAN`, six computationally checked, six definitions, one imported assumption and six open. All 37 incident routes are included. Twelve nodes outside the extract occur as route inputs or outputs. The source graph requires every input of a route. Each record retains its own status field and UUID alongside the node's status.

On a supplied proposal type and validity predicate, a sound and complete terminal acceptance bit decides validity. If that predicate has no total decider in the allowed class and the acceptance bit belongs to the class, this rules out such a terminalizer. A Boolean fixture also gives a finite closed terminalizer. TFQM's original axiom report lists five selected results for this archived module. Four list `propext`. The implication from closed two-sided terminalization to acceptance completeness lists no axioms. [Terminal model](../../../../experiments/0_u0_u1_genesis_results/authorization_incompleteness/evidence/original/formal/terminal_authorization_boundary_models.lean) · [Historical axiom report](../../../../experiments/0_u0_u1_genesis_results/authorization_incompleteness/evidence/axiom_reports/originals_axioms_v4.35.0.txt)

| Additional Lean source | Statements covered by its historical replay | Reported axioms |
| --- | --- | --- |
| [Input request](../../../../fm/lean/ProofChecks/ComputabilityDtm2InputRequestPlanned.lean) | The supplied fields encode as `[1, 2, 1, 7, 3, 4]`. Replacing the first element with zero makes it differ from the header. | None for either theorem |
| [Direct candidate](../../../../fm/lean/Studies/CarrierAdmissionGate.lean) | The AIT-DTM0 record assigns partial status to syntax and execution, leaves universality open and sets the selection flag to false. | None for either theorem |
| [Finite behavior table](../../../../fm/lean/ProofChecks/ComputabilityRiceTheoremImport.lean) | Six evaluations cover three codes and two inputs. Six further evaluations give the identity and zero-code test results for those codes. Rice's theorem for a Turing-complete language remains an imported result. | The six behavior entries use `propext`. The six predicate evaluations also use `Classical.choice` and `Quot.sound`. |

The source leaves six questions open. They concern running an encoded input request, the global computability lift, the primitive-difference quotient bridge, selecting the carrier, the Rice/Gödel application and simulation by the finite rule machine. The finite examples and previously checked Mathlib halting bridge have their own terms. [Global lift obligation](../../29_computation/tfq_1338_auth_g5_global_computability_lift.md) · [Formal comparison and earlier builds](authorization_formal.md) · [Rust replay](authorization_replay.md)

## Verification

The source is TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`. All 37 pages match their source Git blobs, record IDs, UUIDs and record statuses. All 21 cited Lean files and four cited Rust files resolve to the original blobs. The three additional replay receipts each record exit code zero and bind the Lean file by SHA-256. Their contract records bind the same bytes. The graph extract includes the receipt paths and the recorded dependencies for each of the 16 declarations. This transfer used those historical receipts. [Pinned TFQM graph](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivation_dag.json)
