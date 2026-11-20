# OPS-SELF-CERTIFICATION-PACKET

Stage: [OBSERVER_PRESHEAF](../stages/OBSERVER_PRESHEAF.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Read as a provenance packet, the sentence "I verified this and certify it" is (p, p, p): one identifier and one principal in the proposer, evaluator and authorizer roles. All three pairs of roles coincide. The gate returns REJECTED with the reasons SELF_AUTHORIZATION, EVALUATOR_IS_PROPOSER and EVALUATOR_IS_AUTHORIZER, in that order (fixture case i_verified_this_and_certify_it; test test_self_certification_sentence_is_rejected_on_three_counts). The note's reading of this as a single-patch gluing on the role cover with no descent data is prose, and is not computed.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 1
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The role policy is the authority note's PairwiseDistinct, principals included, which is declared by the regime and not derived from the evidence. A regime that permits self-attestation gives SELF_ATTESTED for the same packet.

## Source status

Ledger row L035-C6: proved + computed. The gate test runs here.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/three_role_gate/lib.rs`

- file: [code/rust/src/three_role_gate/lib.rs](../../../../../../code/rust/src/three_role_gate/lib.rs)
- sha256 (`bytes`): `8dd3e0d9d3cf1c30d20dfd4d86c864c2a400fd5193889dacfa56f38ebc114e2c`
- cited in: node.source, record TFQ-2522
- note: no test is cited for this symbol; its crate is tfqm_three_role_gate
- counts toward the grade: yes

### Rust: `code/rust/src/three_role_gate/tests/gate.rs`

- file: [code/rust/src/three_role_gate/tests/gate.rs](../../../../../../code/rust/src/three_role_gate/tests/gate.rs)
- sha256 (`bytes`): `581bef6bbc2e12a90a351efc62e304793d0b33c32a1c29cf994c1b9099737adc`
- cited in: node.rust, node.source, record TFQ-2522
- check: `cd code/rust && cargo test -p tfqm_three_role_gate self_certification_sentence_is_rejected_on_three_counts`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `self_certification_sentence_is_rejected_on_three_counts` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_three_role_gate self_certification_sentence_is_rejected_on_three_counts` |

- counts toward the grade: yes

### Documents and data: `atlas/finite_obstruction_calculus/lggr_quantum_observer_presheaf/claim_ledger.md`

- file: `atlas/finite_obstruction_calculus/lggr_quantum_observer_presheaf/claim_ledger.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/lggr_quantum_observer_presheaf/lggr_and_the_quantum_observer_presheaf.md`

- file: `atlas/finite_obstruction_calculus/lggr_quantum_observer_presheaf/lggr_and_the_quantum_observer_presheaf.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `code/rust/src/three_role_gate/fixtures/three_role_provenance_fixtures.json`

- file: [code/rust/src/three_role_gate/fixtures/three_role_provenance_fixtures.json](../../../../../../code/rust/src/three_role_gate/fixtures/three_role_provenance_fixtures.json)
- sha256 (`lf-normalised`): `bea22cced6a7a851f67ecaab5e5adbe6472a9c35e88ccd937fd0be4936793287`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/35_foc035_observer_presheaf/tfq_2522_ops_self_certification_packet.md`

- file: [dag/derivations/35_foc035_observer_presheaf/tfq_2522_ops_self_certification_packet.md](../../../../../../dag/derivations/35_foc035_observer_presheaf/tfq_2522_ops_self_certification_packet.md)
- sha256 (`lf-normalised`): `bf266113f82f830f1dcaea268c1369345796490828b83ff17e83504451d62188`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2522
- counts toward the grade: no

## Routes

Incoming (1):

- `OPS-R-SELF-CERTIFICATION-PACKET` `COMPUTED`: [OPS-THREE-ROLE-GATE](OPS-THREE-ROLE-GATE.md) (COMPUTATIONALLY_CHECKED)

Outgoing (1):

- `OPS-R-AP-CARD-PROPOSAL` `RECORD_PARENT`: [OPS-AP-CARD-PROPOSAL](OPS-AP-CARD-PROPOSAL.md) (SOURCE_RECORD)
