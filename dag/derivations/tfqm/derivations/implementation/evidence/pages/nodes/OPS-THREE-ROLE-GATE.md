# OPS-THREE-ROLE-GATE

Stage: [OBSERVER_PRESHEAF](../stages/OBSERVER_PRESHEAF.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> ThreeRoleGate(scope, admitted_roots) reads a packet (claim_id, scope, proposer, evaluator, authorizer, observer, authority_root, policy); each role binding is (identifier, principal) and the observer is the five-component declaration. Run here (code/python/tests/test_three_role_gate.py, 15 tests, 33 subtests, with a fixture of 17 cases): every fixture case yields its recorded verdict and reasons; every RefusalReason is reached by some fixture case; every verdict carries authority_effect None and GateVerdict refuses any other value; a missing field, an empty identifier, an unknown field or policy, a non-string value, and a missing or blank observer component are typed refusals, never a default; two identifiers on one principal give SHARED_PRINCIPAL, including the case (id-A/p1, id-B/p1, id-A/p2) that a count rule misses; a non-string mapping key at the top level, in a role binding or in the observer is a MALFORMED_PACKET refusal and is never coerced to a string; a self_attested_permitted policy gives SELF_ATTESTED, never ADMITTED_FOR_AUTHORIZATION.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 2
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

A shape and separation check on one fixture. It does not evaluate the claim, compute a defect or promote anything, and it is not connected to the Rust evaluator: the observer strings in the fixture are copies of the evaluator's constants, compared as text. No node for WDP chapter 15 exists, so the link to the authority packet is a gap route.

## Source status

Ledger rows L035-C8, L035-C9 and L035-C10: computed. The Rust tests run in this repository under cargo test. The expected verdicts are data in the JSON fixture.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/three_role_gate/lib.rs`

- file: [code/rust/src/three_role_gate/lib.rs](../../../../../../code/rust/src/three_role_gate/lib.rs)
- sha256 (`bytes`): `8dd3e0d9d3cf1c30d20dfd4d86c864c2a400fd5193889dacfa56f38ebc114e2c`
- cited in: node.source, record TFQ-2521
- note: no test is cited for this symbol; its crate is tfqm_three_role_gate
- counts toward the grade: yes

### Rust: `code/rust/src/three_role_gate/tests/gate.rs`

- file: [code/rust/src/three_role_gate/tests/gate.rs](../../../../../../code/rust/src/three_role_gate/tests/gate.rs)
- sha256 (`bytes`): `581bef6bbc2e12a90a351efc62e304793d0b33c32a1c29cf994c1b9099737adc`
- cited in: node.rust, node.source, record TFQ-2521

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `every_fixture_case_matches_its_expected_verdict` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_three_role_gate every_fixture_case_matches_its_expected_verdict` |
| `every_refusal_reason_is_reached_by_some_fixture_case` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_three_role_gate every_refusal_reason_is_reached_by_some_fixture_case` |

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
- cited in: node.source, record TFQ-2521
- counts toward the grade: yes

### Documents and data: `dag/derivations/35_foc035_observer_presheaf/tfq_2521_ops_three_role_gate.md`

- file: [dag/derivations/35_foc035_observer_presheaf/tfq_2521_ops_three_role_gate.md](../../../../../../dag/derivations/35_foc035_observer_presheaf/tfq_2521_ops_three_role_gate.md)
- sha256 (`lf-normalised`): `507588792a397c0ad90abc4e39bf83eb470ac0adaa2d597f122c16f24451d19f`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2521
- counts toward the grade: no

## Routes

Incoming (2):

- `OPS-R-THREE-ROLE-GATE` `COMPUTED`: [OPS-OBSERVER-TUPLE](OPS-OBSERVER-TUPLE.md) (DEFINITION)
- `OPS-R-THREE-ROLE-GATE-2` `GAP_NO_DERIVATION`: [TFQ-0329](TFQ-0329.md) (OPEN)

Outgoing (2):

- `OPS-R-REFUTED-EARLIER-GATE` `COMPUTED`: [OPS-REFUTED-EARLIER-GATE](OPS-REFUTED-EARLIER-GATE.md) (REFUTED)
- `OPS-R-SELF-CERTIFICATION-PACKET` `COMPUTED`: [OPS-SELF-CERTIFICATION-PACKET](OPS-SELF-CERTIFICATION-PACKET.md) (COMPUTATIONALLY_CHECKED)
