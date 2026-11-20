# OPS-REFUTED-EARLIER-GATE

Stage: [OBSERVER_PRESHEAF](../stages/OBSERVER_PRESHEAF.md). Status: `REFUTED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Two earlier designs of the Python gate failed. (N1) The count rule "the number of principals is below the number of identifiers" missed the case evaluator_also_proposer (identical bindings) and the case (id-A/p1, id-B/p1, id-A/p2), where two identifiers share a principal and a third principal exists; for both, the principals and the identifiers are 2 in number, so the rule does not fire. It was replaced by a pairwise check. (N8) A non-string key in a packet mapping reached the string join in _reject_unknown and escaped evaluate_mapping as a TypeError; it became a MALFORMED_PACKET refusal at every level. The gate is now a Rust port that reads JSON, whose object keys are always strings, so N8 cannot arise there; a non-string value is a MALFORMED_PACKET refusal at every level. The counts are recomputed by the independent check; the earlier code is not in this repository.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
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

Records two superseded designs. The current gate is node OPS-THREE-ROLE-GATE.

## Source status

Ledger rows L035-N1 and L035-N8: refuted (the note's own earlier design and code). The failing run before the fix (2 failures) is recorded in the source repository and is not reproducible here.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/three_role_gate/tests/gate.rs`

- file: [code/rust/src/three_role_gate/tests/gate.rs](../../../../../../code/rust/src/three_role_gate/tests/gate.rs)
- sha256 (`bytes`): `581bef6bbc2e12a90a351efc62e304793d0b33c32a1c29cf994c1b9099737adc`
- cited in: node.rust, node.source
- check: `cd code/rust && cargo test -p tfqm_three_role_gate separation_failures_are_computed_on_identifiers_and_principals`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `separation_failures_are_computed_on_identifiers_and_principals` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_three_role_gate separation_failures_are_computed_on_identifiers_and_principals` |

- counts toward the grade: yes

### Python: `dag/derivations/35_foc035_observer_presheaf/checks/foc035_observer_presheaf.py`

- file: [dag/derivations/35_foc035_observer_presheaf/checks/foc035_observer_presheaf.py](../../../../../../dag/derivations/35_foc035_observer_presheaf/checks/foc035_observer_presheaf.py)
- sha256 (`bytes`): `ef8428b80495216611d01f8e696895c8ba68863e160e694ea6c75bcf94c4b3cb`
- cited in: node.source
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

### Documents and data: `dag/derivations/35_foc035_observer_presheaf/tfq_2530_ops_refuted_earlier_gate.md`

- file: [dag/derivations/35_foc035_observer_presheaf/tfq_2530_ops_refuted_earlier_gate.md](../../../../../../dag/derivations/35_foc035_observer_presheaf/tfq_2530_ops_refuted_earlier_gate.md)
- sha256 (`lf-normalised`): `6c5eb6d06e014b9e1732c3b936b76f0bf592f9d0f04d41429af7c683461f8425`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2530
- counts toward the grade: no

## Routes

Incoming (1):

- `OPS-R-REFUTED-EARLIER-GATE` `COMPUTED`: [OPS-THREE-ROLE-GATE](OPS-THREE-ROLE-GATE.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):

