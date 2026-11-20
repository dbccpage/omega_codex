# OPS-VOROBEV-PATH-INSTANCE

Stage: [OBSERVER_PRESHEAF](../stages/OBSERVER_PRESHEAF.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the path cover {0,1}, {1,2}, {2,3} of four binary measurements, with parity targets 0, 1, 1, the product formula of node OPS-VOROBEV-THEOREM (join-tree edges ({0,1},{1,2}) and ({1,2},{2,3})) gives a probability distribution on the 16 assignments whose three marginals equal the three given tables exactly, and NCF is 1. The GYO reduction empties the three-context path and the two-context path and does not empty the Bell 4-cycle or a triangle. This is one instance of the cited theorem, not a check of it.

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

One path cover. The Rust join-tree code and its refusal of the 4-cycle (NotAcyclic) are not run here. The theorem itself is node OPS-VOROBEV-THEOREM.

## Source status

Ledger row L035-B13, the computed part: the Rust test vorobev_product_formula_glues_acyclic_covers_and_refuses_cycles is not run here. The instance is recomputed by dag/derivations/35_foc035_observer_presheaf/checks/foc035_observer_presheaf.py.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/model.rs`

- file: [code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/model.rs](../../../../../../code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/model.rs)
- sha256 (`bytes`): `d5ab65612bffe0b953c892fd628588f17fb4dfba209eae4735c55c1219f37d7b`
- cited in: node.rust, record TFQ-2515

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `acyclic_global_section` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Python: `dag/derivations/35_foc035_observer_presheaf/checks/foc035_observer_presheaf.py`

- file: [dag/derivations/35_foc035_observer_presheaf/checks/foc035_observer_presheaf.py](../../../../../../dag/derivations/35_foc035_observer_presheaf/checks/foc035_observer_presheaf.py)
- sha256 (`bytes`): `ef8428b80495216611d01f8e696895c8ba68863e160e694ea6c75bcf94c4b3cb`
- cited in: node.source
- counts toward the grade: yes

### Python: `dag/derivations/implementation/tests/test_foc035_observer_presheaf.py`

- file: [dag/derivations/implementation/tests/test_foc035_observer_presheaf.py](../../../../../../dag/derivations/implementation/tests/test_foc035_observer_presheaf.py)
- sha256 (`bytes`): `9f06a6398d26543378b1b0ebd405659ff82a78deb9397f31010eaf231e06cd6a`
- cited in: node.source
- check: `python -m pytest dag/derivations/implementation/tests/test_foc035_observer_presheaf.py`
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

### Documents and data: `dag/derivations/35_foc035_observer_presheaf/tfq_2515_ops_vorobev_path_instance.md`

- file: [dag/derivations/35_foc035_observer_presheaf/tfq_2515_ops_vorobev_path_instance.md](../../../../../../dag/derivations/35_foc035_observer_presheaf/tfq_2515_ops_vorobev_path_instance.md)
- sha256 (`lf-normalised`): `e8730978ad1daa393309021184a145e833f45d61e4a115b6016e10eda8a09e89`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2515
- counts toward the grade: no

## Routes

Incoming (1):

- `OPS-R-VOROBEV-PATH-INSTANCE` `COMPUTED`: [OPS-VOROBEV-THEOREM](OPS-VOROBEV-THEOREM.md) (IMPORTED_ASSUMPTION)

Outgoing (0):

