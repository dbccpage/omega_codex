# OPS-NOISY-PR-NCF

Stage: [OBSERVER_PRESHEAF](../stages/OBSERVER_PRESHEAF.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the Bell scenario let the noisy PR box be e_lam = (1 - lam) PR + lam U, where U puts 1/4 on every local outcome pair. The exact noncontextual fraction is 1/2 at lam = 1/4 and 1 at lam = 1/2, which is 2 lam at both points. The l1 defect to conv(A) is positive at lam = 1/4 and 0 at lam = 1/2, and the global support has 16 elements at both points. The closed form 2 lam for every lam below 1/2 is not claimed.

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

Tested points only. The Rust receipt replay clause of the ledger row is in node OPS-RUST-RECEIPTS-AND-LIMITS.

## Source status

Ledger row L035-B5: computed by the Rust tests noisy_pr_box_has_exact_noncontextual_fraction_two_lambda and tampered_receipts_are_rejected_by_replay, which are not run here. This node is COMPUTATIONALLY_CHECKED on the strength of dag/derivations/35_foc035_observer_presheaf/checks/foc035_observer_presheaf.py, which restates the box, solves each linear programme exactly and re-verifies the answer with an explicit primal and dual certificate; it does not run the Rust code.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/model.rs`

- file: [code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/model.rs](../../../../../../code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/model.rs)
- sha256 (`bytes`): `d5ab65612bffe0b953c892fd628588f17fb4dfba209eae4735c55c1219f37d7b`
- cited in: node.rust, record TFQ-2505

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `noncontextual_fraction` (rust_symbol) | yes | yes | yes | - | - |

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

### Documents and data: `dag/derivations/35_foc035_observer_presheaf/tfq_2505_ops_noisy_pr_ncf.md`

- file: [dag/derivations/35_foc035_observer_presheaf/tfq_2505_ops_noisy_pr_ncf.md](../../../../../../dag/derivations/35_foc035_observer_presheaf/tfq_2505_ops_noisy_pr_ncf.md)
- sha256 (`lf-normalised`): `4e9cf37250bb3c34c6b5587dbbd4f6aefbea52240359d323db6744e7247102ca`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2505
- counts toward the grade: no

## Routes

Incoming (1):

- `OPS-R-NOISY-PR-NCF` `COMPUTED`: [OPS-NCF-LHV-EQUIVALENCE](OPS-NCF-LHV-EQUIVALENCE.md) (PROVED_PROSE)

Outgoing (1):

- `OPS-R-RUST-RECEIPTS-AND-LIMITS` `RECORD_PARENT`: [OPS-RUST-RECEIPTS-AND-LIMITS](OPS-RUST-RECEIPTS-AND-LIMITS.md) (CONDITIONAL)
