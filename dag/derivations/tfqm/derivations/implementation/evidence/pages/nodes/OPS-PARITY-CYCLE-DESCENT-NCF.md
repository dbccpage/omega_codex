# OPS-PARITY-CYCLE-DESCENT-NCF

Stage: [OBSERVER_PRESHEAF](../stages/OBSERVER_PRESHEAF.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For n = 3, 4, 5 and every one of the 2^n parity-target vectors t on the n-cycle of binary measurements (contexts {m_i, m_(i+1 mod n)}, each distribution uniform on the two pairs with x_i xor x_(i+1) = t_i), let h be the exclusive or of the t_i. Then |G| is 2 if h = 0 and 0 if h = 1; the arc cover {m_0, ..., m_(n-2)}, {m_1, ..., m_(n-1)} has exactly 2 matching families, both with one gluing if h = 0 and both without a gluing if h = 1; and NCF is 1 if h = 0 and 0 if h = 1. That is 8 + 16 + 32 = 56 cases.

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

Finite cases n = 3, 4, 5 only. The two clauses proved in Lean for every n are in node OPS-PARITY-HOLONOMY-LEAN; the arc-cover and NCF clauses for general n are not claimed.

## Source status

Ledger row L035-B11, the clauses that stay computed: the Rust test parity_cycles_holonomy_decides_descent_and_strong_contextuality is not run here. The 56 cases are recomputed by dag/derivations/35_foc035_observer_presheaf/checks/foc035_observer_presheaf.py.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/parity.rs`

- file: [code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/parity.rs](../../../../../../code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/parity.rs)
- sha256 (`bytes`): `51bd38a86f24355178081a7df7c437c9481b1c4ca5fcb7d0033fb04a91912957`
- cited in: node.rust, record TFQ-2511

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ParityCycle` (rust_symbol) | yes | yes | yes | - | - |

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

### Documents and data: `dag/derivations/35_foc035_observer_presheaf/tfq_2511_ops_parity_cycle_descent_ncf.md`

- file: [dag/derivations/35_foc035_observer_presheaf/tfq_2511_ops_parity_cycle_descent_ncf.md](../../../../../../dag/derivations/35_foc035_observer_presheaf/tfq_2511_ops_parity_cycle_descent_ncf.md)
- sha256 (`lf-normalised`): `03d6cd7d09353d97d3456fa620680b244e69b7ec9a699e80026614582ac314cf`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2511
- counts toward the grade: no

## Routes

Incoming (1):

- `OPS-R-PARITY-CYCLE-DESCENT-NCF` `COMPUTED`: [OPS-PARITY-HOLONOMY-LEAN](OPS-PARITY-HOLONOMY-LEAN.md) (PROVED_LEAN), [OPS-MAXIMAL-COVER-DESCENT](OPS-MAXIMAL-COVER-DESCENT.md) (PROVED_PROSE)

Outgoing (1):

- `OPS-R-Z2-WITNESS-FALSE-NEGATIVES` `GAP_NO_DERIVATION`: [OPS-Z2-WITNESS-FALSE-NEGATIVES](OPS-Z2-WITNESS-FALSE-NEGATIVES.md) (IMPORTED_ASSUMPTION)
