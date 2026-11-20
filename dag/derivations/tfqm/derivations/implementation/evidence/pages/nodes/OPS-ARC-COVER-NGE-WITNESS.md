# OPS-ARC-COVER-NGE-WITNESS

Stage: [OBSERVER_PRESHEAF](../stages/OBSERVER_PRESHEAF.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Existence witness. On the Bell scenario let e = (1/2)(delta_g1 + delta_g2) with g1 = (a, a', b, b') = (0,0,0,0) and g2 = (1,0,0,1). Then NCF(e) = 1 and G(e) has 2 elements. Over the arc cover {a, a', b}, {a', b, b'}, which omits the context {a, b'}, there are 4 matching families; 2 of them have exactly one gluing in S(M) and 2 have none. So a noncontextual model can have matching families without a global extension on a cover that omits a context.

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

An existence claim with one witness. The Rust classifier outcome names (Unique, NoGlobalExtension) are read as: exactly one gluing, no gluing. Not run here for the Rust code.

## Source status

Ledger row L035-B7: computed by the Rust test a_noncontextual_model_can_still_fail_descent_on_an_arc_cover, not run here. The counts are recomputed by dag/derivations/35_foc035_observer_presheaf/checks/foc035_observer_presheaf.py by enumerating the families and the gluings.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/descent.rs`

- file: [code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/descent.rs](../../../../../../code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/descent.rs)
- sha256 (`bytes`): `2f0c8f5be365fe4886f2e1fab3d2ded4e1760ca708e749e3c75793edbc94ff2a`
- cited in: node.rust, record TFQ-2507

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `summarize_descent` (rust_symbol) | yes | yes | yes | - | - |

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

### Documents and data: `dag/derivations/35_foc035_observer_presheaf/tfq_2507_ops_arc_cover_nge_witness.md`

- file: [dag/derivations/35_foc035_observer_presheaf/tfq_2507_ops_arc_cover_nge_witness.md](../../../../../../dag/derivations/35_foc035_observer_presheaf/tfq_2507_ops_arc_cover_nge_witness.md)
- sha256 (`lf-normalised`): `ff80491e0524a6c8344b8c9d0ccb31152e8d3b9294682533e7d327ecfca5c7e8`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2507
- counts toward the grade: no

## Routes

Incoming (1):

- `OPS-R-ARC-COVER-NGE-WITNESS` `COMPUTED`: [OPS-MAXIMAL-COVER-DESCENT](OPS-MAXIMAL-COVER-DESCENT.md) (PROVED_PROSE)

Outgoing (1):

- `OPS-R-NGE-NOT-CONTEXTUALITY` `DERIVED_PROSE`: [OPS-NGE-NOT-CONTEXTUALITY](OPS-NGE-NOT-CONTEXTUALITY.md) (PROVED_PROSE)
