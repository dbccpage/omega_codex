# OPS-UNDERDETERMINATION

Stage: [OBSERVER_PRESHEAF](../stages/OBSERVER_PRESHEAF.md). Status: `PROVED_PROSE`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Lemma A2. Let O' leave one of K, Adm, norm, Term undeclared, and require that an evaluation's receipt for a claim agree across every admissible completion of the undeclared component. Then no evaluation of O' meets that requirement: for each of the four components there are two admissible completions, agreeing elsewhere, whose receipts for one claim differ. Witnesses on the PR box (Bell scenario, parity targets 0, 0, 0, 1): K, the Bell cover gives defect 2 and the acyclic sub-cover {ab, ab'} gives defect 0; Adm, the noncontextual polytope gives 2 and the no-signalling polytope gives 0, because the PR box is no-signalling; norm, the l1 norm gives 2 and twice the l1 norm gives 4; Term, with defect 2 and empty global support the rule of the note gives OpenObstruction and the rule "defect below 3 gives ExactRepair" gives ExactRepair. The lemma does not say that no function from claims to receipts exists; any one completion defines a function. The layer has no row, because Definition A1 fixes it to diagnostic.

## Grade

Evidence grade **E1** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite a Lean, Rust or Python symbol that exists in an in-repo file

## Flags

- `proved_prose_no_in_repo_document`: no in-repo non-generated document among the counted sources. PROVED_PROSE with no in-repo source document cited.

## Imported structure

None recorded.

## Bottleneck

The norm and Term rows are arithmetic on the defect 2, not receipts of a configurable evaluator: the Rust evaluator implements one norm and one terminal rule. The second receipt of the Adm row is proved, not computed by the Rust code. Not formalised in Lean.

## Source status

Ledger row L035-A2: computed (K row; first receipt of the Adm row) + proved (second receipt of the Adm row) + derived by hand (norm and Term rows). The Rust receipts are not run here; the defects 2 and 0 are recomputed by the independent check.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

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

### Documents and data: `dag/derivations/35_foc035_observer_presheaf/tfq_2517_ops_underdetermination.md`

- file: [dag/derivations/35_foc035_observer_presheaf/tfq_2517_ops_underdetermination.md](../../../../../../dag/derivations/35_foc035_observer_presheaf/tfq_2517_ops_underdetermination.md)
- sha256 (`lf-normalised`): `877fc023c9bc05d94e0afbe27d76221b99f99c7a4099e57b983736c26cb93404`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2517
- counts toward the grade: no

## Routes

Incoming (1):

- `OPS-R-UNDERDETERMINATION` `DERIVED_PROSE`: [OPS-OBSERVER-TUPLE](OPS-OBSERVER-TUPLE.md) (DEFINITION), [OPS-STRONG-CONTEXTUALITY-NCF-ZERO](OPS-STRONG-CONTEXTUALITY-NCF-ZERO.md) (PROVED_PROSE)

Outgoing (0):

