# VAR-ACTION-EQUALS-VARIETY

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `IMPORTED_ASSUMPTION`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Barbour and Smolin posit that the action of the system is its variety and that the state is one at which V is, at least locally, maximal at fixed N (abstract; Sec. 3). On a finite set of states a maximum always exists, so the principle needs no derivative, no stationarity condition and no limit; what it needs is the choice of V. The paper gives several inequivalent varieties (eqs. 1, 5, 6, 7) and no rule that selects one. In this repository the action is also supplied: the finite path sums TFQ-0239, TFQ-0242, TFQ-0243 take a declared discrete Lagrangian as input, and the finite cost Phi_1 is a minimum of a convex function, not a stationary point. Neither system derives the action from its primitives.

## Grade

Evidence grade **E0** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 0
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite at least one in-repo file that bears on the statement

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- variety as the action (assumption)

## Bottleneck

The choice of variety is an input. A derivation would have to fix D_ij (or K_ij) from declared primitives and show that the resulting extremum is unique up to the symmetry of the problem; neither the source nor this repository does this.

## Source status

Quoted principle of the source; the comparison with TFQ-0239, TFQ-0242, TFQ-0243 is Derived here from those source records.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `dag/derivations/11_finite_qm_dynamics/tfq_0243_finite_feynman_history_shadow.md`

- file: [dag/derivations/11_finite_qm_dynamics/tfq_0243_finite_feynman_history_shadow.md](../../../../../../dag/derivations/11_finite_qm_dynamics/tfq_0243_finite_feynman_history_shadow.md)
- sha256 (`lf-normalised`): `0a82ba4ebdde126c7de195297f2c1d1a8807046727328117faa28c1a3ac5a807`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2639_variety_barbour_smolin_1992.md`

- file: [dag/derivations/20_continuum_interface/tfq_2639_variety_barbour_smolin_1992.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2639_variety_barbour_smolin_1992.md)
- sha256 (`lf-normalised`): `766a9dacd3ed0f3fdd40a50cfc15d960b374fabde544bf615de07f32d5436c9b`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2641_var_action_equals_variety.md`

- file: [dag/derivations/20_continuum_interface/tfq_2641_var_action_equals_variety.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2641_var_action_equals_variety.md)
- sha256 (`lf-normalised`): `b828078effe143f1db6c99f4a1d158cd763b41326e6706911684bf9a5701f46d`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2641
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:hep-th/9203041`

## Routes

Incoming (1):

- `VAR-R-ACTION-EQUALS-VARIETY` `CONDITIONAL_ON_IMPORT`: [VAR-BARBOUR-SMOLIN-1992-SOURCE](VAR-BARBOUR-SMOLIN-1992-SOURCE.md) (SOURCE_RECORD)

Outgoing (1):

- `VAR-R-BS-CONTINUUM-AND-QUANTUM-CONJECTURES` `GAP_NO_DERIVATION`: [VAR-BS-CONTINUUM-AND-QUANTUM-CONJECTURES](VAR-BS-CONTINUUM-AND-QUANTUM-CONJECTURES.md) (OPEN)
