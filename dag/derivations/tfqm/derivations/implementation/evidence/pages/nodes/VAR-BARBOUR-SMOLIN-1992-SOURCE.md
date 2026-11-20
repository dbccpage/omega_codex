# VAR-BARBOUR-SMOLIN-1992-SOURCE

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `SOURCE_RECORD`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Barbour and Smolin, "Extremal variety as the foundation of a cosmological quantum theory" (arXiv:hep-th/9203041, March 1992), take N elements with no coordinates, each with a view of the others; define the variety of a system as V = sum over pairs i != j of a difference D_ij between the views of i and j (eq. 1); and define dynamical systems by setting the action equal to the variety and taking states where V is, at least locally, maximal at fixed N. Models: connected graphs on N points (Sec. 4, V' = sum_i 1/R_i, eq. 5), N particles on a ring of P lattice sites (Sec. 5.1, eq. 6), a ring of P black or white sites (Sec. 5.2, V'' = 1 / sum K_ij, eq. 7), and N points in the plane (Sec. 5.3). Section 6.2 proposes continuum actions S = integral dt (T + V) (eq. 11) and S = integral dt sqrt(T') sqrt(V) (eq. 12) and conjectures non-local hidden-variable models of quantum mechanics. This node records the paper as published.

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

None recorded.

## Bottleneck

Record only. The VAR-* claim nodes state what is finite in the paper, what is shown, and what each continuum step costs.

## Source status

Read 2026-11-11 from the arXiv abstract page and full text of hep-th/9203041 v1; recorded without adopting its premises.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2639_variety_barbour_smolin_1992.md`

- file: [dag/derivations/20_continuum_interface/tfq_2639_variety_barbour_smolin_1992.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2639_variety_barbour_smolin_1992.md)
- sha256 (`lf-normalised`): `766a9dacd3ed0f3fdd40a50cfc15d960b374fabde544bf615de07f32d5436c9b`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2639
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:hep-th/9203041`

## Routes

Incoming (1):

- `VAR-R-BARBOUR-SMOLIN-1992-SOURCE` `RECORD_PARENT`: [TFQ-0085](TFQ-0085.md) (OPEN)

Outgoing (2):

- `VAR-R-ACTION-EQUALS-VARIETY` `CONDITIONAL_ON_IMPORT`: [VAR-ACTION-EQUALS-VARIETY](VAR-ACTION-EQUALS-VARIETY.md) (IMPORTED_ASSUMPTION)
- `VAR-R-GRAPH-LEIBNIZ-IFF-ASYMMETRIC` `COMPUTED`: [VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC](VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC.md) (COMPUTATIONALLY_CHECKED)
