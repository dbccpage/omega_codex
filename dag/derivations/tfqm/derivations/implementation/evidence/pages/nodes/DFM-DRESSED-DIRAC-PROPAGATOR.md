# DFM-DRESSED-DIRAC-PROPAGATOR

Stage: [DRESSING_FIELD](../stages/DRESSING_FIELD.md). Status: `DEFINITION`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> gamma^mu in M_4(Q(i)) satisfy {gamma^mu, gamma^nu} = 2 eta^{mu nu} I_4 with eta = diag(1,-1,-1,-1); S_F(p) = (pslash - m)^{-1} = (pslash + m)/(p^2 - m^2) for p^2 != m^2; a vertex field is dressed by psi^(T)_v = u_T(v)^{-1} psi_v.

## Grade

Evidence grade **E1** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite a Lean, Rust or Python symbol that exists in an in-repo file

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Keep the gamma family admission and the non-singularity condition p^2 != m^2 explicit.

## Source status

dag/derivations/24_dressing_field/ravera_dfm_dossier.md record DFM-P3.4-DEF claims DEFINITION; audited status DEFINITION

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `dag/derivations/24_dressing_field/ravera_dfm_dossier.md`

- file: [dag/derivations/24_dressing_field/ravera_dfm_dossier.md](../../../../../../dag/derivations/24_dressing_field/ravera_dfm_dossier.md)
- sha256 (`lf-normalised`): `ac8f5800627f3354d9d3c4f3e4f9bcfcb446516459a51f7bbbccba8ad4930496`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/tfq_1111_dfm_dressed_dirac_propagator.md`

- file: [dag/derivations/24_dressing_field/tfq_1111_dfm_dressed_dirac_propagator.md](../../../../../../dag/derivations/24_dressing_field/tfq_1111_dfm_dressed_dirac_propagator.md)
- sha256 (`lf-normalised`): `9b853f4bbac115f242035fa2d5c19fece4fa7a40d8864a3b39e3c36a052ba9c5`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1111
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-DFM-DRESSED-DIRAC-PROPAGATOR` `DERIVED_PROSE`: [DFM-GENERAL-GRAPH-DRESSING](DFM-GENERAL-GRAPH-DRESSING.md) (PROVED_LEAN)

Outgoing (2):

- `APP-R-DFM-CLIFFORD-WARD-TAKAHASHI` `DERIVED_PROSE`: [DFM-CLIFFORD-WARD-TAKAHASHI](DFM-CLIFFORD-WARD-TAKAHASHI.md) (PROVED_PROSE)
- `APP-R-DFM-DRESSED-CORRELATOR-DIAMOND` `COMPUTED`: [DFM-DRESSED-CORRELATOR-DIAMOND](DFM-DRESSED-CORRELATOR-DIAMOND.md) (COMPUTATIONALLY_CHECKED)
