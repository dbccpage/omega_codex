# CAW-COLLAPSE-AS-DENSITY-UPDATE

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `IMPORTED_ASSUMPTION`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Lemma 3.3 replaces the classical density by a delta distribution at the recorded value y_k and reads the resulting wave as the eigenwave of the measured operator. The replacement is assumed, not obtained from the Hamilton-Jacobi or continuity equations; it restates the projection rule in density language.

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

- density update to a delta at the record (assumption)

## Bottleneck

No dynamics in the source produces the update; the source itself calls the classically-based reading one of two readings with the same predictions.

## Source status

Read against Lemma 3.3 and the paragraph before it (pp. 6-7) on 2026-11-11.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2630_caw_collapse_as_density_update.md`

- file: [dag/derivations/20_continuum_interface/tfq_2630_caw_collapse_as_density_update.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2630_caw_collapse_as_density_update.md)
- sha256 (`lf-normalised`): `3e89c400cac9d1e5784bf03328747207e38f382b572fbcf3ac1905f86164d1c4`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2630
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-COLLAPSE-AS-DENSITY-UPDATE` `CONDITIONAL_ON_IMPORT`: [CAW-LOHMILLER-SLOTINE-2026-SOURCE](CAW-LOHMILLER-SLOTINE-2026-SOURCE.md) (SOURCE_RECORD)

Outgoing (0):

