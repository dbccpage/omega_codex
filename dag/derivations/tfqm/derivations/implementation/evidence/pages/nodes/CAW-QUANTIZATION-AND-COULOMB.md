# CAW-QUANTIZATION-AND-COULOMB

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `OPEN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Open: check whether Lemma 3.4 (periodic-branch quantization) alone yields the oscillator spectrum hbar omega (k + N/2) and the hydrogen spectrum. In the source the oscillator eigenfunctions come from the Taylor expansion of Feynman's Gaussian kernel and the hydrogen case from the Duru-Kleinert time reparametrization with Kustaanheimo-Stiefel quaternion coordinates; both are imported exact results for quadratic actions. A planning review found that the rule of Lemma 3.4 as applied on p. 13 (omega = G/(hbar k)) with the fixed-energy relation E = -2 M omega^2 gives a level four times deeper than the hydrogen ground level at k = 1, and that p. 14 uses omega = G/(2 hbar k), a factor 2 apart; these findings are not yet rechecked here.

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

- Feynman Gaussian kernel expansion (assumption)
- Duru-Kleinert transformation (assumption)

## Bottleneck

Imported structure: Feynman Gaussian kernel expansion; Duru-Kleinert transformation.

## Source status

Read against Lemma 3.4 and Examples 3.9-3.10 on 2026-11-11; no check run.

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

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2634_caw_quantization_and_coulomb.md`

- file: [dag/derivations/20_continuum_interface/tfq_2634_caw_quantization_and_coulomb.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2634_caw_quantization_and_coulomb.md)
- sha256 (`lf-normalised`): `2633f89b054ae1eb80554dbc25b848badaee8e75f1824bae468b3cce07ae19cd`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2634
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-QUANTIZATION-AND-COULOMB` `GAP_NO_DERIVATION`: [CAW-LOHMILLER-SLOTINE-2026-SOURCE](CAW-LOHMILLER-SLOTINE-2026-SOURCE.md) (SOURCE_RECORD)

Outgoing (0):

