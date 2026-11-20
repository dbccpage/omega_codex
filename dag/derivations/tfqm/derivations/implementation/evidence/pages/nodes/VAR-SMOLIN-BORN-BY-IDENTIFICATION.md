# VAR-SMOLIN-BORN-BY-IDENTIFICATION

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `IMPORTED_ASSUMPTION`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The ensemble density rho is identified as the probability density of configurations in the limit N -\> infinity (eq. 22) and the wave is defined as Psi = sqrt(rho) exp(iS/hbar) (eq. 53), so |Psi|^2 = rho holds by construction; the Born rule is not derived. The convergence of a single subsystem's density to rho (eq. 55) is stated as not shown.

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

- rho identified with |Psi|^2 (assumption)

## Bottleneck

Imported by the source. In the classical-action paper the rule is a postulate (CAW-BORN-RULE-RETAINED), and in this repository the route to the Born form is conditional (FQ-GAP-BORN-UNIQUENESS-GLEASON). In all three the Born weights are an input, not an output of the primitives.

## Source status

Read from the source; the reading that the Born rule is built into the definition of Psi is Derived here.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md`

- file: [dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md)
- sha256 (`lf-normalised`): `85dada81aab295fc6f2a846a96a54ad607ac4748dd2dc3fcd9fdafa8013ce723`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2646_var_smolin_born_by_identification.md`

- file: [dag/derivations/20_continuum_interface/tfq_2646_var_smolin_born_by_identification.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2646_var_smolin_born_by_identification.md)
- sha256 (`lf-normalised`): `41014f937c06848ac286eba23adea5bbf3f2ccf0a189422d133d39fefe6bdb3c`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2646
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:1506.02938`

## Routes

Incoming (1):

- `VAR-R-SMOLIN-BORN-BY-IDENTIFICATION` `CONDITIONAL_ON_IMPORT`: [VAR-SMOLIN-2015-SOURCE](VAR-SMOLIN-2015-SOURCE.md) (SOURCE_RECORD)

Outgoing (0):

