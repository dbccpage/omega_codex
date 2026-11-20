# VAR-SMOLIN-FINITE-N-DEPARTURES

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `OPEN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The source states that for N = 1 the dynamics is classical, for N = 2 there is no quantum potential because it is a three-body interaction, and from N = 3 the quantum potential enters; the leading correction is of order N^(-2/d) (eq. 32), giving nonlinear Schrodinger and Hamilton-Jacobi equations (eqs. 57-59) with an energy shift estimated in eqs. 61-62 that depends on a free parameter. These are the testable finite-N claims of the source.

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

Open as a claim about dynamics; its finite part is decidable. Eq. 6 defines the view of i from k for k != i, and eq. 12 writes the triple interaction as a sum over distinct indices; eqs. 8-9 do not say whether the inner index k may equal i or j. Under the eq. 12 reading (k distinct from i and j) the inner sum is empty for N = 2, so V = 0 and the N = 2 sentence holds; under a reading that lets k equal i or j it need not. Eq. 56 writes the N = 3 case explicitly. Both cases are finite: with rational positions V is an exact fraction, so N = 2 and N = 3 should be exact regression fixtures under each reading, with the eq. 56 configurations as the N = 3 fixture. Revised 2026-11-11 after review: an earlier version said the check was blocked on a missing convention.

## Source status

Stated 2026-11-11 from the source; the index convention is read from eqs. 6 and 12 and the ambiguity of eqs. 8-9 is recorded; the PDF extraction garbles the exponents of eqs. 57-62, which must be read from the published version before any check.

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

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2647_var_smolin_finite_n_departures.md`

- file: [dag/derivations/20_continuum_interface/tfq_2647_var_smolin_finite_n_departures.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2647_var_smolin_finite_n_departures.md)
- sha256 (`lf-normalised`): `190efe842f2020dcbab3dbd32b48d6ba4da5c20d27cbf895c2a0ddf00014ae2b`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2647
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:1506.02938`

## Routes

Incoming (1):

- `VAR-R-SMOLIN-FINITE-N-DEPARTURES` `GAP_NO_DERIVATION`: [VAR-SMOLIN-LARGE-N-ADMISSIONS](VAR-SMOLIN-LARGE-N-ADMISSIONS.md) (OPEN)

Outgoing (0):

