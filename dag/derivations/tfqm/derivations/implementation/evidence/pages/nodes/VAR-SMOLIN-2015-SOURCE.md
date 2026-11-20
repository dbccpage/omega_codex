# VAR-SMOLIN-2015-SOURCE

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `SOURCE_RECORD`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Smolin, "Quantum mechanics and the principle of maximal variety" (arXiv:1506.02938 v1, June 2015; doi:10.1007/s10701-016-9994-x), takes an ensemble of N identical systems with configurations x_k in R^d; defines the view of i from k, V_i^k = (x_i - x_k) / D(i,k)^2 with an infrared cutoff R (eqs. 6-7), the distinctiveness I_ij (eq. 8) and the variety V (eq. 9); posits the potential energy U_V = -(hbar^2/8m) V (eq. 10); and states that in the limit N -\> infinity the variety becomes (hbar^2/8m) times the integral of rho (grad rho / rho)^2 plus O(N^(-2/d)) (eq. 31), whose variation is Bohm's quantum potential (eq. 52), so that with Psi = sqrt(rho) exp(iS/hbar) the Hamilton-Jacobi and continuity equations are the real and imaginary parts of the Schrodinger equation (eqs. 50-54). It predicts nonlinear corrections at finite N (eqs. 32, 57-62) and a test with systems that have no natural copies. This node records the paper as published.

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

Record only. The VAR-* claim nodes state what holds exactly, what each continuum step costs, and what is assumed.

## Source status

Read 2026-11-11 from the arXiv abstract page and full text of 1506.02938 v1 (text extraction; exponents in eqs. 30, 32, 57-62 to be checked against the published version).

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md`

- file: [dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md)
- sha256 (`lf-normalised`): `85dada81aab295fc6f2a846a96a54ad607ac4748dd2dc3fcd9fdafa8013ce723`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2643
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:1506.02938`

## Routes

Incoming (1):

- `VAR-R-SMOLIN-2015-SOURCE` `RECORD_PARENT`: [TFQ-0085](TFQ-0085.md) (OPEN)

Outgoing (4):

- `VAR-R-FISHER-VARIATION-IS-BOHM-POTENTIAL` `COMPUTED`: [VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL](VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL.md) (COMPUTATIONALLY_CHECKED)
- `VAR-R-SMOLIN-BORN-BY-IDENTIFICATION` `CONDITIONAL_ON_IMPORT`: [VAR-SMOLIN-BORN-BY-IDENTIFICATION](VAR-SMOLIN-BORN-BY-IDENTIFICATION.md) (IMPORTED_ASSUMPTION)
- `VAR-R-SMOLIN-FINITE-VARIETY-READINGS-RUST` `COMPUTED`: [VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST](VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST.md) (COMPUTATIONALLY_CHECKED)
- `VAR-R-SMOLIN-LARGE-N-ADMISSIONS` `GAP_NO_DERIVATION`: [VAR-SMOLIN-LARGE-N-ADMISSIONS](VAR-SMOLIN-LARGE-N-ADMISSIONS.md) (OPEN)
