# CAW-LEAST-ACTION-ADMISSION-LEDGER

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `OPEN`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The steps that the new Lean and Rust packages for the classical-action construction of Lohmiller and Slotine do not prove are rows in two ledgers, with a CODA layer (null when the step stays finite; CS for a continuum step stated symbolically; CS_Q for a continuum step that would carry the quantum reading) and a mark. Layer CS, open: G-MODEL (a differential ring realizes exp(-x^2/4 sigma^2) with the supplied derivative law), G-MODEL2 (a differential ring realizes the constant-start data 1/(1 + c x t^2) and its phase factor exp(i lambda t x^3/hbar) through their derivative laws; the region 1 + c x t^2 \> 0 and the initial data a(x,0) = 1, phi(x,0) = 0 are not expressed in the ring, as CAW-LEMMA31-CONSTANT-START-LEAN states), and E-PRES (each Rust case is realized by its intended function). Finite and open: E-NOTPORTED (15 of the 27 Python checks are not ported to Rust). No row is paid, and no row has layer CS_Q or Q.

## Grade

Evidence grade **E1** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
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

Open by construction: this node lists what remains to be paid. Paying G-MODEL, G-MODEL2 and E-PRES means exhibiting the realization (a differential ring of functions on a declared region with the stated laws), which is a continuum step at layer CS. The older open nodes of this construction (CAW-KERNEL-RESTRICTED-CLAIM, CAW-KERNEL-PROPAGATOR-EQUIVALENCE, CAW-RELATIVISTIC-EXTENSIONS, CAW-QUANTIZATION-AND-COULOMB) are not repriced here.

## Source status

Ledger rows, not a derivation: dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json, dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2657_caw_least_action_admission_ledger.md`

- file: [dag/derivations/20_continuum_interface/tfq_2657_caw_least_action_admission_ledger.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2657_caw_least_action_admission_ledger.md)
- sha256 (`lf-normalised`): `b8f95a823107d61b159f3a1eeaf2a48ffae663e2eeb343c76b33bb566c0165d2`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2657
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json`

- file: [dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json](../../../../../../dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json)
- sha256 (`lf-normalised`): `6136feb2b6630289b090fb6495fd327b0b0d866582599da61eda38a0c1fe7e0f`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json`

- file: [dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json](../../../../../../dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json)
- sha256 (`lf-normalised`): `5fe8c0d14165f1a3fe5677894047ff98fe00add9863440a497516f6ea893be4a`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-LEAST-ACTION-ADMISSION-LEDGER` `GAP_NO_DERIVATION`: [CAW-LOHMILLER-SLOTINE-2026-SOURCE](CAW-LOHMILLER-SLOTINE-2026-SOURCE.md) (SOURCE_RECORD)

Outgoing (0):

