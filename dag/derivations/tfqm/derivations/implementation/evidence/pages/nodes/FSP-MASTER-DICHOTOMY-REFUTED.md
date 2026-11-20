# FSP-MASTER-DICHOTOMY-REFUTED

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `REFUTED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The claimed dichotomy (each finite quantum system either admits a certified sign-eliminating involution found in polynomial time or is an NP-hard sign obstruction) fails as stated: NP-hardness is a property of input families, the free triangle has no equal-weight involution in its declared basis yet is solved by one-body diagonalization, and zero signed mass need not come from an involution.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 6
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The open research content is FSP-EFFICIENT-SAMPLING-OBLIGATIONS: for a stated model family and input encoding, separate exact finite identities, protected sign-free representations, efficient samplers and worst-case hardness.

## Source status

atlas/archive/papers/core/fsp/theory_of_finite_fsp.jsonl record FSP-DERIV-056 claims PROVED_LEAN; audited status REFUTED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/fsp/lean4/FermionSignAll.lean`

- file: [atlas/archive/papers/core/fsp/lean4/FermionSignAll.lean](../../../../../../atlas/archive/papers/core/fsp/lean4/FermionSignAll.lean)
- sha256 (`bytes`): `d86d833204ee0cefd0486bd5cf9622844712608771854534daa4991d62706866`
- cited in: node.lean, node.source, record TFQ-1220
- replay: `none`
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/fsp/lean4/FermionSignAll.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `package_mechanization_total` | yes | yes | yes | - | `#print axioms package_mechanization_total` |

- counts toward the grade: yes

### Lean: `atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean`

- file: [atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean](../../../../../../atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean)
- sha256 (`bytes`): `85c88263bbce28035a35b9282b747a7e97959c514a66c3c49fa770d5db49f6cd`
- cited in: node.lean, record TFQ-1220
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json) (module `papers.core.fsp.lean4.FrustratedSpectrumObstruction`): recorded sha256 `85c88263bbce28035a35b9282b747a7e97959c514a66c3c49fa770d5db49f6cd` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `disjoint_spectra_obstructs_involution` | yes | yes | yes | none | `#print axioms disjoint_spectra_obstructs_involution` |

- counts toward the grade: yes

### Lean: `atlas/archive/papers/core/fsp/lean4/MeronCharacter.lean`

- file: [atlas/archive/papers/core/fsp/lean4/MeronCharacter.lean](../../../../../../atlas/archive/papers/core/fsp/lean4/MeronCharacter.lean)
- sha256 (`bytes`): `0252c6f943a0bdf6a9975a60cbc041c932c58fe9cf335fa3381f1c987b9e1870`
- cited in: node.lean, record TFQ-1220
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json) (module `papers.core.fsp.lean4.MeronCharacter`): recorded sha256 `0252c6f943a0bdf6a9975a60cbc041c932c58fe9cf335fa3381f1c987b9e1870` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/fsp/lean4/MeronCharacter.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `unequal_three_term_cancellation` | yes | yes | yes | none | `#print axioms unequal_three_term_cancellation` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign.md`

- file: [atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign.md](../../../../../../atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign.md)
- sha256 (`lf-normalised`): `5f5dfaa7a3794d1fee0299865df221b6db1c14ebf6f3925b1729e784a28e3194`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign_claim_ledger.md`

- file: [atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign_claim_ledger.md](../../../../../../atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign_claim_ledger.md)
- sha256 (`lf-normalised`): `f62735060966780e3eba1d7656156f6bb81163ce57e764ed3d2e0e63c75889d5`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/fsp/theory_of_finite_fsp.md`

- file: [atlas/archive/papers/core/fsp/theory_of_finite_fsp.md](../../../../../../atlas/archive/papers/core/fsp/theory_of_finite_fsp.md)
- sha256 (`lf-normalised`): `7945c7b1530510f48a0acc7c484332febe5003b2f99b1e2755f4706d224b330f`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/26_fsp/tfq_1220_fsp_master_dichotomy_refuted.md`

- file: [dag/derivations/26_fsp/tfq_1220_fsp_master_dichotomy_refuted.md](../../../../../../dag/derivations/26_fsp/tfq_1220_fsp_master_dichotomy_refuted.md)
- sha256 (`lf-normalised`): `88fd3b4172d9e2039fc9a2dfd4756030ad359d495c678f0bcbce38ff74c74b21`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1220
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-FSP-MASTER-DICHOTOMY-REFUTED` `DERIVED_PROSE`: [FSP-TROYER-WIESE-REDUCTION](FSP-TROYER-WIESE-REDUCTION.md) (IMPORTED_ASSUMPTION), [FSP-HUBBARD-PROTECTED-REPRESENTATIONS](FSP-HUBBARD-PROTECTED-REPRESENTATIONS.md) (CONDITIONAL), [FSP-LATTICE-ANOMALY-INFLOW](FSP-LATTICE-ANOMALY-INFLOW.md) (OPEN), [FSP-IMAGINARY-MU-REAL-DET](FSP-IMAGINARY-MU-REAL-DET.md) (IMPORTED_ASSUMPTION), [FSP-WITTEN-INDEX-INVARIANCE](FSP-WITTEN-INDEX-INVARIANCE.md) (IMPORTED_ASSUMPTION), [FSP-COBORDISM-INTRINSIC-SIGN](FSP-COBORDISM-INTRINSIC-SIGN.md) (OPEN), [FSP-DIRAC-KAHLER-SPINFOAM-CLAIM](FSP-DIRAC-KAHLER-SPINFOAM-CLAIM.md) (OPEN), [FSP-HINGE-LINEON-SIGN-CLAIM](FSP-HINGE-LINEON-SIGN-CLAIM.md) (COMPUTATIONALLY_CHECKED), [FSP-FREE-TRIANGLE-REPRESENTATION](FSP-FREE-TRIANGLE-REPRESENTATION.md) (COMPUTATIONALLY_CHECKED), [FSP-INVOLUTION-PAIR-CANCELLATION](FSP-INVOLUTION-PAIR-CANCELLATION.md) (PROVED_LEAN)

Outgoing (0):

