# VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> In one, two and three dimensions: (1) the Euler-Lagrange derivative with respect to rho of (hbar^2/8m) (grad rho)^2 / rho is Q = -(hbar^2/2m) Lap sqrt(rho) / sqrt(rho), so the coefficients 1/8 of Smolin eq. 31 and 1/2 of eq. 52 agree; (2) with a = sqrt(rho), the Schrodinger residual of a exp(iS/hbar), divided by the phase, is -a times the Hamilton-Jacobi residual with Q added plus (i hbar / 2a) times the continuity residual, so the wave is exact when both equations hold with Q; (3) without Q the residual is -Q a. Item (3) is the same term as CAW-SCHRODINGER-RESIDUAL-IDENTITY: the classical-action construction of Lohmiller and Slotine omits exactly the term that the large-N variety supplies. The two papers meet at one identity: one sets Q to zero by assuming Lap sqrt(rho) = 0, the other produces Q from a limit of a finite sum.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 4
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Checks the continuum identities only; it says nothing about whether the finite variety of eq. 9 tends to the Fisher term. That limit is VAR-SMOLIN-LARGE-N-ADMISSIONS. The items are in Lean in part, in a ring with derivations where rho = a*a has an inverse (so rho has no zeros), with the Euler-Lagrange expression written out by hand: item (1) as the ring identity fisherEL = -4 k Lap(a) ai in one, two and three dimensions (VAR-FISHER-EL-IS-Q-LEAN; the agreement of the coefficients 1/8 and 1/2 is arithmetic outside Lean); item (2) only as the implication that the wave is exact when both equations hold with Q, and item (3) as the residual -2 fisherEL (a E) under the classical equations, both in one and three dimensions only (VAR-WAVE-EXACT-WITH-Q-LEAN). A Rust test file (code/rust/src/variety_fisher/tests/fisher_q_identities.rs) checks items (1) to (3) exactly, as polynomial identities, on 216 listed polynomial instances in one, two and three dimensions (plus stationary ones), with controls that must fail; these are instances, not a proof for all functions, and the expected sides are written from the same formulas as the SymPy check, so the Rust test is a second implementation, not an independent derivation.

## Source status

Exact SymPy for arbitrary functions rho, a, S, V of (x, t) in d = 1, 2, 3; imports no repository code.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/variety_fisher/tests/fisher_q_identities.rs`

- file: [code/rust/src/variety_fisher/tests/fisher_q_identities.rs](../../../../../../code/rust/src/variety_fisher/tests/fisher_q_identities.rs)
- sha256 (`bytes`): `498cc3874214cfb722aaed7ce0c8b0a346d669afd572546e2614aa576406484c`
- cited in: node.rust, record TFQ-2644

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `controls_fail` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_fisher controls_fail` |
| `euler_lagrange_of_fisher_term_is_q_in_one_two_three_dimensions` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_fisher euler_lagrange_of_fisher_term_is_q_in_one_two_three_dimensions` |
| `residual_splits_into_hamilton_jacobi_with_q_and_continuity` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_fisher residual_splits_into_hamilton_jacobi_with_q_and_continuity` |
| `without_q_the_real_part_is_minus_q_a` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_variety_fisher without_q_the_real_part_is_minus_q_a` |

- counts toward the grade: yes

### Python: `dag/derivations/20_continuum_interface/checks/var-fisher-variation-is-bohm-potential.py`

- file: [dag/derivations/20_continuum_interface/checks/var-fisher-variation-is-bohm-potential.py](../../../../../../dag/derivations/20_continuum_interface/checks/var-fisher-variation-is-bohm-potential.py)
- sha256 (`bytes`): `9605c64b0b61c95ad3af60a66c399576b6bbd33490cb9e912473f5dea4b9a346`
- cited in: node.source, record TFQ-2644
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2623_caw_schrodinger_residual_identity.md`

- file: [dag/derivations/20_continuum_interface/tfq_2623_caw_schrodinger_residual_identity.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2623_caw_schrodinger_residual_identity.md)
- sha256 (`lf-normalised`): `53de0aba11790e4939679f395daff16f9ac822babcbd314526fc7049e01a9b05`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md`

- file: [dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md)
- sha256 (`lf-normalised`): `85dada81aab295fc6f2a846a96a54ad607ac4748dd2dc3fcd9fdafa8013ce723`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2644_var_fisher_variation_is_bohm_potential.md`

- file: [dag/derivations/20_continuum_interface/tfq_2644_var_fisher_variation_is_bohm_potential.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2644_var_fisher_variation_is_bohm_potential.md)
- sha256 (`lf-normalised`): `7c43c32929cc6c80aeecd82a44f341818340f77b5c5226d27f9ad87dfc4e1258`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2644
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:1506.02938`

## Routes

Incoming (1):

- `VAR-R-FISHER-VARIATION-IS-BOHM-POTENTIAL` `COMPUTED`: [VAR-SMOLIN-2015-SOURCE](VAR-SMOLIN-2015-SOURCE.md) (SOURCE_RECORD), [CAW-SCHRODINGER-RESIDUAL-IDENTITY](CAW-SCHRODINGER-RESIDUAL-IDENTITY.md) (PROVED_LEAN)

Outgoing (2):

- `VAR-R-FISHER-EL-IS-Q-LEAN` `DERIVED_LEAN`: [VAR-FISHER-EL-IS-Q-LEAN](VAR-FISHER-EL-IS-Q-LEAN.md) (PROVED_LEAN)
- `VAR-R-WAVE-EXACT-WITH-Q-LEAN` `DERIVED_LEAN`: [VAR-WAVE-EXACT-WITH-Q-LEAN](VAR-WAVE-EXACT-WITH-Q-LEAN.md) (PROVED_LEAN)
