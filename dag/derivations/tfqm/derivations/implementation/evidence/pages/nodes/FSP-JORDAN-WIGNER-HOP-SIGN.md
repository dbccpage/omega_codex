# FSP-JORDAN-WIGNER-HOP-SIGN

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> In the increasing occupation ordering on 6 modes, the sign of the hop c_target^dagger c_source on every occupation bitmask equals the product of the Jordan-Wigner parities of the annihilation and the creation step, checked exhaustively over all 2^6 states and ordered mode pairs.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- Jordan-Wigner mapping between spin-1/2 Pauli operators and CAR operators (standard literature result)

## Bottleneck

The general Jordan-Wigner bijection c_j = (prod_{k\<j} -sigma^z_k) sigma^-_j between spin-1/2 chains and CAR operators is a standard result imported here, not derived or mechanized in this checkout.

## Source status

atlas/archive/papers/core/fsp/theory_of_finite_fsp.jsonl record FSP-DERIV-019 claims PROVED_LEAN; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/sciences/physics/quantum_physics/fermion_sign_problem/tests/jordan_wigner_hop_sign.rs`

- file: [code/rust/sciences/physics/quantum_physics/fermion_sign_problem/tests/jordan_wigner_hop_sign.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/fermion_sign_problem/tests/jordan_wigner_hop_sign.rs)
- sha256 (`bytes`): `47abe175cb2cacefcaa20f59d4220055b14c0b97a2937fbbbfd674f31c1ee1af`
- cited in: node.rust, record TFQ-1185
- check: `cd code/rust && cargo test -p tfqm_fsp hop_sign_is_the_product_of_the_two_car_parities_on_six_modes`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `hop_sign_is_the_product_of_the_two_car_parities_on_six_modes` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_fsp hop_sign_is_the_product_of_the_two_car_parities_on_six_modes` |

- counts toward the grade: yes

### Python: `atlas/ANA-320-FSP/code/sign_sql/exact_models.py`

- file: [atlas/ANA-320-FSP/code/sign_sql/exact_models.py](../../../../../../../../atlas/ANA-320-FSP/code/sign_sql/exact_models.py)
- sha256 (`bytes`): `4ed949a915cf5e3a290017ab798d47d16af3912c343d809c320c2543ad5820c3`
- cited in: record TFQ-1185

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `hop_sign` (python_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign.md`

- file: [atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign.md](../../../../../../atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign.md)
- sha256 (`lf-normalised`): `5f5dfaa7a3794d1fee0299865df221b6db1c14ebf6f3925b1729e784a28e3194`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/fsp/theory_of_finite_fsp.md`

- file: [atlas/archive/papers/core/fsp/theory_of_finite_fsp.md](../../../../../../atlas/archive/papers/core/fsp/theory_of_finite_fsp.md)
- sha256 (`lf-normalised`): `7945c7b1530510f48a0acc7c484332febe5003b2f99b1e2755f4706d224b330f`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/26_fsp/tfq_1185_fsp_jordan_wigner_hop_sign.md`

- file: [dag/derivations/26_fsp/tfq_1185_fsp_jordan_wigner_hop_sign.md](../../../../../../26_fsp/tfq_1185_fsp_jordan_wigner_hop_sign.md)
- sha256 (`lf-normalised`): `672f4d47ebed436771f3ccddbc1ae6d3e40dbc15b12f3954e8b5edabdcd91172`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1185
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-FSP-JORDAN-WIGNER-HOP-SIGN` `COMPUTED`: [FSP-CAR-EXTERIOR-FOCK](FSP-CAR-EXTERIOR-FOCK.md) (PROVED_PROSE)

Outgoing (1):

- `APP-R-FSP-SIGNED-HOPPING-PATH-SERIES` `DERIVED_PROSE`: [FSP-SIGNED-HOPPING-PATH-SERIES](FSP-SIGNED-HOPPING-PATH-SERIES.md) (PROVED_PROSE)
