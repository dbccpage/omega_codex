# FSP-CAR-DYNAMICS-NONUNIQUE

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `PROVED_PROSE`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The CAR constrain the operators c_i, not the Hamiltonian: H = 0, free hopping -t sum c_i^dagger c_j and the Hubbard H(t, U) are distinct Hermitian number-conserving operators on the same CAR Fock space, so a physical Hamiltonian is an added admission (explicit 2-site Hubbard matrix computed by hand).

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

- Hermitian Hamiltonian H = H^dagger (admitted)
- particle-number conservation \[H, N\] = 0 (admitted)
- locality graph and real hopping t (admitted)
- Hubbard on-site interaction U (admitted)

## Bottleneck

Hermiticity, number conservation, a locality graph, a one- and two-body truncation and the interaction U remain explicit admissions in every downstream sign record.

## Source status

atlas/archive/papers/core/fsp/theory_of_finite_fsp.jsonl record FSP-DERIV-021 claims PROVED_LEAN; audited status PROVED_PROSE

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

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

### Documents and data: `dag/derivations/26_fsp/tfq_1187_fsp_car_dynamics_nonunique.md`

- file: [dag/derivations/26_fsp/tfq_1187_fsp_car_dynamics_nonunique.md](../../../../../../dag/derivations/26_fsp/tfq_1187_fsp_car_dynamics_nonunique.md)
- sha256 (`lf-normalised`): `2bb988407e592136c763dd5fd44b61c01b755413156bd2fa53e1c972f26ce23c`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1187
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-FSP-CAR-DYNAMICS-NONUNIQUE` `DERIVED_PROSE`: [FSP-CAR-EXTERIOR-FOCK](FSP-CAR-EXTERIOR-FOCK.md) (PROVED_PROSE)

Outgoing (1):

- `APP-R-FSP-SIGNED-HOPPING-PATH-SERIES` `DERIVED_PROSE`: [FSP-SIGNED-HOPPING-PATH-SERIES](FSP-SIGNED-HOPPING-PATH-SERIES.md) (PROVED_PROSE)
