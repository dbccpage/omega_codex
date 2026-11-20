# FSP-GIN-EQUAL-WEIGHT-PAIRING

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For the four-site periodic ring, U = 0, two spin-up fermions, beta = 3/2 and four Euler slices, all 32 negative Euler-transfer paths are matched to disjoint positive paths of exactly equal rational weight within one weight fiber, and a posting-list query over k modes uses k posting-list operations.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 5
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 1
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Pairing is on exact weight fibers of enumerated paths, not a spectator-preserving symmetry (INV-GIN-PARITY); it does not preserve general observables, and path enumeration grows exponentially. CT-AUX update stability for multi-orbital models has no evidence here.

## Source status

atlas/archive/papers/core/fsp/theory_of_finite_fsp.jsonl record FSP-DERIV-029 claims COMPUTATIONALLY_CHECKED; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/fsp/lean4/FermionGinCore.lean`

- file: [atlas/archive/papers/core/fsp/lean4/FermionGinCore.lean](../../../../../../atlas/archive/papers/core/fsp/lean4/FermionGinCore.lean)
- sha256 (`bytes`): `256bae210455bd503809c9ef8a10e44b6692daa633ac8e13e253dcf78995d0b8`
- cited in: node.lean, record TFQ-1194
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json) (module `papers.core.fsp.lean4.FermionGinCore`): recorded sha256 `256bae210455bd503809c9ef8a10e44b6692daa633ac8e13e253dcf78995d0b8` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/fsp/lean4/FermionGinCore.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `involution_pair_cancels_sign` | yes | yes | yes | propext | `#print axioms involution_pair_cancels_sign` |

- counts toward the grade: yes

### Rust: `code/rust/tests/fsp_euler_paths.rs`

- file: [code/rust/tests/fsp_euler_paths.rs](../../../../../../code/rust/tests/fsp_euler_paths.rs)
- sha256 (`bytes`): `d5ae9ab016d0ae8d3bc9d139ab844b8a6ab882922a41133699d569b8957db8dd`
- cited in: node.rust, record TFQ-1194
- check: `cd code/rust && cargo test -p theory_of_finite_qm --test fsp_euler_paths ring_four_negative_paths_match_equal_weight_partners`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ring_four_negative_paths_match_equal_weight_partners` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm --test fsp_euler_paths ring_four_negative_paths_match_equal_weight_partners` |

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

### Documents and data: `dag/derivations/26_fsp/tfq_1194_fsp_gin_equal_weight_pairing.md`

- file: [dag/derivations/26_fsp/tfq_1194_fsp_gin_equal_weight_pairing.md](../../../../../../dag/derivations/26_fsp/tfq_1194_fsp_gin_equal_weight_pairing.md)
- sha256 (`lf-normalised`): `f7033f8251d3a3cf20ed49d8ceadfac675f763d0fe14503ad473c345989661d5`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1194
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-FSP-GIN-EQUAL-WEIGHT-PAIRING` `COMPUTED`: [FSP-INVOLUTION-PAIR-CANCELLATION](FSP-INVOLUTION-PAIR-CANCELLATION.md) (PROVED_LEAN)

Outgoing (0):

