# FSP-RATIONAL-QUOTIENT-NORMAL-FORM

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `PROVED_PROSE`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For d0 in Q^{m x n} and W = im d0, N_W(x) = x - sum_i x_{p_i} r_i (nonzero RREF rows r_i of d0^T with pivots p_i) is sound, idempotent and complete for x ~ y iff x - y in W, and is independent of the generating matrix; Lean checks the three laws for the fixed integral image span(1, 2) in Z^2.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- fixed rational coboundary matrix d0 and coordinate order

## Bottleneck

N_W is not an l1 minimizer (span(1,2), x = (1,0) gives norm 2 versus 1); the quotient norm is a separate exact linear program with a refusal budget (NF-003). A valid YAML contract or routing label is not a normalizer.

## Source status

atlas/archive/papers/core/fsp/theory_of_finite_fsp.jsonl record FSP-DERIV-030 claims PROVED_LEAN; audited status PROVED_PROSE

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/fsp/lean4/NormalFormLaws.lean`

- file: [atlas/archive/papers/core/fsp/lean4/NormalFormLaws.lean](../../../../../../atlas/archive/papers/core/fsp/lean4/NormalFormLaws.lean)
- sha256 (`bytes`): `dc82b0698c3db4b4e7d61b75c69f150910e89a71cbfe6a14dcfec046b8e76021`
- cited in: node.lean, record TFQ-1195
- replay: `none`
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/fsp/lean4/NormalFormLaws.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `integral_complete` | yes | yes | yes | - | `#print axioms integral_complete` |
| `integral_idempotent` | yes | yes | yes | - | `#print axioms integral_idempotent` |
| `integral_sound` | yes | yes | yes | - | `#print axioms integral_sound` |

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

### Documents and data: `dag/derivations/26_fsp/tfq_1195_fsp_rational_quotient_normal_form.md`

- file: [dag/derivations/26_fsp/tfq_1195_fsp_rational_quotient_normal_form.md](../../../../../../dag/derivations/26_fsp/tfq_1195_fsp_rational_quotient_normal_form.md)
- sha256 (`lf-normalised`): `7419e4b7cd7656ea49b7e5f4136961099ac3b65fb7b56d718441687ff5950e3c`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1195
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-FSP-RATIONAL-QUOTIENT-NORMAL-FORM` `DERIVED_PROSE`: [L1-WDP-WINDOW-PHI1-GAMMA2](L1-WDP-WINDOW-PHI1-GAMMA2.md) (DEFINITION), [FSP-SWITCHING-NORMAL-FORM](FSP-SWITCHING-NORMAL-FORM.md) (PROVED_LEAN)

Outgoing (0):

