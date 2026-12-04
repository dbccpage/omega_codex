# FSP-COBORDISM-INTRINSIC-SIGN

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `OPEN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Claimed: a 4D boundary fermion theory with nontrivial invariant exp(2 pi i eta) in Omega_5^Spin(B Z2) has an unremovable sign problem curable only by a 5D bulk; no computation of the bordism group, eta invariant or sign obstruction exists in this checkout.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 7
- cited Lean, Rust or Python symbols found in their in-repo files: 12
- distinct cited Lean declarations covered by a current replay receipt: 12
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Only diagonal vertex-sign switching on one three-cycle is classified. No spin bordism group, eta invariant, fermion representation, bulk cancellation or obstruction over all representations is computed. The original cobordism-based intrinsic-sign claim remains open. Original target retained as an obligation: Claimed: a 4D boundary fermion theory with nontrivial invariant exp(2 pi i eta) in Omega_5^Spin(B Z2) has an unremovable sign problem curable only by a 5D bulk; no computation of the bordism group, eta invariant or sign obstruction exists in this checkout. Prior boundary: Relate the anomaly invariant to the sign of a declared finite representation and rule out every representation in a stated class; anomaly-based intrinsic sign results in the literature are class specific.

## Source status

atlas/archive/papers/core/fsp/theory_of_finite_fsp.jsonl record FSP-DERIV-047 claims PROVED_LEAN; audited status OPEN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Combinatorics/SignedTriangleSwitching.lean`

- file: [fm/lean/Math/Combinatorics/SignedTriangleSwitching.lean](../../../../../../lean4/SignedTriangleSwitching.lean)
- sha256 (`bytes`): `4ffc345ebf79bff4b3ad6ecc5ecbcecf84681f0373a6a95d8a86f1e81381beb8`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_fsp-cobordism-intrinsic-sign_lean_replay.json (SignedTriangleSwitching), record TFQ-1211
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fsp-cobordism-intrinsic-sign_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fsp-cobordism-intrinsic-sign_lean_replay.json) (module `SignedTriangleSwitching`): recorded sha256 `4ffc345ebf79bff4b3ad6ecc5ecbcecf84681f0373a6a95d8a86f1e81381beb8` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build SignedTriangleSwitching`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `SignedTriangleSwitching.Signs` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.Signs` |
| `SignedTriangleSwitching.balanced_negative_edges_are_removable` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.balanced_negative_edges_are_removable` |
| `SignedTriangleSwitching.edge_product_is_cycle_sign` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.edge_product_is_cycle_sign` |
| `SignedTriangleSwitching.explicit_negative_cycle` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.explicit_negative_cycle` |
| `SignedTriangleSwitching.negative_cycle_obstruction` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.negative_cycle_obstruction` |
| `SignedTriangleSwitching.parity` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.parity` |
| `SignedTriangleSwitching.parity_invariant` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.parity_invariant` |
| `SignedTriangleSwitching.positive` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.positive` |
| `SignedTriangleSwitching.positive_switching_iff` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.positive_switching_iff` |
| `SignedTriangleSwitching.sign` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.sign` |
| `SignedTriangleSwitching.switched` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.switched` |
| `SignedTriangleSwitching.switching_normal_form` | yes | yes | yes | none | `#print axioms SignedTriangleSwitching.switching_normal_form` |

- counts toward the grade: yes

### Python: `dag/derivations/26_fsp/checks/fsp-cobordism-intrinsic-sign.py`

- file: [dag/derivations/26_fsp/checks/fsp-cobordism-intrinsic-sign.py](../../../../../../dag/derivations/26_fsp/checks/fsp-cobordism-intrinsic-sign.py)
- sha256 (`bytes`): `d468b592b3ee4894dfdf39d3f5eb96a0a7070f0fca53621dbea8f95649e2d886`
- cited in: record TFQ-1211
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

### Documents and data: `dag/derivations/26_fsp/tfq_1211_fsp_cobordism_intrinsic_sign.md`

- file: [dag/derivations/26_fsp/tfq_1211_fsp_cobordism_intrinsic_sign.md](../../../../../../dag/derivations/26_fsp/tfq_1211_fsp_cobordism_intrinsic_sign.md)
- sha256 (`lf-normalised`): `610cd97dcd366da1a95d6811bc8484c47bf6485ea8525dc8f0481cc1a0a65e70`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1211
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/lean_receipts/campaign_fsp-cobordism-intrinsic-sign_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/campaign_fsp-cobordism-intrinsic-sign_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fsp-cobordism-intrinsic-sign_lean_replay.json)
- sha256 (`lf-normalised`): `7e1a5f8db3cca1ab668bb4c88914d71f2f199cbf35be269cde266f749ee12fff`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/independent/fsp-cobordism-intrinsic-sign.md`

- file: [dag/derivations/independent/fsp-cobordism-intrinsic-sign.md](../../../../../../dag/derivations/independent/fsp-cobordism-intrinsic-sign.md)
- sha256 (`lf-normalised`): `4663accaae381d3f99c27d47e1e28b7bc02bbcc037b53148e58598fcbb562303`
- cited in: node.source
- counts toward the grade: yes

## Routes

Incoming (1):

- `APP-R-FSP-COBORDISM-INTRINSIC-SIGN` `GAP_NO_DERIVATION`: [FSP-BF-2GROUP-SIGN-CLAIM](FSP-BF-2GROUP-SIGN-CLAIM.md) (OPEN)

Outgoing (2):

- `APP-R-FSP-MASTER-DICHOTOMY-REFUTED` `DERIVED_PROSE`: [FSP-MASTER-DICHOTOMY-REFUTED](FSP-MASTER-DICHOTOMY-REFUTED.md) (REFUTED)
- `APP-R-FSP-REGGE-DEFICIT-ACTION` `CONDITIONAL_ON_IMPORT`: [FSP-REGGE-DEFICIT-ACTION](FSP-REGGE-DEFICIT-ACTION.md) (IMPORTED_ASSUMPTION)
