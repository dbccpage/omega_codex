# FSP-INVOLUTION-PAIR-CANCELLATION

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For any carrier with weights in N and signs +-1, an involution tau with w(tau c) = w(c) and sign(tau c) = -sign(c) has no fixed point and each pair satisfies w(c) sign(c) + w(tau c) sign(tau c) = 0; zero signed sum does not require such a pairing (+2, -1, -1), and a cancelling doublet can carry a nonzero observable numerator.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 5
- cited Lean, Rust or Python symbols found in their in-repo files: 5
- distinct cited Lean declarations covered by a current replay receipt: 5
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- supplied weight-preserving sign-reversing involution

## Bottleneck

Summing pairs to get sum_c w(c) sign(c) = 0 on a finite set is a prose orbit-partition step (manuscript Section 4.2), not mechanized; observable numerators need A o tau = A; the involution is sufficient, not necessary (INV-INVOL-CANC).

## Source status

atlas/archive/papers/core/fsp/theory_of_finite_fsp.jsonl record FSP-DERIV-027 claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean`

- file: [atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean](../../../../../../atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean)
- sha256 (`bytes`): `85c88263bbce28035a35b9282b747a7e97959c514a66c3c49fa770d5db49f6cd`
- cited in: node.lean, record TFQ-1193
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json) (module `papers.core.fsp.lean4.FrustratedSpectrumObstruction`): recorded sha256 `85c88263bbce28035a35b9282b747a7e97959c514a66c3c49fa770d5db49f6cd` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `bipartite_pair_exact_cancellation` | yes | yes | yes | propext | `#print axioms bipartite_pair_exact_cancellation` |

- counts toward the grade: yes

### Lean: `atlas/archive/papers/core/fsp/lean4/MeronCharacter.lean`

- file: [atlas/archive/papers/core/fsp/lean4/MeronCharacter.lean](../../../../../../atlas/archive/papers/core/fsp/lean4/MeronCharacter.lean)
- sha256 (`bytes`): `0252c6f943a0bdf6a9975a60cbc041c932c58fe9cf335fa3381f1c987b9e1870`
- cited in: node.lean, record TFQ-1193
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json) (module `papers.core.fsp.lean4.MeronCharacter`): recorded sha256 `0252c6f943a0bdf6a9975a60cbc041c932c58fe9cf335fa3381f1c987b9e1870` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/fsp/lean4/MeronCharacter.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `observable_doublet_counterexample` | yes | yes | yes | none | `#print axioms observable_doublet_counterexample` |
| `unequal_three_term_cancellation` | yes | yes | yes | none | `#print axioms unequal_three_term_cancellation` |

- counts toward the grade: yes

### Lean: `atlas/archive/papers/core/fsp/lean4/MeronClusterInvolution.lean`

- file: [atlas/archive/papers/core/fsp/lean4/MeronClusterInvolution.lean](../../../../../../atlas/archive/papers/core/fsp/lean4/MeronClusterInvolution.lean)
- sha256 (`bytes`): `82aec60d21a474e25be9f3c7f1165b201bb6b6e2a972f047b6ae88758ba4044f`
- cited in: node.lean, record TFQ-1193
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json) (module `papers.core.fsp.lean4.MeronClusterInvolution`): recorded sha256 `82aec60d21a474e25be9f3c7f1165b201bb6b6e2a972f047b6ae88758ba4044f` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/fsp/lean4/MeronClusterInvolution.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `fixed_point_contradiction` | yes | yes | yes | none | `#print axioms fixed_point_contradiction` |
| `meron_pair_exact_cancellation` | yes | yes | yes | propext | `#print axioms meron_pair_exact_cancellation` |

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

### Documents and data: `dag/derivations/26_fsp/tfq_1193_fsp_involution_pair_cancellation.md`

- file: [dag/derivations/26_fsp/tfq_1193_fsp_involution_pair_cancellation.md](../../../../../../dag/derivations/26_fsp/tfq_1193_fsp_involution_pair_cancellation.md)
- sha256 (`lf-normalised`): `7f75aef2ad748832c9c25742eca2e47c9b386828c0c0248e067ab0470996129b`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1193
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-FSP-INVOLUTION-PAIR-CANCELLATION` `DERIVED_LEAN`: [FSP-SIGNED-HOPPING-PATH-SERIES](FSP-SIGNED-HOPPING-PATH-SERIES.md) (PROVED_PROSE)

Outgoing (2):

- `APP-R-FSP-GIN-EQUAL-WEIGHT-PAIRING` `COMPUTED`: [FSP-GIN-EQUAL-WEIGHT-PAIRING](FSP-GIN-EQUAL-WEIGHT-PAIRING.md) (COMPUTATIONALLY_CHECKED)
- `APP-R-FSP-MASTER-DICHOTOMY-REFUTED` `DERIVED_PROSE`: [FSP-MASTER-DICHOTOMY-REFUTED](FSP-MASTER-DICHOTOMY-REFUTED.md) (REFUTED)
