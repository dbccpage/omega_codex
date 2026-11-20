# MAJ-OPEN-NON-MARKOVIAN-ENVELOPE

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `OPEN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For a bath J(w) = 2 pi alpha w_c^{1-s} w^s e^{-w/w_c}, the envelope C_LZ (hbar/(Delta T))^2 + A_s T^p has minimizer T* = (2 C_LZ hbar^2 / (p A_s Delta^2))^{1/(p+2)}, a positive minimum for alpha \> 0, and exponent beta = 2/(p+2).

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 5
- distinct cited Lean declarations covered by a current replay receipt: 5
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- structured bosonic bath spectral density (Leggett et al. 1987)

## Bottleneck

Derive the bath term A_s T^p and p(s) from the spectral density; the calculus minimization of the stated envelope is not written out.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-C19 claims PROVED_LEAN; audited status OPEN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

- file: [atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean](../../../../../../atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean)
- sha256 (`bytes`): `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071`
- cited in: node.lean, record TFQ-1178
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json) (module `papers.core.majorana.lean4.MajoranaCore`): recorded sha256 `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `NonMarkovianTransferBound` | yes | yes | yes | module-level | `#print axioms NonMarkovianTransferBound` |
| `non_markovian_pareto_defect_pos` | yes | yes | yes | Quot.sound, propext | `#print axioms non_markovian_pareto_defect_pos` |
| `non_markovian_transfer_defect_pos` | yes | yes | yes | none | `#print axioms non_markovian_transfer_defect_pos` |
| `pareto_denominator_pos` | yes | yes | yes | Quot.sound, propext | `#print axioms pareto_denominator_pos` |
| `sub_ohmic_exponent_shift` | yes | yes | yes | Quot.sound, propext | `#print axioms sub_ohmic_exponent_shift` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem.md)
- sha256 (`lf-normalised`): `2f55c0f24f87388cfa9d7a4a7d832f34c0fa30b857d344811f4336f634c1684b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md)
- sha256 (`lf-normalised`): `c6a3554eb30108d6294ec0ab42952efacd3f5deff58b23b0bf69d061978ac914`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/28_majorana/tfq_1178_maj_open_non_markovian_envelope.md`

- file: [dag/derivations/28_majorana/tfq_1178_maj_open_non_markovian_envelope.md](../../../../../../dag/derivations/28_majorana/tfq_1178_maj_open_non_markovian_envelope.md)
- sha256 (`lf-normalised`): `7ef2a49db7e11940e2ad8c869d1bd8a2d5e015222556ce3cf82e1037f55a68d3`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1178
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-OPEN-NON-MARKOVIAN-ENVELOPE` `GAP_NO_DERIVATION`: [MAJ-OPEN-LINDBLAD-TRANSFER-ENVELOPE](MAJ-OPEN-LINDBLAD-TRANSFER-ENVELOPE.md) (OPEN)

Outgoing (0):

