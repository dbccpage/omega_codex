# MUB6-TAO-MATRIX-CHM

Stage: [MUTUALLY_UNBIASED_BASES](../stages/MUTUALLY_UNBIASED_BASES.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The Tao matrix S6 with entries in {1, w, w^2}, w = exp(2 pi i/3), has unit-modulus entries and S6 S6* = 6I.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 1
- distinct cited Lean declarations covered by a current replay receipt: 1
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The source claims that S6 is isolated and that the CHM(6) moduli space is disconnected are cited literature facts, not formalized here.

## Source status

atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl record MUB6-DERIV-061 claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Derivations/Studies/MasterClassification.lean`

- file: [fm/lean/Derivations/Studies/MasterClassification.lean](../../../../../../../../fm/lean/Derivations/Studies/MasterClassification.lean)
- sha256 (`bytes`): `33931a23852e3d1a0743bc4a4c49dc07bac3a389f3a019b1c90cf244aacda0e6`
- cited in: node.lean, record TFQ-1230
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_mutually_unbiased_bases.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_mutually_unbiased_bases.json) (module `MasterClassification`): recorded sha256 `33931a23852e3d1a0743bc4a4c49dc07bac3a389f3a019b1c90cf244aacda0e6` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build MasterClassification`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `taoMatrix_isCH6` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms taoMatrix_isCH6` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl`

- file: [atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl](../../../../../../atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl)
- sha256 (`lf-normalised`): `815b535641140895e823e99e201cf3314a9054db022f5a0c35be601a18663839`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/mub6/theory_of_finite_mub6.md`

- file: [atlas/archive/papers/core/mub6/theory_of_finite_mub6.md](../../../../../../atlas/archive/papers/core/mub6/theory_of_finite_mub6.md)
- sha256 (`lf-normalised`): `0e5866c8c56eb624576b512e2f51f0378271797285bb11c764a9708a234085e1`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/25_mub/tfq_1230_mub6_tao_matrix_chm.md`

- file: [dag/derivations/25_mub/tfq_1230_mub6_tao_matrix_chm.md](../../../../../../dag/derivations/25_mub/tfq_1230_mub6_tao_matrix_chm.md)
- sha256 (`lf-normalised`): `bda9355beaf5cfa01a7010ab2303b523fbf44530b105256c836bfa60a0aba789`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1230
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MUB6-TAO-MATRIX-CHM` `DERIVED_LEAN`: [MUB6-QUARTET-RAW-HADAMARD-TRANSPORT](MUB6-QUARTET-RAW-HADAMARD-TRANSPORT.md) (PROVED_LEAN)

Outgoing (2):

- `APP-R-MUB6-CONJECTURE2-PREMISE` `GAP_NO_DERIVATION`: [MUB6-CONJECTURE2-PREMISE](MUB6-CONJECTURE2-PREMISE.md) (OPEN)
- `APP-R-MUB6-TAO-LAURENT-NORM-NINE` `DERIVED_LEAN`: [MUB6-TAO-LAURENT-NORM-NINE](MUB6-TAO-LAURENT-NORM-NINE.md) (PROVED_LEAN)
