# MUB6-COVER56-CURVATURE-PREMISE

Stage: [MUTUALLY_UNBIASED_BASES](../stages/MUTUALLY_UNBIASED_BASES.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Certified membership of a point in the stored 56-interval moduli cover is equivalent to geometric membership together with a supplied curvature certificate for its triple.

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

The 56 stored intervals carry a depth label 64 and positive margins but no contractor execution, per-cell boxes, interval Jacobians or cusp collars; the curvature certificate remains a premise of conjecture3_szollosi_deltoid_closure. The legacy 28-cell, 56-cell, 24-leaf cusp and collar receipts are relabelled NOT_A_CERTIFICATE (literal margins) as of 2026-10-21.

## Source status

atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl record MUB6-LEDGER-COVER56 claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/TargetA12SmaleSentry.lean`

- file: [lean4/TargetA12SmaleSentry.lean](../../../../../../lean4/TargetA12SmaleSentry.lean)
- sha256 (`bytes`): `7158a5c991e22efb8526564e05c1ef14b2ade65a874c82a7cd1d814d45e92ec5`
- cited in: node.lean, record TFQ-1273
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_mutually_unbiased_bases.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_mutually_unbiased_bases.json) (module `TargetA12SmaleSentry`): recorded sha256 `7158a5c991e22efb8526564e05c1ef14b2ade65a874c82a7cd1d814d45e92ec5` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build TargetA12SmaleSentry`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `certified_point_in_cover56_iff` | yes | yes | yes | none | `#print axioms certified_point_in_cover56_iff` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/mub6/mub6.md`

- file: [atlas/archive/papers/core/mub6/mub6.md](../../../../../../atlas/archive/papers/core/mub6/mub6.md)
- sha256 (`lf-normalised`): `31ddd89d2594bb5ad401aadb99a3a91edb6ea8e33158386031a40b1dc36f7223`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/mub6/mub6_claim_ledger.md`

- file: [atlas/archive/papers/core/mub6/mub6_claim_ledger.md](../../../../../../atlas/archive/papers/core/mub6/mub6_claim_ledger.md)
- sha256 (`lf-normalised`): `b4860d325cad8aba746008e05faad7679f560d99e9967da0503ce80d2af36807`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/25_mub/tfq_1273_mub6_cover56_curvature_premise.md`

- file: [dag/derivations/25_mub/tfq_1273_mub6_cover56_curvature_premise.md](../../../../../../dag/derivations/25_mub/tfq_1273_mub6_cover56_curvature_premise.md)
- sha256 (`lf-normalised`): `ee1de9d017cbd91ba003848fdde10e282a225c3b0bfe63718b97a0610aae5fba`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1273
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MUB6-COVER56-CURVATURE-PREMISE` `DERIVED_LEAN`: [MUB6-SZOLLOSI-TWO-CIRCULANT](MUB6-SZOLLOSI-TWO-CIRCULANT.md) (PROVED_LEAN)

Outgoing (0):

