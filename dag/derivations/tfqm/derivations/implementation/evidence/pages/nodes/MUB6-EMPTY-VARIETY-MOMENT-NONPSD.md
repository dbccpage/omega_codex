# MUB6-EMPTY-VARIETY-MOMENT-NONPSD

Stage: [MUTUALLY_UNBIASED_BASES](../stages/MUTUALLY_UNBIASED_BASES.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> If the fixed-triple variety is empty, every normalized real moment functional with equal degree-two and degree-one ranks and finite relation compatibility has a degree-two moment matrix that is not positive semidefinite.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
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

Emptiness is a hypothesis and is not established for any MU triple.

## Source status

atlas/archive/papers/core/mub6/theory_of_finite_mub6.jsonl record MUB6-C37 claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/ConcreteMubFlatExtension.lean`

- file: [lean4/ConcreteMubFlatExtension.lean](../../../../../../lean4/ConcreteMubFlatExtension.lean)
- sha256 (`bytes`): `d953e80582cc32abe39d7a40690d11a968e5d198a2f20195f7d3455646e55c00`
- cited in: node.lean, record TFQ-1282
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_mutually_unbiased_bases.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_mutually_unbiased_bases.json) (module `ConcreteMubFlatExtension`): recorded sha256 `d953e80582cc32abe39d7a40690d11a968e5d198a2f20195f7d3455646e55c00` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ConcreteMubFlatExtension`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `moment_nonpositive_of_empty_variety` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms moment_nonpositive_of_empty_variety` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/mub6/mub6_claim_ledger.md`

- file: [atlas/archive/papers/core/mub6/mub6_claim_ledger.md](../../../../../../atlas/archive/papers/core/mub6/mub6_claim_ledger.md)
- sha256 (`lf-normalised`): `b4860d325cad8aba746008e05faad7679f560d99e9967da0503ce80d2af36807`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/25_mub/tfq_1282_mub6_empty_variety_moment_nonpsd.md`

- file: [dag/derivations/25_mub/tfq_1282_mub6_empty_variety_moment_nonpsd.md](../../../../../../dag/derivations/25_mub/tfq_1282_mub6_empty_variety_moment_nonpsd.md)
- sha256 (`lf-normalised`): `a530f4e3b7a8229941c8d3c1069fa6bca0c6bcc928138001e3b82209c44965d8`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1282
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MUB6-EMPTY-VARIETY-MOMENT-NONPSD` `DERIVED_LEAN`: [MUB6-FOURTH-BASIS-FLAT-MOMENTS](MUB6-FOURTH-BASIS-FLAT-MOMENTS.md) (PROVED_LEAN)

Outgoing (0):

