# MAJ-NILPOTENCY-REFUSAL

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `DEFINITION`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> If the declared matrices have d1 d0 nonzero mod 2 (or a residual of the wrong length is supplied), the evaluator emits RepresentationInvalid and assigns no residual class.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The refusal is a rule of the procedure; the Lean lemma only records that a violating vector falsifies the nilpotency predicate.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-C4 claims PROVED_LEAN; audited status DEFINITION

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

- file: [atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean](../../../../../../atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean)
- sha256 (`bytes`): `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071`
- cited in: node.lean, record TFQ-1144
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json) (module `papers.core.majorana.lean4.MajoranaCore`): recorded sha256 `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `evaluate_complex_nilpotency` | yes | yes | yes | none | `#print axioms evaluate_complex_nilpotency` |
| `nilpotency_refusal_sound` | yes | yes | yes | none | `#print axioms nilpotency_refusal_sound` |

- counts toward the grade: yes

### Rust: `code/rust/src/engine/engine_majorana/src/classify.rs`

- file: [code/rust/src/engine/engine_majorana/src/classify.rs](../../../../../../code/rust/src/engine/engine_majorana/src/classify.rs)
- sha256 (`bytes`): `2d7ac19d38f8047fe052d3bc7923a52b445c7b8b23858a61178c88f97ec49fc3`
- cited in: node.rust, record TFQ-1144
- check: `cd code/rust && cargo test -p theory_of_finite_qm representation_invalid_is_refused_not_classified`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `representation_invalid_is_refused_not_classified` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm representation_invalid_is_refused_not_classified` |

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

### Documents and data: `dag/derivations/28_majorana/tfq_1144_maj_nilpotency_refusal.md`

- file: [dag/derivations/28_majorana/tfq_1144_maj_nilpotency_refusal.md](../../../../../../dag/derivations/28_majorana/tfq_1144_maj_nilpotency_refusal.md)
- sha256 (`lf-normalised`): `63eb83be274b555178477666bff693ea0a7e9892dcd4a80bd419525c100c3cc4`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1144
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-NILPOTENCY-REFUSAL` `DERIVED_PROSE`: [MAJ-F2-PARITY-SCHEDULE](MAJ-F2-PARITY-SCHEDULE.md) (DEFINITION)

Outgoing (0):

