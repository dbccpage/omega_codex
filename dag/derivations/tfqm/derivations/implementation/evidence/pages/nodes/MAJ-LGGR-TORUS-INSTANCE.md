# MAJ-LGGR-TORUS-INSTANCE

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the 2x2 torus the logical cycle torus_logical_x has d1 w = 0 on every plaquette yet classifies ClosedResidual (not Exact); on the triangle an exact residual and an open residual are not LGGR.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 1
- counted in-repo runnable tests: 2
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The general surface statement (every carrier with a non-contractible cycle with dim H1 \> 0 has such a residual) is only argued in prose.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-C11 claims PROVED_LEAN; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

- file: [atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean](../../../../../../atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean)
- sha256 (`bytes`): `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071`
- cited in: node.lean, record TFQ-1146
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json) (module `papers.core.majorana.lean4.MajoranaCore`): recorded sha256 `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `local_green_not_global_red` | yes | yes | yes | none | `#print axioms local_green_not_global_red` |

- counts toward the grade: yes

### Rust: `code/rust/src/engine/engine_majorana/src/lggr.rs`

- file: [code/rust/src/engine/engine_majorana/src/lggr.rs](../../../../../../code/rust/src/engine/engine_majorana/src/lggr.rs)
- sha256 (`bytes`): `ae505b2588e2a0194c2450151d3ab491c8eae3f20f5747eed5906ba1434dbadc`
- cited in: node.rust, record TFQ-1146

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `detect_lggr` (rust_symbol) | yes | yes | yes | - | - |
| `exact_syndrome_is_not_lggr` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm exact_syndrome_is_not_lggr` |
| `torus_logical_is_lggr` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm torus_logical_is_lggr` |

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

### Documents and data: `dag/derivations/28_majorana/tfq_1146_maj_lggr_torus_instance.md`

- file: [dag/derivations/28_majorana/tfq_1146_maj_lggr_torus_instance.md](../../../../../../dag/derivations/28_majorana/tfq_1146_maj_lggr_torus_instance.md)
- sha256 (`lf-normalised`): `4817c76c60b6fd10449242952a4f7989fc8f4d5005545834896f7a4e2e80b3b5`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1146
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-LGGR-TORUS-INSTANCE` `COMPUTED`: [MAJ-TORUS-2X2-WORKED-GRID](MAJ-TORUS-2X2-WORKED-GRID.md) (COMPUTATIONALLY_CHECKED), [DS-QM102-SYNDROME-CAPACITY-BOUND](DS-QM102-SYNDROME-CAPACITY-BOUND.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):

