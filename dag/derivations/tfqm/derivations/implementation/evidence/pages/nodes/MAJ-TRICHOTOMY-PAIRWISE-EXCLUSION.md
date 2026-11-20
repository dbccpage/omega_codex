# MAJ-TRICHOTOMY-PAIRWISE-EXCLUSION

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For every declared F2 cochain complex (with d1 d0 = 0 as a structure field) every Exact residual is a cocycle, and no residual satisfies two of Exact, ClosedResidual and OpenObstruction.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 6
- cited Lean, Rust or Python symbols found in their in-repo files: 7
- distinct cited Lean declarations covered by a current replay receipt: 5
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Exhaustiveness (each residual has at least one label) is not stated in Lean; it is the prose record MAJ-THM-TRICHOTOMY-EXHAUSTIVE.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-C2 claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

- file: [atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean](../../../../../../atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean)
- sha256 (`bytes`): `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071`
- cited in: node.lean, record TFQ-1141
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json) (module `papers.core.majorana.lean4.MajoranaCore`): recorded sha256 `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `closed_residual_not_open` | yes | yes | yes | none | `#print axioms closed_residual_not_open` |
| `coboundary_is_cocycle` | yes | yes | yes | none | `#print axioms coboundary_is_cocycle` |
| `exact_not_closed_residual` | yes | yes | yes | none | `#print axioms exact_not_closed_residual` |
| `exact_not_open` | yes | yes | yes | none | `#print axioms exact_not_open` |
| `trichotomy_pairwise_disjoint` | yes | yes | yes | none | `#print axioms trichotomy_pairwise_disjoint` |

- counts toward the grade: yes

### Rust: `code/rust/src/engine/engine_majorana/src/classify.rs`

- file: [code/rust/src/engine/engine_majorana/src/classify.rs](../../../../../../code/rust/src/engine/engine_majorana/src/classify.rs)
- sha256 (`bytes`): `2d7ac19d38f8047fe052d3bc7923a52b445c7b8b23858a61178c88f97ec49fc3`
- cited in: node.rust, record TFQ-1141
- check: `cd code/rust && cargo test -p theory_of_finite_qm torus_reaches_every_terminal`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `classify` (rust_symbol) | yes | yes | yes | - | - |
| `torus_reaches_every_terminal` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm torus_reaches_every_terminal` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/claim_ledger.yaml`

- file: [atlas/archive/papers/core/majorana/claim_ledger.yaml](../../../../../../atlas/archive/papers/core/majorana/claim_ledger.yaml)
- sha256 (`lf-normalised`): `1f37344a954f8aa15399391a21705a912b2891ae308997f85eee303f709418eb`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/lean4/axiom_report.txt`

- file: [atlas/archive/papers/core/majorana/lean4/axiom_report.txt](../../../../../../atlas/archive/papers/core/majorana/lean4/axiom_report.txt)
- sha256 (`lf-normalised`): `ec4465011fdd2b18f2c9df263004e9050f8c394dece1841835ff0bcd1e00df79`
- cited in: node.source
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

### Documents and data: `dag/derivations/28_majorana/tfq_1141_maj_trichotomy_pairwise_exclusion.md`

- file: [dag/derivations/28_majorana/tfq_1141_maj_trichotomy_pairwise_exclusion.md](../../../../../../dag/derivations/28_majorana/tfq_1141_maj_trichotomy_pairwise_exclusion.md)
- sha256 (`lf-normalised`): `2e9d3f514e62235d73d3033ef0762c766fee3ae496ec8d8e88e2f58f110f0ffe`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1141
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-TRICHOTOMY-PAIRWISE-EXCLUSION` `DERIVED_LEAN`: [MAJ-TRICHOTOMY-LABELS](MAJ-TRICHOTOMY-LABELS.md) (DEFINITION)

Outgoing (2):

- `APP-R-MAJ-TRICHOTOMY-EXHAUSTIVE` `DERIVED_PROSE`: [MAJ-TRICHOTOMY-EXHAUSTIVE](MAJ-TRICHOTOMY-EXHAUSTIVE.md) (PROVED_PROSE)
- `APP-R-MAJ-TRIVIAL-H1-NO-CLOSED` `DERIVED_LEAN`: [MAJ-TRIVIAL-H1-NO-CLOSED](MAJ-TRIVIAL-H1-NO-CLOSED.md) (PROVED_LEAN)
