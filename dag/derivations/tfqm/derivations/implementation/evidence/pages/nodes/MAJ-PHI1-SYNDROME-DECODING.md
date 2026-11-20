# MAJ-PHI1-SYNDROME-DECODING

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `CONDITIONAL`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Phi1(\[r\]) is the coset-leader weight of r for the binary code im d0, so with d0 ranging over all binary matrices exact Phi1 inherits the imported NP-hardness; restricted families such as planar or toric incidence matrices may admit polynomial decoders.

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

- NP-hardness of coset decoding (MAJ-IMPORT-BMVT)

## Bottleneck

The hardness rests on the import; the identification with coset decoding is definitional; what holds for graph-incidence d0 of declared cell complexes is not analysed.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-C15 claims PROVED_LEAN; audited status CONDITIONAL

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

- file: [atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean](../../../../../../atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean)
- sha256 (`bytes`): `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071`
- cited in: node.lean, record TFQ-1158
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json) (module `papers.core.majorana.lean4.MajoranaCore`): recorded sha256 `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `candidate_gauge_is_upper_bound` | yes | yes | yes | none | `#print axioms candidate_gauge_is_upper_bound` |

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

### Documents and data: `dag/derivations/28_majorana/tfq_1158_maj_phi1_syndrome_decoding.md`

- file: [dag/derivations/28_majorana/tfq_1158_maj_phi1_syndrome_decoding.md](../../../../../../dag/derivations/28_majorana/tfq_1158_maj_phi1_syndrome_decoding.md)
- sha256 (`lf-normalised`): `d806e9f644fdf1cc26de8f211cbce386f317c0f9c6c46bd8b622d3d18ca600d3`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1158
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-PHI1-SYNDROME-DECODING` `CONDITIONAL_ON_IMPORT`: [MAJ-PHI1-HAMMING-COSET](MAJ-PHI1-HAMMING-COSET.md) (DEFINITION), [MAJ-IMPORT-COSET-WEIGHT-NP-HARD](MAJ-IMPORT-COSET-WEIGHT-NP-HARD.md) (IMPORTED_ASSUMPTION)

Outgoing (1):

- `APP-R-MAJ-CAPPED-COSET-SEARCH` `COMPUTED`: [MAJ-CAPPED-COSET-SEARCH](MAJ-CAPPED-COSET-SEARCH.md) (COMPUTATIONALLY_CHECKED)
