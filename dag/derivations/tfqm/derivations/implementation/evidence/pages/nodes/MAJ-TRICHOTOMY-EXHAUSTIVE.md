# MAJ-TRICHOTOMY-EXHAUSTIVE

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `PROVED_PROSE`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Since im d0 is contained in ker d1, C1 is the disjoint union of im d0, ker d1 minus im d0, and C1 minus ker d1, so each residual carries exactly one of the three labels.

## Grade

Evidence grade **E1** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite a Lean, Rust or Python symbol that exists in an in-repo file

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

A Lean exhaustiveness lemma (a classical case split on d1 w = 0 and on membership in im d0) is absent from MajoranaCore.lean.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-THM-TRICHOTOMY-EXHAUSTIVE claims PROVED_LEAN; audited status PROVED_PROSE

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem.md)
- sha256 (`lf-normalised`): `2f55c0f24f87388cfa9d7a4a7d832f34c0fa30b857d344811f4336f634c1684b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/28_majorana/tfq_1142_maj_trichotomy_exhaustive.md`

- file: [dag/derivations/28_majorana/tfq_1142_maj_trichotomy_exhaustive.md](../../../../../../dag/derivations/28_majorana/tfq_1142_maj_trichotomy_exhaustive.md)
- sha256 (`lf-normalised`): `5283288059d781ff90f1ebd65b35e40e5bcb0bb27b371c973434ee879a9d4fe4`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1142
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-TRICHOTOMY-EXHAUSTIVE` `DERIVED_PROSE`: [MAJ-TRICHOTOMY-PAIRWISE-EXCLUSION](MAJ-TRICHOTOMY-PAIRWISE-EXCLUSION.md) (PROVED_LEAN)

Outgoing (2):

- `APP-R-MAJ-TORUS-2X2-WORKED-GRID` `COMPUTED`: [MAJ-TORUS-2X2-WORKED-GRID](MAJ-TORUS-2X2-WORKED-GRID.md) (COMPUTATIONALLY_CHECKED)
- `APP-R-MAJ-TRICHOTOMY-ELIMINATION-DECISION` `DERIVED_PROSE`: [MAJ-TRICHOTOMY-ELIMINATION-DECISION](MAJ-TRICHOTOMY-ELIMINATION-DECISION.md) (PROVED_PROSE)
