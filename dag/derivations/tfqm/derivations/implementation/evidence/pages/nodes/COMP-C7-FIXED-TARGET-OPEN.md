# COMP-C7-FIXED-TARGET-OPEN

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `OPEN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Adding erasing rules so that every halting word reduces to one fixed word should make Reach to that fixed word undecidable; this is not proved here.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Still open: Reach of the extended rule set R0 prime from startWord x to one fixed target word exactly when univFun x is defined.

## Source status

dag/derivations/29_computation/genesis_to_universal_computation.md record COMP-C7d claims OPEN; audited status OPEN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/ProofChecks/ComputationC7FixedTargetOpen.lean`

- file: [fm/lean/ProofChecks/ComputationC7FixedTargetOpen.lean](../../../../../../lean4/ComputationC7FixedTargetOpen.lean)
- sha256 (`bytes`): `35f492eef55f3248c60df305f6ce55e0803625af848fc4a4caa196a667e2afe0`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_comp-c7-fixed-target-open_lean_replay.json (ComputationC7FixedTargetOpen), receipt dag/derivations/evidence/lean_receipts/pr_369_review_replay.json (ComputationC7FixedTargetOpen), record TFQ-1311
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_comp-c7-fixed-target-open_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_comp-c7-fixed-target-open_lean_replay.json) (module `ComputationC7FixedTargetOpen`): recorded sha256 `35f492eef55f3248c60df305f6ce55e0803625af848fc4a4caa196a667e2afe0` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/pr_369_review_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr_369_review_replay.json) (module `ComputationC7FixedTargetOpen`): recorded sha256 `35f492eef55f3248c60df305f6ce55e0803625af848fc4a4caa196a667e2afe0` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build ComputationC7FixedTargetOpen`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `eraseOneToFixed` | yes | yes | yes | none | `#print axioms eraseOneToFixed` |
| `eraseTwoToFixed` | yes | yes | yes | none | `#print axioms eraseTwoToFixed` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/genesis_to_universal_computation.md`

- file: [dag/derivations/29_computation/genesis_to_universal_computation.md](../../../../../../dag/derivations/29_computation/genesis_to_universal_computation.md)
- sha256 (`lf-normalised`): `169f6c039bf32feb2861178b7cd6ebf5b97e3e55734a5d473f8ad52a9fef8616`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1311_comp_c7_fixed_target_open.md`

- file: [dag/derivations/29_computation/tfq_1311_comp_c7_fixed_target_open.md](../../../../../../dag/derivations/29_computation/tfq_1311_comp_c7_fixed_target_open.md)
- sha256 (`lf-normalised`): `0a5214ff53b59d5288a69ae287bd501a6dc36fe64c1636dc26607ee3f05bb72b`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1311
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-COMP-C7-FIXED-TARGET-OPEN` `GAP_NO_DERIVATION`: [COMP-C7-NF-REACH-UNDECIDABLE](COMP-C7-NF-REACH-UNDECIDABLE.md) (PROVED_LEAN)

Outgoing (0):

