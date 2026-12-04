# COMP-C7-ENCODED-INSTANCE-REDUCTION

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `CONDITIONAL`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> If the mark type has a Primcodable structure and startWord is computable, the normal-form reachability problem on words of the fixed regime is not a computable predicate.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- Primcodable structure on the mark type and Computable startWord (open lemma startWord_computable)

## Bottleneck

The antecedent is a Primcodable instance for Sym G1 (TM1to0.Λ' M1) and Computable startWord. That antecedent is not constructed in this module. The standing claim is the implication from that antecedent to non-computability of the word predicate for Rules M0.

## Source status

dag/derivations/29_computation/genesis_to_universal_computation.md record COMP-C7c claims CONDITIONAL; audited status CONDITIONAL

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Computation/ComputationC7EncodedInstanceReduction.lean`

- file: [fm/lean/Math/Computation/ComputationC7EncodedInstanceReduction.lean](../../../../../../lean4/ComputationC7EncodedInstanceReduction.lean)
- sha256 (`bytes`): `c7a37ac4d24f1a178f6ae1ae0811456eae15ca35a69ac6ea35b3dd263962f284`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/campaign_comp-c7-encoded-instance-reduction_lean_replay.json (ComputationC7EncodedInstanceReduction), receipt dag/derivations/evidence/lean_receipts/pr_384_round2_replay.json (ComputationC7EncodedInstanceReduction), record TFQ-1310
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_comp-c7-encoded-instance-reduction_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_comp-c7-encoded-instance-reduction_lean_replay.json) (module `ComputationC7EncodedInstanceReduction`): recorded sha256 `c7a37ac4d24f1a178f6ae1ae0811456eae15ca35a69ac6ea35b3dd263962f284` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/pr_384_round2_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr_384_round2_replay.json) (module `ComputationC7EncodedInstanceReduction`): recorded sha256 `c7a37ac4d24f1a178f6ae1ae0811456eae15ca35a69ac6ea35b3dd263962f284` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ComputationC7EncodedInstanceReduction`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ComputationC7EncodedInstanceReduction.encoded_instance_reduction` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ComputationC7EncodedInstanceReduction.encoded_instance_reduction` |

- counts toward the grade: yes

### Lean: `fm/lean/Studies/GenesisCompUniv.lean`

- file: [fm/lean/Studies/GenesisCompUniv.lean](../../../../../../lean4/GenesisCompUniv.lean)
- sha256 (`bytes`): `966d60cf259d7c22f275e13ab58dd6d027330f6ae146536eb68a97ddb97620f3`
- cited in: node.lean, node.source, record TFQ-1310
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `GenesisCompUniv`): recorded sha256 `966d60cf259d7c22f275e13ab58dd6d027330f6ae146536eb68a97ddb97620f3` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GenesisCompUniv`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `reach_problem_not_computable` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms reach_problem_not_computable` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/genesis_to_universal_computation.md`

- file: [dag/derivations/29_computation/genesis_to_universal_computation.md](../../../../../../dag/derivations/29_computation/genesis_to_universal_computation.md)
- sha256 (`lf-normalised`): `169f6c039bf32feb2861178b7cd6ebf5b97e3e55734a5d473f8ad52a9fef8616`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1310_comp_c7_encoded_instance_reduction.md`

- file: [dag/derivations/29_computation/tfq_1310_comp_c7_encoded_instance_reduction.md](../../../../../../dag/derivations/29_computation/tfq_1310_comp_c7_encoded_instance_reduction.md)
- sha256 (`lf-normalised`): `dbf14eb020b31a240263230a8698f43b16e62d4e3c38e1a25a0eb49305dce2dc`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1310
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-COMP-C7-ENCODED-INSTANCE-REDUCTION` `CONDITIONAL_ON_IMPORT`: [COMP-C7-NF-REACH-UNDECIDABLE](COMP-C7-NF-REACH-UNDECIDABLE.md) (PROVED_LEAN)

Outgoing (0):

