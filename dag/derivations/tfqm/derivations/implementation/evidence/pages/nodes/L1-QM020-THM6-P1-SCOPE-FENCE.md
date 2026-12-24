# L1-QM020-THM6-P1-SCOPE-FENCE

Stage: [L1_TO_L2](../stages/L1_TO_L2.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Additive sector weights alone do not force the quadratic Born form. One exact example witnesses this: the normalized readouts P_p(c)_i = |c_i|^p / sum_j |c_j|^p for p = 2 and p = 4 are both nonnegative, normalized and additive over sets of outcomes; they agree at (1,0) and (1,1) and differ at (1,2), where P_2 = (1/5, 4/5) and P_4 = (1/17, 16/17). This is a scope statement checked by exact computation, not a Lean theorem.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

- `computational_no_runnable_test`: 0 in-repo Rust or Python symbol(s) cited, none a test. COMPUTATIONALLY_CHECKED with no in-repo runnable Rust or Python test cited.

## Imported structure

None recorded.

## Bottleneck

Lean checks two numerical identities, 1^2 + 0^2 = 1^4 + 0^4 and (1^2 + 1^2)^2 != 1^4 + 1^4, which compare unnormalized sums only. Neither shows the normalized rules disagreeing: at (1,1) both normalized readouts are (1/2, 1/2). The disagreement at (1,2) is checked by exact computation (atlas/ANA-300-TFQM/code/rust/review_controls.rs), not in Lean. That the quartic rule is a normalized map with the same additive structure is a native check.

## Source status

Thm 6 Part 1 PROVEN / SCOPE FENCE; finite_qm audit: cited Lean declaration 'was a True stub'

## Review

- PFP review: [dag/derivations/evidence/results/L1-QM020-THM6-P1-SCOPE-FENCE/reviews/20261020_born_boundary_audit/delivery_review_result.json](../../../../../../dag/derivations/evidence/results/L1-QM020-THM6-P1-SCOPE-FENCE/reviews/20261020_born_boundary_audit/delivery_review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `status_lowered`; prior status `PROVED_LEAN`; qualifies for E4: no.
  - narrowest claim: Two exact positive normalized atom maps and additive cell controls, with a concrete disagreement and normalization identity in Lean.
  - does not support: Specify and prove additional frame/affinity/phase hypotheses for uniqueness. Finite cell additivity alone is insufficient.
  - next test: Specify and prove additional frame/affinity/phase hypotheses for uniqueness. Finite cell additivity alone is insufficient.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/BornPairingBoundary.lean`

- file: [fm/lean/Sciences/Physics/Quantum/BornPairingBoundary.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/BornPairingBoundary.lean)
- sha256 (`bytes`): `1a25c045a339b3b72e372dec8ea59683a40558820e302ab6f44bd0d8b518ee29`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_l1_to_l2.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_l1_to_l2.json) (module `BornPairingBoundary`): recorded sha256 `1a25c045a339b3b72e372dec8ea59683a40558820e302ab6f44bd0d8b518ee29` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornPairingBoundary`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `born_nonuniqueness_open` | yes | yes | yes | none | `#print axioms born_nonuniqueness_open` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/QuantumInfo/BornRedundancy.lean`

- file: [fm/lean/Math/QuantumInfo/BornRedundancy.lean](../../../../../../../../fm/lean/Math/QuantumInfo/BornRedundancy.lean)
- sha256 (`bytes`): `8868c1ceab52414128cac38a298bd28ca9cfc723613053c01ee90f23933b830b`
- cited in: record TFQ-0305
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_l1_to_l2.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_l1_to_l2.json) (module `BornRedundancy`): recorded sha256 `8868c1ceab52414128cac38a298bd28ca9cfc723613053c01ee90f23933b830b` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornRedundancy`
- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.qm020_thm6_p1_scope_fence` | yes | yes | yes | none | `#print axioms QuantumMechanics.DerivationDagQMClosure.qm020_thm6_p1_scope_fence` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/claims/claim_ledger.yaml`

- file: [atlas/archive/finite_quantum_mechanics/claims/claim_ledger.yaml](../../../../../../atlas/archive/finite_quantum_mechanics/claims/claim_ledger.yaml)
- sha256 (`lf-normalised`): `0d891e04d6b8ff46e95360a919f7c2a64074a2d4f9732a2e481f868e41c385a7`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/08_l1_to_l2/tfq_0305_sector_weights_do_not_force_the_quadratic_form.md`

- file: [dag/derivations/08_l1_to_l2/tfq_0305_sector_weights_do_not_force_the_quadratic_form.md](../../../../../../08_l1_to_l2/tfq_0305_sector_weights_do_not_force_the_quadratic_form.md)
- sha256 (`lf-normalised`): `1b23044516003f6168f4ef737e002eb06be9dbdd0c76732864ff41c6b86f4022`
- generated view: listed, not counted
- cited in: record TFQ-0305
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_l1_to_l2_bridges_and_ladder_witness`
- `external:sha256:8534bf2948b65ab72605a33c219105f09458247c00aa57acc8beb275df568d27:768`
- `external:sha256:c8f020f9abf33d6d86e8630fd8f9d3da0bb1db91835d6dfcbe56cfa4709cad7e`

## Absences recorded by the TFQ records

- TFQ-0305 python: no local python twin located for atlas/quantum_foundations/_code/qm_020/code/qm_020_born_normalization_and_conditional_hilbert_lift_core.py

## Routes

Incoming (1):

- `L1-R-THM6-P1` `COMPUTED`: [L1-QM020-THM1-DIRECT-NORMALIZATION](L1-QM020-THM1-DIRECT-NORMALIZATION.md) (PROVED_LEAN), [L1-QM020-THM2A-L1-ADDITIVITY-DEFECT](L1-QM020-THM2A-L1-ADDITIVITY-DEFECT.md) (PROVED_LEAN)

Outgoing (1):

- `L1-R-BORN-PAIRING-BOUNDARY` `COMPUTED`: [L1-QM122-BORN-PAIRING-NONUNIQUE](L1-QM122-BORN-PAIRING-NONUNIQUE.md) (COMPUTATIONALLY_CHECKED)
