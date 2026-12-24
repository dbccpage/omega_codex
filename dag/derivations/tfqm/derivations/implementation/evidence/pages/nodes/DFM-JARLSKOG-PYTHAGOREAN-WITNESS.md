# DFM-JARLSKOG-PYTHAGOREAN-WITNESS

Stage: [DRESSING_FIELD](../stages/DRESSING_FIELD.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For the fixed 3x3 Gaussian-rational matrix with c_i = 3/5, s_i = 4/5 and e^{i delta} = i, the three rows have unit norm, rows 1 and 2 are orthogonal, and the plaquette imaginary parts are +-5184/78125, nonzero.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 1
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Full unitarity is not checked in Lean or Python (the external Rust asserts it); the instance is a chosen rational point, not measured CKM data.

## Source status

dag/derivations/24_dressing_field/ravera_dfm_dossier.md record DFM-P3.7-THREE-GEN claims PROVED_LEAN; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean`

- file: [fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean)
- sha256 (`bytes`): `70687535990869370ddb6ec8b17a080e48992047692f26fbb478703b631c1cdf`
- cited in: node.lean, node.source, record TFQ-1127
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_dressing_field.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_dressing_field.json) (module `RaveraDfmFiniteToContinuum`): recorded sha256 `70687535990869370ddb6ec8b17a080e48992047692f26fbb478703b631c1cdf` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build RaveraDfmFiniteToContinuum`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `three_gen_ckm_substantial_jarlskog_witness` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms three_gen_ckm_substantial_jarlskog_witness` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/ravera_dfm.rs`

- file: [code/rust/src/qm/campaigns/ravera_dfm.rs](../../../../../../code/rust/src/qm/campaigns/ravera_dfm.rs)
- sha256 (`bytes`): `4b865159ebe5a6ab9cd60382784354719fe46dc71f3346e817fdaae8162f646f`
- cited in: node.rust, record TFQ-1127
- check: `cd code/rust && cargo test -p theory_of_finite_qm test_ckm_jarlskog_bipartite_dfm_control`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `test_ckm_jarlskog_bipartite_dfm_control` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm test_ckm_jarlskog_bipartite_dfm_control` |

- counts toward the grade: yes

### Rust: `code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs`

- file: [code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs)
- sha256 (`bytes`): `f74b791e64fb93a1810ae81005d8e9dd26b34ba99bee2eb1c4a925b0b0c1bb14`
- cited in: node.source, record TFQ-1127

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `pillar7` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/ravera_dfm_dossier.md`

- file: [dag/derivations/24_dressing_field/ravera_dfm_dossier.md](../../../../../../24_dressing_field/ravera_dfm_dossier.md)
- sha256 (`lf-normalised`): `ac8f5800627f3354d9d3c4f3e4f9bcfcb446516459a51f7bbbccba8ad4930496`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/tfq_1127_dfm_jarlskog_pythagorean_witness.md`

- file: [dag/derivations/24_dressing_field/tfq_1127_dfm_jarlskog_pythagorean_witness.md](../../../../../../dag/derivations/24_dressing_field/tfq_1127_dfm_jarlskog_pythagorean_witness.md)
- sha256 (`lf-normalised`): `e2cff717411d25140e4d55181f5c9492f57bd596e938579bd66648da6e2f9687`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1127
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-DFM-JARLSKOG-PYTHAGOREAN-WITNESS` `COMPUTED`: [DFM-JARLSKOG-QUARTET-INVARIANCE](DFM-JARLSKOG-QUARTET-INVARIANCE.md) (PROVED_LEAN)

Outgoing (1):

- `APP-R-DFM-CKM-PHYSICS-FENCE` `GAP_NO_DERIVATION`: [DFM-CKM-PHYSICS-FENCE](DFM-CKM-PHYSICS-FENCE.md) (OPEN)
