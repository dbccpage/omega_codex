# DFM-JARLSKOG-QUARTET-INVARIANCE

Stage: [DRESSING_FIELD](../stages/DRESSING_FIELD.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For Gaussian rationals with |u_i| = |d_j| = 1, rephasing row i by u_i preserves v_ij conj(v_il), rephasing column j by d_j preserves v_ij conj(v_kj), and the quartet Q(v_ij, v_kl, v_il, v_kj) is unchanged when its two row-i entries are rephased by u_i.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 5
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

Invariance under the full U(1)^{N_g} x U(1)^{N_g} rephasing follows by composing single-vertex steps and is not written in Lean; Python checks all 9 plaquettes under one fixed rephasing.

## Source status

dag/derivations/24_dressing_field/ravera_dfm_dossier.md record DFM-P3.7-QUARTET claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean`

- file: [fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean)
- sha256 (`bytes`): `70687535990869370ddb6ec8b17a080e48992047692f26fbb478703b631c1cdf`
- cited in: node.lean, node.source, record TFQ-1125
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_dressing_field.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_dressing_field.json) (module `RaveraDfmFiniteToContinuum`): recorded sha256 `70687535990869370ddb6ec8b17a080e48992047692f26fbb478703b631c1cdf` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build RaveraDfmFiniteToContinuum`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `jarlskog_quartet_rephasing_dressing_invariance` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms jarlskog_quartet_rephasing_dressing_invariance` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/ravera_dfm.rs`

- file: [code/rust/src/qm/campaigns/ravera_dfm.rs](../../../../../../code/rust/src/qm/campaigns/ravera_dfm.rs)
- sha256 (`bytes`): `4b865159ebe5a6ab9cd60382784354719fe46dc71f3346e817fdaae8162f646f`
- cited in: node.rust, record TFQ-1125
- check: `cd code/rust && cargo test -p theory_of_finite_qm test_ckm_jarlskog_bipartite_dfm_control`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `test_ckm_jarlskog_bipartite_dfm_control` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm test_ckm_jarlskog_bipartite_dfm_control` |

- counts toward the grade: yes

### Rust: `code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs`

- file: [code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs)
- sha256 (`bytes`): `f74b791e64fb93a1810ae81005d8e9dd26b34ba99bee2eb1c4a925b0b0c1bb14`
- cited in: node.source, record TFQ-1125

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `pillar7` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/tests/tfqm/ravera_dfm/dossier.rs`

- file: [code/rust/tests/tfqm/ravera_dfm/dossier.rs](../../../../../../../../code/rust/tests/tfqm/ravera_dfm/dossier.rs)
- sha256 (`bytes`): `166bd33e5e228790c9a5c330973186b71da81ec74a0a7c3f9fa9f298be7ccd34`
- cited in: record TFQ-1125
- check: `cd code/rust && cargo test -p tfqm_ravera_dfm dossier_matches_recorded_evidence`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `dossier_matches_recorded_evidence` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_ravera_dfm dossier_matches_recorded_evidence` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/ravera_dfm_dossier.md`

- file: [dag/derivations/24_dressing_field/ravera_dfm_dossier.md](../../../../../../24_dressing_field/ravera_dfm_dossier.md)
- sha256 (`lf-normalised`): `ac8f5800627f3354d9d3c4f3e4f9bcfcb446516459a51f7bbbccba8ad4930496`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/tfq_1125_dfm_jarlskog_quartet_invariance.md`

- file: [dag/derivations/24_dressing_field/tfq_1125_dfm_jarlskog_quartet_invariance.md](../../../../../../dag/derivations/24_dressing_field/tfq_1125_dfm_jarlskog_quartet_invariance.md)
- sha256 (`lf-normalised`): `03623900edde0bb1672d4b97e6c1ad8e3cbc618b8af5ff261690da8d3ff0a36e`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1125
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-DFM-JARLSKOG-QUARTET-INVARIANCE` `DERIVED_LEAN`: [DFM-CKM-BIPARTITE-REPHASING](DFM-CKM-BIPARTITE-REPHASING.md) (DEFINITION)

Outgoing (2):

- `APP-R-DFM-CABIBBO-CP-PHASE-ZERO` `DERIVED_LEAN`: [DFM-CABIBBO-CP-PHASE-ZERO](DFM-CABIBBO-CP-PHASE-ZERO.md) (PROVED_LEAN)
- `APP-R-DFM-JARLSKOG-PYTHAGOREAN-WITNESS` `COMPUTED`: [DFM-JARLSKOG-PYTHAGOREAN-WITNESS](DFM-JARLSKOG-PYTHAGOREAN-WITNESS.md) (COMPUTATIONALLY_CHECKED)
