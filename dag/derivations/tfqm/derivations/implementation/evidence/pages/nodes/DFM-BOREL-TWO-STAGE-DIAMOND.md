# DFM-BOREL-TWO-STAGE-DIAMOND

Stage: [DRESSING_FIELD](../stages/DRESSING_FIELD.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the diamond graph with one fixed tree, a pure-gauge B_2(Q) connection built from one rational vertex map is dressed to the identity on all 5 edges, and a connection with one chord multiplied by \[\[2,1\],\[0,3\]\] is dressed to the identity on tree edges and to a non-identity chord; stage-1 fields lie in N, stage-1 tree links are diagonal, and stage 2 reproduces the one-shot dressing.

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

Rooted-tree two-stage identities and the specified incidence operators are recorded at TFQ-0400. A 2-plaquette prism, and a criterion for a graph that does not supply a parent and a depth, stay outside TFQ-0400 and outside TFQ-0016.

## Source status

dag/derivations/24_dressing_field/ravera_dfm_dossier.md record DFM-P3.2-TWO-STAGE claims PROVED_LEAN; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean`

- file: [fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean)
- sha256 (`bytes`): `70687535990869370ddb6ec8b17a080e48992047692f26fbb478703b631c1cdf`
- cited in: node.lean, record TFQ-1106
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_dressing_field.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_dressing_field.json) (module `RaveraDfmFiniteToContinuum`): recorded sha256 `70687535990869370ddb6ec8b17a080e48992047692f26fbb478703b631c1cdf` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build RaveraDfmFiniteToContinuum`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `spanning_tree_nonabelian_mat2_factorization` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms spanning_tree_nonabelian_mat2_factorization` |

- counts toward the grade: yes

### Rust: `code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs`

- file: [code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs)
- sha256 (`bytes`): `f74b791e64fb93a1810ae81005d8e9dd26b34ba99bee2eb1c4a925b0b0c1bb14`
- cited in: node.source, record TFQ-1106

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `pillar2` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/tests/tfqm/ravera_dfm/dossier.rs`

- file: [code/rust/tests/tfqm/ravera_dfm/dossier.rs](../../../../../../../../code/rust/tests/tfqm/ravera_dfm/dossier.rs)
- sha256 (`bytes`): `166bd33e5e228790c9a5c330973186b71da81ec74a0a7c3f9fa9f298be7ccd34`
- cited in: record TFQ-1106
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

### Documents and data: `dag/derivations/24_dressing_field/tfq_1106_dfm_borel_two_stage_diamond.md`

- file: [dag/derivations/24_dressing_field/tfq_1106_dfm_borel_two_stage_diamond.md](../../../../../../dag/derivations/24_dressing_field/tfq_1106_dfm_borel_two_stage_diamond.md)
- sha256 (`lf-normalised`): `e13437925b0b3d11960dc9a76a541520e7a9090a8ca55d3b05411361905ca788`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1106
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-DFM-BOREL-TWO-STAGE-DIAMOND` `COMPUTED`: [DFM-BOREL-LEVI-FACTORIZATION](DFM-BOREL-LEVI-FACTORIZATION.md) (DEFINITION), [DFM-HIERARCHICAL-BOREL](DFM-HIERARCHICAL-BOREL.md) (PROVED_LEAN)

Outgoing (0):

