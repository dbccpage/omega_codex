# DFM-CABIBBO-CP-PHASE-ZERO

Stage: [DRESSING_FIELD](../stages/DRESSING_FIELD.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For Gaussian rationals with v11 conj(v21) + v12 conj(v22) = 0, the quartet v11 v22 conj(v12) conj(v21) has imaginary part 0 and real part -|v12|^2 |v22|^2.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 1
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The physical reading (no CP phase for two generations) needs the full unitary 2x2 hypothesis set and the rephasing quotient.

## Source status

dag/derivations/24_dressing_field/ravera_dfm_dossier.md record DFM-P3.7-TWO-GEN claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean`

- file: [fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean](../../../../../../../../fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean)
- sha256 (`bytes`): `70687535990869370ddb6ec8b17a080e48992047692f26fbb478703b631c1cdf`
- cited in: node.lean, node.source, record TFQ-1126
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_dressing_field.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_dressing_field.json) (module `RaveraDfmFiniteToContinuum`): recorded sha256 `70687535990869370ddb6ec8b17a080e48992047692f26fbb478703b631c1cdf` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build RaveraDfmFiniteToContinuum`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `two_gen_cabibbo_artificial_cp_phase_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms two_gen_cabibbo_artificial_cp_phase_zero` |

- counts toward the grade: yes

### Rust: `code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs`

- file: [code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs)
- sha256 (`bytes`): `f74b791e64fb93a1810ae81005d8e9dd26b34ba99bee2eb1c4a925b0b0c1bb14`
- cited in: record TFQ-1126

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `pillar7` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/ravera_dfm_dossier.md`

- file: [dag/derivations/24_dressing_field/ravera_dfm_dossier.md](../../../../../../24_dressing_field/ravera_dfm_dossier.md)
- sha256 (`lf-normalised`): `ac8f5800627f3354d9d3c4f3e4f9bcfcb446516459a51f7bbbccba8ad4930496`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/tfq_1126_dfm_cabibbo_cp_phase_zero.md`

- file: [dag/derivations/24_dressing_field/tfq_1126_dfm_cabibbo_cp_phase_zero.md](../../../../../../dag/derivations/24_dressing_field/tfq_1126_dfm_cabibbo_cp_phase_zero.md)
- sha256 (`lf-normalised`): `d12aaa121c77982063c398b2d44dabd569c849c2479726154a27ab1bd0b57eb7`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1126
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-DFM-CABIBBO-CP-PHASE-ZERO` `DERIVED_LEAN`: [DFM-JARLSKOG-QUARTET-INVARIANCE](DFM-JARLSKOG-QUARTET-INVARIANCE.md) (PROVED_LEAN)

Outgoing (0):

