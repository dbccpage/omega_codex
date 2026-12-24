# CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> If phi solves the Hamilton-Jacobi equation, rho = a^2 solves the continuity equation, and a, E, hbar and the mass are invertible, then a*E solves the Schrodinger equation if and only if Lap(a) = 0 (d_x d_x a = 0 in one dimension; the three-dimensional Laplacian in three dimensions). Under the two classical equations, a times the doubled Schrodinger residual equals hbar^2 m^-1 a Lap(a) E.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Same scope as CAW-SCHRODINGER-RESIDUAL-IDENTITY. Invertibility of a and E is assumed; zeros of the amplitude (nodes, caustics) are outside the statement.

## Source status

schrodinger_iff_amplitude_flat, schrodinger_iff_amplitude_harmonic3 and residual_under_classical_equations in ClassicalActionWave.lean, compiled 2026-11-11 with only propext, Classical.choice and Quot.sound.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Analysis/ClassicalActionWave.lean`

- file: [fm/lean/Math/Analysis/ClassicalActionWave.lean](../../../../../../../../fm/lean/Math/Analysis/ClassicalActionWave.lean)
- sha256 (`bytes`): `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json (ClassicalActionWave), record TFQ-2624
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ClassicalActionWave`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ClassicalActionWave.residual_under_classical_equations` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionWave.residual_under_classical_equations` |
| `ClassicalActionWave.schrodinger_iff_amplitude_flat` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionWave.schrodinger_iff_amplitude_flat` |
| `ClassicalActionWave.schrodinger_iff_amplitude_harmonic3` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionWave.schrodinger_iff_amplitude_harmonic3` |

- counts toward the grade: yes

### Python: `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py)
- sha256 (`bytes`): `1a0c9b4351707966f8f73fc30378e6a5f84657af7b40d65ba1738dd4c4ccf63c`
- cited in: node.source, record TFQ-2624
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2624_caw_exactness_iff_harmonic_amplitude.md`

- file: [dag/derivations/20_continuum_interface/tfq_2624_caw_exactness_iff_harmonic_amplitude.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2624_caw_exactness_iff_harmonic_amplitude.md)
- sha256 (`lf-normalised`): `e5234f9ad0e6cdb8418e54509ee4694d2cbd8b62491512e4e5d5c900d448231e`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2624
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/classical_action_wave/verification.json`

- file: [dag/derivations/evidence/classical_action_wave/verification.json](../../../../../../dag/derivations/evidence/classical_action_wave/verification.json)
- sha256 (`lf-normalised`): `f9ee03436eed1d5eaf378b55e2d7e987601e3f5f7c62e07533b5a89b789f5cf3`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-EXACTNESS-IFF-HARMONIC-AMPLITUDE` `DERIVED_LEAN`: [CAW-SCHRODINGER-RESIDUAL-IDENTITY](CAW-SCHRODINGER-RESIDUAL-IDENTITY.md) (PROVED_LEAN)

Outgoing (4):

- `CAW-R-BRANCH-SUM-OF-EXACT-BRANCHES` `DERIVED_LEAN`: [CAW-BRANCH-SUM-OF-EXACT-BRANCHES](CAW-BRANCH-SUM-OF-EXACT-BRANCHES.md) (PROVED_LEAN)
- `CAW-R-KERNEL-RESTRICTED-CLAIM` `GAP_NO_DERIVATION`: [CAW-KERNEL-RESTRICTED-CLAIM](CAW-KERNEL-RESTRICTED-CLAIM.md) (OPEN)
- `CAW-R-LEMMA-3-1-AS-STATED` `COMPUTED`: [CAW-LEMMA-3-1-AS-STATED](CAW-LEMMA-3-1-AS-STATED.md) (REFUTED)
- `CAW-R-PAPER-EXAMPLES-HARMONIC-CLASS` `COMPUTED`: [CAW-PAPER-EXAMPLES-HARMONIC-CLASS](CAW-PAPER-EXAMPLES-HARMONIC-CLASS.md) (COMPUTATIONALLY_CHECKED)
