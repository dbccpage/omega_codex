# CAW-SCHRODINGER-RESIDUAL-IDENTITY

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> In any commutative ring with derivations d_t, d_x (and d_y, d_z), with I*I = -1, h*hi = 1, constants I and hi, and a phase factor E obeying dE = I*hi*(d phi)*E for each derivation, the wave a*E satisfies a * S\[aE\] = E * (I*h*C - a^2*H + h^2*mi*a*Lap(a)), where S is twice the Schrodinger residual i h d_t psi + (h^2/2m) Lap psi - V psi, H is twice the Hamilton-Jacobi residual, C is the continuity residual of rho = a^2, mi is the inverse mass, and Lap is d_x d_x (one dimension) or d_x d_x + d_y d_y + d_z d_z (three dimensions, constant isotropic mass).

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

No vector potential and no position-dependent metric M(x); exp is not constructed, only its derivative law is supplied. The identity contradicts the step in the proof of Lemma 3.1 that treats rho_j as having no x-dependence.

## Source status

ClassicalActionWave.lean compiled with Lean 4.35.0 (Lean core only) on 2026-11-11; residual_identity and residual_identity3 report only propext, Classical.choice and Quot.sound; the exact SymPy check confirms the identity for arbitrary functions a, phi, V. Receipt: dag/derivations/evidence/classical_action_wave/verification.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Analysis/ClassicalActionWave.lean`

- file: [fm/lean/Math/Analysis/ClassicalActionWave.lean](../../../../../../../../fm/lean/Math/Analysis/ClassicalActionWave.lean)
- sha256 (`bytes`): `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json (ClassicalActionWave), record TFQ-2623
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ClassicalActionWave`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ClassicalActionWave.residual_identity` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionWave.residual_identity` |
| `ClassicalActionWave.residual_identity3` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionWave.residual_identity3` |

- counts toward the grade: yes

### Python: `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py)
- sha256 (`bytes`): `1a0c9b4351707966f8f73fc30378e6a5f84657af7b40d65ba1738dd4c4ccf63c`
- cited in: node.source, record TFQ-2623
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2623_caw_schrodinger_residual_identity.md`

- file: [dag/derivations/20_continuum_interface/tfq_2623_caw_schrodinger_residual_identity.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2623_caw_schrodinger_residual_identity.md)
- sha256 (`lf-normalised`): `53de0aba11790e4939679f395daff16f9ac822babcbd314526fc7049e01a9b05`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2623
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

- `CAW-R-SCHRODINGER-RESIDUAL-IDENTITY` `DERIVED_LEAN`: [CAW-LOHMILLER-SLOTINE-2026-SOURCE](CAW-LOHMILLER-SLOTINE-2026-SOURCE.md) (SOURCE_RECORD)

Outgoing (5):

- `CAW-R-EXACTNESS-IFF-HARMONIC-AMPLITUDE` `DERIVED_LEAN`: [CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE](CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE.md) (PROVED_LEAN)
- `CAW-R-QUATERNION-ACTION-CHAIN-RULE` `COMPUTED`: [CAW-QUATERNION-ACTION-CHAIN-RULE](CAW-QUATERNION-ACTION-CHAIN-RULE.md) (REFUTED)
- `CAW-R-RELATIVISTIC-EXTENSIONS` `GAP_NO_DERIVATION`: [CAW-RELATIVISTIC-EXTENSIONS](CAW-RELATIVISTIC-EXTENSIONS.md) (OPEN)
- `VAR-R-FISHER-VARIATION-IS-BOHM-POTENTIAL` `COMPUTED`: [VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL](VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL.md) (COMPUTATIONALLY_CHECKED)
- `VAR-R-WAVE-EXACT-WITH-Q-LEAN` `DERIVED_LEAN`: [VAR-WAVE-EXACT-WITH-Q-LEAN](VAR-WAVE-EXACT-WITH-Q-LEAN.md) (PROVED_LEAN)
