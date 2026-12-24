# VAR-WAVE-EXACT-WITH-Q-LEAN

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> In the same ring setting, with I*I = -1, h*hi = 1, Dx I = Dx hi = 0, the phase laws Dt E = I hi (Dt phi) E and Dx E = I hi (Dx phi) E, a*ai = 1, Dx k = 0 and 8 k = h^2 mi: (1) if the doubled Hamilton-Jacobi residual with Q added vanishes (H + 2 fisherEL = 0) and the continuity residual vanishes, the doubled Schrodinger residual of a*E is zero; (2) if instead the classical equations hold (H = 0 and C = 0), the doubled Schrodinger residual of a*E equals -2 fisherEL (a*E), read as -2 Q a E through VAR-FISHER-EL-IS-Q-LEAN. Both are proved in one dimension and in three dimensions (constant isotropic mass). So the wave sqrt(rho) exp(i phi/hbar) is exact when Q is put back into Hamilton-Jacobi, and without it the defect is exactly -2 fisherEL (a E), the hand-written Euler-Lagrange expression of the Fisher term, the term CAW-SCHRODINGER-RESIDUAL-IDENTITY shows the classical-action construction drops.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 4
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

F-EL (open, layer CS): fisherEL is the Euler-Lagrange formula written out by hand; that it is the variation of the Fisher integral is admitted (VAR-FISHER-EL-IS-Q-LEAN). Proved as implications from the stated equations, not as hypothesis-free identities. Two dimensions is not stated (it would follow from the three-dimensional theorem with a zero derivation; not written). exp(i phi/hbar) enters only through its derivative law; rho has no zeros (F-RING). Ledger: dag/derivations/evidence/least_action/variety_fisher/admissions.json.

## Source status

lean4/VarietyFisher.lean compiled with Lean 4.35.0 (Lean core only); wave_exact_with_q, wave_exact_with_q3, residual_is_minus_q and residual_is_minus_q3 report only propext, Classical.choice and Quot.sound. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Analysis/ClassicalActionWave.lean`

- file: [fm/lean/Math/Analysis/ClassicalActionWave.lean](../../../../../../../../fm/lean/Math/Analysis/ClassicalActionWave.lean)
- sha256 (`bytes`): `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb`
- cited in: node.source
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ClassicalActionWave`
- counts toward the grade: yes

### Lean: `lean4/VarietyFisher.lean`

- file: [lean4/VarietyFisher.lean](../../../../../../lean4/VarietyFisher.lean)
- sha256 (`bytes`): `61bef10822a5ba91973da47fa96abc069a75fa416bcdd77d12e6039d6c1a1bd6`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/least_action_lean_replay.json (VarietyFisher), record TFQ-2649
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `VarietyFisher`): recorded sha256 `61bef10822a5ba91973da47fa96abc069a75fa416bcdd77d12e6039d6c1a1bd6` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `VarietyFisher`): recorded sha256 `61bef10822a5ba91973da47fa96abc069a75fa416bcdd77d12e6039d6c1a1bd6` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build VarietyFisher`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `VarietyFisher.residual_is_minus_q` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyFisher.residual_is_minus_q` |
| `VarietyFisher.residual_is_minus_q3` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyFisher.residual_is_minus_q3` |
| `VarietyFisher.wave_exact_with_q` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyFisher.wave_exact_with_q` |
| `VarietyFisher.wave_exact_with_q3` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms VarietyFisher.wave_exact_with_q3` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2649_var_wave_exact_with_q_lean.md`

- file: [dag/derivations/20_continuum_interface/tfq_2649_var_wave_exact_with_q_lean.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2649_var_wave_exact_with_q_lean.md)
- sha256 (`lf-normalised`): `3e75cbf8a87b3f7a51c7e62e20d5748bf2cdbe29b53a857c506aa0170a3f314e`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2649
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/lean_receipts/least_action_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json)
- sha256 (`lf-normalised`): `b6756a2ddbb905122d7b48aac6c6795689055af955801f89c1e3b0e87993413a`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:1506.02938`
- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `VAR-R-WAVE-EXACT-WITH-Q-LEAN` `DERIVED_LEAN`: [VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL](VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL.md) (COMPUTATIONALLY_CHECKED), [CAW-SCHRODINGER-RESIDUAL-IDENTITY](CAW-SCHRODINGER-RESIDUAL-IDENTITY.md) (PROVED_LEAN)

Outgoing (0):

