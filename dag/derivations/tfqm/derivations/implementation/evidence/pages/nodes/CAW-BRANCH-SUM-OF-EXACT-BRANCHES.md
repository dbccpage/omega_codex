# CAW-BRANCH-SUM-OF-EXACT-BRANCHES

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The one-dimensional Schrodinger residual is additive over finite branch sums, so a finite sum of branch waves is exact if and only if the branch residuals sum to zero. In particular a finite sum of exact branches is exact. Nonzero branch residuals can cancel, so exactness of every branch is sufficient but not necessary for exactness of the sum: with V = 0 and phi = 0, the amplitudes 2 + cos x and 2 - cos x each satisfy both classical equations, have Schrodinger residuals -(hbar^2/2m) cos x and +(hbar^2/2m) cos x, and sum to the exact constant wave 4. Combined with CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE, the branch sum is exact whenever every branch amplitude is harmonic and both classical equations hold on every branch.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 4
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Finite sums only; the source also sums over continuous families (initial positions, turn rates), which needs integrals and convergence not formalized here.

## Source status

residual_add, residual_sum, branch_sum_solves and branch_sum_solves_iff in ClassicalActionWave.lean, compiled 2026-11-11 with only propext, Classical.choice and Quot.sound; the cancellation example is exact SymPy (branch_residuals_cancel in classical_action_wave_check.py). Revised 2026-11-11: the earlier converse (the sum is not exact when a branch is not) was false and is withdrawn.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Analysis/ClassicalActionWave.lean`

- file: [fm/lean/Math/Analysis/ClassicalActionWave.lean](../../../../../../../../fm/lean/Math/Analysis/ClassicalActionWave.lean)
- sha256 (`bytes`): `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json (ClassicalActionWave), record TFQ-2626
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ClassicalActionWave`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ClassicalActionWave.branch_sum_solves` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionWave.branch_sum_solves` |
| `ClassicalActionWave.branch_sum_solves_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionWave.branch_sum_solves_iff` |
| `ClassicalActionWave.residual_add` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionWave.residual_add` |
| `ClassicalActionWave.residual_sum` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionWave.residual_sum` |

- counts toward the grade: yes

### Python: `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py)
- sha256 (`bytes`): `1a0c9b4351707966f8f73fc30378e6a5f84657af7b40d65ba1738dd4c4ccf63c`
- cited in: node.source, record TFQ-2626
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2626_caw_branch_sum_of_exact_branches.md`

- file: [dag/derivations/20_continuum_interface/tfq_2626_caw_branch_sum_of_exact_branches.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2626_caw_branch_sum_of_exact_branches.md)
- sha256 (`lf-normalised`): `cf2bd978d06391b0563a21449b85499fda1b1d5cf0bc9121ce5b573ab899c684`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2626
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

- `CAW-R-BRANCH-SUM-OF-EXACT-BRANCHES` `DERIVED_LEAN`: [CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE](CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE.md) (PROVED_LEAN)

Outgoing (0):

