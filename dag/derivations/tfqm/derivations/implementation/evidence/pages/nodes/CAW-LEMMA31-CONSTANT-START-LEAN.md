# CAW-LEMMA31-CONSTANT-START-LEAN

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> In any commutative ring with derivations Dt, Dx, with u = 1 + c x t^2, u*ui = 1, m*mi = 1, c and lambda constant, Dt t = 1, Dx t = 0, Dt x = 0, Dx x = 1, 2 m c = 3 lambda and 2 V = -2 lambda x^3 - 9 lambda^2 t^2 x^4 mi: (a) phi = lambda t x^3 and the amplitude ui satisfy the classical Hamilton-Jacobi and continuity equations; (b) with I*I = -1, h*hi = 1, Dx I = Dx hi = 0 and the phase laws for E, the doubled Schrodinger residual is S\[ui E\] = 2 h^2 mi c^2 t^4 ui^3 E; (c) it is not zero whenever 48 c^2 is not zero and E is invertible. This is the second counterexample of CAW-LEMMA-3-1-AS-STATED, kernel-checked. The value 18/125 at x = t = m = hbar = lambda = 1 (undoubled) follows from (b) by arithmetic and is not stated in Lean.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

G-MODEL2 (open, layer CS): ui and E are ring elements with supplied laws standing for 1/(1 + c x t^2) and exp(i lambda t x^3/hbar); the region 1 + c x t^2 \> 0 and the initial data a(x,0) = 1, phi(x,0) = 0 are not expressed in an abstract derivation ring. Over a ring where 48 c^2 is zero the nonzero statement can fail; over a Q-algebra it is the same as c^2 not zero, and over a field of characteristic 0 the same as c not zero. Ledger: dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json.

## Source status

lean4/ClassicalActionCounterexamples.lean compiled with Lean 4.35.0 (Lean core only); cs_classical_equations, cs_residual and cs_residual_ne_zero report only propext, Classical.choice and Quot.sound. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/ClassicalActionCounterexamples.lean`

- file: [lean4/ClassicalActionCounterexamples.lean](../../../../../../lean4/ClassicalActionCounterexamples.lean)
- sha256 (`bytes`): `633c75311241f8618e59a3b8beb1095aaab7ad7d3d50b707d357d67330e3fe70`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/least_action_lean_replay.json (ClassicalActionCounterexamples), record TFQ-2651
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `ClassicalActionCounterexamples`): recorded sha256 `633c75311241f8618e59a3b8beb1095aaab7ad7d3d50b707d357d67330e3fe70` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `ClassicalActionCounterexamples`): recorded sha256 `633c75311241f8618e59a3b8beb1095aaab7ad7d3d50b707d357d67330e3fe70` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ClassicalActionCounterexamples`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ClassicalActionCounterexamples.cs_classical_equations` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionCounterexamples.cs_classical_equations` |
| `ClassicalActionCounterexamples.cs_residual` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionCounterexamples.cs_residual` |
| `ClassicalActionCounterexamples.cs_residual_ne_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionCounterexamples.cs_residual_ne_zero` |

- counts toward the grade: yes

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

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2651_caw_lemma31_constant_start_lean.md`

- file: [dag/derivations/20_continuum_interface/tfq_2651_caw_lemma31_constant_start_lean.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2651_caw_lemma31_constant_start_lean.md)
- sha256 (`lf-normalised`): `88f69ce186ac2400852359d703ea20a1edd8e64287f8b3aabd89e53d98e771e3`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2651
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/lean_receipts/least_action_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json)
- sha256 (`lf-normalised`): `b6756a2ddbb905122d7b48aac6c6795689055af955801f89c1e3b0e87993413a`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-LEMMA31-CONSTANT-START-LEAN` `DERIVED_LEAN`: [CAW-LEMMA-3-1-AS-STATED](CAW-LEMMA-3-1-AS-STATED.md) (REFUTED)

Outgoing (0):

