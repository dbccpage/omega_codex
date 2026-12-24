# CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> In any commutative ring with derivations Dt, Dx, let G stand for exp(-x^2/4 sigma^2) through the law 2 Dx G = -(x si si) G, with sigma*si = 1, Dx si = 0, Dx x = 1 and Dt G = 0. Then (a) with phi = 0 and V = 0 the classical Hamilton-Jacobi and continuity residuals vanish for the amplitude G; (b) the doubled Schrodinger residual satisfies 4 S\[G\] = h^2 mi si^4 (x^2 - 2 sigma^2) G; (c) S\[G\] is not zero whenever 2 is not zero and h, m, sigma and G are invertible (h*hi = 1, m*mi = 1, G*Gi = 1). This is the first counterexample of CAW-LEMMA-3-1-AS-STATED, kernel-checked: both classical equations hold and the wave is not exact.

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

G-MODEL (open, layer CS): G is a ring element with the supplied derivative law; that a differential ring realizes exp(-x^2/4 sigma^2) with that law is admitted. A finite model satisfying every hypothesis is recorded in dag/derivations/overclaim/reviews/2026-11-11_least-action-mechanization.md (F_3\[x\]/(x^3), Dx = d/dx, Dt = 0, sigma = si = h = m = 1, G = 1 + 2x^2), so the hypotheses are consistent. The verdict concerns Lemma 3.1 as printed; Theorem 3.2 is not decided (CAW-KERNEL-RESTRICTED-CLAIM). Ledger: dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json.

## Source status

lean4/ClassicalActionCounterexamples.lean compiled with Lean 4.35.0 (Lean core only); gaussian_classical_equations, gaussian_residual and gaussian_residual_ne_zero report only propext, Classical.choice and Quot.sound. Receipt: dag/derivations/evidence/lean_receipts/least_action_lean_replay.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/ClassicalActionCounterexamples.lean`

- file: [lean4/ClassicalActionCounterexamples.lean](../../../../../../lean4/ClassicalActionCounterexamples.lean)
- sha256 (`bytes`): `633c75311241f8618e59a3b8beb1095aaab7ad7d3d50b707d357d67330e3fe70`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/least_action_lean_replay.json (ClassicalActionCounterexamples), record TFQ-2650
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `ClassicalActionCounterexamples`): recorded sha256 `633c75311241f8618e59a3b8beb1095aaab7ad7d3d50b707d357d67330e3fe70` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/least_action_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/least_action_lean_replay.json) (module `ClassicalActionCounterexamples`): recorded sha256 `633c75311241f8618e59a3b8beb1095aaab7ad7d3d50b707d357d67330e3fe70` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ClassicalActionCounterexamples`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ClassicalActionCounterexamples.gaussian_classical_equations` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionCounterexamples.gaussian_classical_equations` |
| `ClassicalActionCounterexamples.gaussian_residual` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionCounterexamples.gaussian_residual` |
| `ClassicalActionCounterexamples.gaussian_residual_ne_zero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionCounterexamples.gaussian_residual_ne_zero` |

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

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2650_caw_lemma31_gaussian_counterexample_lean.md`

- file: [dag/derivations/20_continuum_interface/tfq_2650_caw_lemma31_gaussian_counterexample_lean.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2650_caw_lemma31_gaussian_counterexample_lean.md)
- sha256 (`lf-normalised`): `9a5e818eb8e813ab609259b64f1ecd4e6c95f381a71342dec3839b8558127226`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2650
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

- `CAW-R-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN` `DERIVED_LEAN`: [CAW-LEMMA-3-1-AS-STATED](CAW-LEMMA-3-1-AS-STATED.md) (REFUTED)

Outgoing (0):

