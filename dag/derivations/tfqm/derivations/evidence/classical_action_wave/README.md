# Classical-action wave evidence

**AuthorityEffect:** None.

This directory accompanies the `CAW-*` nodes of `dag/derivation_dag.json` and the [TFQ-2622 note](../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md), which records W. Lohmiller and J.-J. Slotine, "On computing quantum waves exactly from classical action", Proc. R. Soc. A 482: 20250413 (2026).

- `verify.py` compiles `fm/lean/Math/Analysis/ClassicalActionWave.lean` (Lean core only, no Mathlib), audits the axioms of its 9 theorems, runs the exact SymPy check, and writes `verification.json` and `../lean_receipts/classical_action_wave_lean_replay.json`. It hashes every input before running, runs Lean and SymPy on a private snapshot of those bytes, re-hashes the snapshot and the working tree afterwards, and refuses with `SourceChangedDuringVerification` (exit 2, no receipt written) if anything changed. A failed verification writes no receipt either.
- `checks/test_verify_input_binding.py` (pytest) stubs the compiler and checks the refusals: a working-tree edit after compilation, an edit of the snapshot, a failed compile; and that an unchanged run binds the receipt to the first read.
- `checks/classical_action_wave_check.py` imports no repository code and uses exact symbolic arithmetic only. It checks the residual identity on arbitrary functions, the examples where the construction is exact, the counterexamples (Gaussian ensemble, a stationary outgoing radial ansatz in 2D, and a local classical evolution that starts from constant amplitude and zero phase), the exact free 2D kernel, an exact branch in a nonquadratic potential, two non-exact branches whose residuals cancel, the printed matching conditions of Example 3.8, the reflection branches of Example 3.7, and the quaternion chain rule.
- `checks/gaussian_normalised_counterexample_check.py` imports no repository code and uses exact symbolic arithmetic only. It checks the Gaussian counterexample to Lemma 3.1 on the density of integral 1: the integral, both classical residuals, the closed form of the Schrödinger residual and that it is not zero, the path integral (2.6), the exact spreading solution, its density proved equal to the closed Gaussian form for all x and t, integral 1 at every t, the peak value, and the integral of an affine amplitude. It also checks the stationary oscillator Gaussian, two finite witnesses for the density coefficient, and two identities for an unspecified complex action in one and three dimensions (the second-derivative equation of arXiv:2609.14480 is the Schrödinger equation written for the action, and splits into the Hamilton-Jacobi equation with the quantum potential plus continuity), with two witnesses for their scope: the gradient square is complex bilinear (a conjugated square fails on the oscillator ground state), and a nowhere-zero wave need not have a single-valued action (x + i y off the axis). The Gaussian checks of `classical_action_wave_check.py` use the amplitude without its normalizing constant. `verify.py` does not run this file. Its own record is `gaussian_normalised_counterexample_receipt.json`, written by `--write-receipt`: the SHA-256 of the script bytes (line endings normalised to LF), the pinned list of 20 check names, and each result. `--check-receipt` reruns the checks and reports whether that record is current. The record binds this script and its output only.

What is shown: the Schrödinger residual of `sqrt(rho) exp(i phi / hbar)` equals the Hamilton–Jacobi and continuity residuals plus `hbar^2 m^-1 sqrt(rho) Lap sqrt(rho)` times the phase, so under both classical equations the wave is exact if and only if `Lap sqrt(rho) = 0`.

What is not shown: no real-analysis instance in Lean (the ring, derivations and phase-factor law are supplied); the counterexamples are SymPy witnesses on explicit functions; the relativistic, spinor and Coulomb parts of the paper are not formalized.

## Reproduce

```
python evidence/classical_action_wave/verify.py --lean-bin PATH/TO/lean
python -I evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py --check-receipt evidence/classical_action_wave/gaussian_normalised_counterexample_receipt.json
```

Lean 4.35.0 (`lean4/lean-toolchain`) and SymPy are needed; Mathlib is not.
