# [TFQ-2626] A finite sum of exact branch waves is exact

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `PROVED_LEAN`
> **DAG node**: `CAW-BRANCH-SUM-OF-EXACT-BRANCHES`
> **Parent record**: `TFQ-2624`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

The one-dimensional Schrodinger residual is additive over finite branch sums, so a finite sum of branch waves is exact if and only if the branch residuals sum to zero. In particular a finite sum of exact branches is exact. Nonzero branch residuals can cancel, so exactness of every branch is sufficient but not necessary for exactness of the sum: with V = 0 and phi = 0, the amplitudes 2 + cos x and 2 - cos x each satisfy both classical equations, have Schrodinger residuals -(hbar^2/2m) cos x and +(hbar^2/2m) cos x, and sum to the exact constant wave 4. Combined with CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE, the branch sum is exact whenever every branch amplitude is harmonic and both classical equations hold on every branch.

## Evidence

residual_add, residual_sum, branch_sum_solves and branch_sum_solves_iff in ClassicalActionWave.lean, compiled 2026-11-11 with only propext, Classical.choice and Quot.sound; the cancellation example is exact SymPy (branch_residuals_cancel in classical_action_wave_check.py). Revised 2026-11-11: the earlier converse (the sum is not exact when a branch is not) was false and is withdrawn.

Lean:

- `fm/lean/Math/Analysis/ClassicalActionWave.lean::ClassicalActionWave.residual_add`
- `fm/lean/Math/Analysis/ClassicalActionWave.lean::ClassicalActionWave.residual_sum`
- `fm/lean/Math/Analysis/ClassicalActionWave.lean::ClassicalActionWave.branch_sum_solves`
- `fm/lean/Math/Analysis/ClassicalActionWave.lean::ClassicalActionWave.branch_sum_solves_iff`

Exact checks:

- `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

## Limits

Finite sums only; the source also sums over continuous families (initial positions, turn rates), which needs integrals and convergence not formalized here.

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
