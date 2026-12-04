# [TFQ-2624] The classical-action wave is exact iff its amplitude is harmonic

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `PROVED_LEAN`
> **DAG node**: `CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE`
> **Parent record**: `TFQ-2623`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

If phi solves the Hamilton-Jacobi equation, rho = a^2 solves the continuity equation, and a, E, hbar and the mass are invertible, then a*E solves the Schrodinger equation if and only if Lap(a) = 0 (d_x d_x a = 0 in one dimension; the three-dimensional Laplacian in three dimensions). Under the two classical equations, a times the doubled Schrodinger residual equals hbar^2 m^-1 a Lap(a) E.

## Evidence

schrodinger_iff_amplitude_flat, schrodinger_iff_amplitude_harmonic3 and residual_under_classical_equations in ClassicalActionWave.lean, compiled 2026-11-11 with only propext, Classical.choice and Quot.sound.

Lean:

- `fm/lean/Math/Analysis/ClassicalActionWave.lean::ClassicalActionWave.schrodinger_iff_amplitude_flat`
- `fm/lean/Math/Analysis/ClassicalActionWave.lean::ClassicalActionWave.schrodinger_iff_amplitude_harmonic3`
- `fm/lean/Math/Analysis/ClassicalActionWave.lean::ClassicalActionWave.residual_under_classical_equations`

Exact checks:

- `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

## Limits

Same scope as CAW-SCHRODINGER-RESIDUAL-IDENTITY. Invertibility of a and E is assumed; zeros of the amplitude (nodes, caustics) are outside the statement.

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
