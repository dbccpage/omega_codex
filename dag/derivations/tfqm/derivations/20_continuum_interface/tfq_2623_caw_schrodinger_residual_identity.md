# [TFQ-2623] Exact Schrodinger residual of the classical-action wave

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `PROVED_LEAN`
> **DAG node**: `CAW-SCHRODINGER-RESIDUAL-IDENTITY`
> **Parent record**: `TFQ-2622`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

In any commutative ring with derivations d_t, d_x (and d_y, d_z), with I*I = -1, h*hi = 1, constants I and hi, and a phase factor E obeying dE = I*hi*(d phi)*E for each derivation, the wave a*E satisfies a * S[aE] = E * (I*h*C - a^2*H + h^2*mi*a*Lap(a)), where S is twice the Schrodinger residual i h d_t psi + (h^2/2m) Lap psi - V psi, H is twice the Hamilton-Jacobi residual, C is the continuity residual of rho = a^2, mi is the inverse mass, and Lap is d_x d_x (one dimension) or d_x d_x + d_y d_y + d_z d_z (three dimensions, constant isotropic mass).

## Evidence

ClassicalActionWave.lean compiled with Lean 4.35.0 (Lean core only) on 2026-11-11; residual_identity and residual_identity3 report only propext, Classical.choice and Quot.sound; the exact SymPy check confirms the identity for arbitrary functions a, phi, V. Receipt: dag/derivations/evidence/classical_action_wave/verification.json.

Lean:

- `fm/lean/Math/Analysis/ClassicalActionWave.lean::ClassicalActionWave.residual_identity`
- `fm/lean/Math/Analysis/ClassicalActionWave.lean::ClassicalActionWave.residual_identity3`

Exact checks:

- `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

## Limits

No vector potential and no position-dependent metric M(x); exp is not constructed, only its derivative law is supplied. The identity contradicts the step in the proof of Lemma 3.1 that treats rho_j as having no x-dependence.

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
