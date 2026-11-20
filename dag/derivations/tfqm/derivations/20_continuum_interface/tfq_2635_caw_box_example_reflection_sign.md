# [TFQ-2635] Example 3.7: equal-amplitude reflection branches do not give the eigenfunctions

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `REFUTED`
> **DAG node**: `CAW-BOX-EXAMPLE-REFLECTION-SIGN`
> **Parent record**: `TFQ-2627`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

In Example 3.7 the four reflection branches (x - x0, x + x0, 2L - (x + x0), 2L - (x - x0)) carry the same constant amplitude sqrt(2/L)/(2i), and the sum is printed as sqrt(2/L) sum_k exp(-i E_k t/hbar) sin(pi k x0/L) sin(pi k x/L). With pL/hbar = pi k, equal amplitudes give 4 cos(pi k x/L) cos(pi k x0/L) instead, which does not vanish at the walls; the printed sin * sin needs a factor -1 per wall reflection, a boundary condition the source does not state.

## Evidence

Exact SymPy: box_equal_amplitudes_give_cos_cos and box_reflection_sign_gives_sin_sin; read against Example 3.7, p. 11.

Lean:

- none

Exact checks:

- `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

## Limits

Each branch wave is exact (constant amplitude); the failure is in the branch weights of the sum, which the construction does not supply.

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
