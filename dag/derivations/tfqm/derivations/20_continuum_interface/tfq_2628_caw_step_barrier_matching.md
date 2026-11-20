# [TFQ-2628] Example 3.8: the printed matching conditions admit no transmitted wave

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `REFUTED`
> **DAG node**: `CAW-STEP-BARRIER-MATCHING`
> **Parent record**: `TFQ-2622`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

For the step potential of Example 3.8 with 0 < pT < p0, the printed conditions (p0/M) rho0 = (p0/M) rhoT + (pT/M) rhoR and (rhoT + 2 rhoR)(p0/M)^2 = (rho0 + rhoR)(p0/M)^2 = ((p0/M)^2 + (pT/M)^2) rhoT have no solution with rho0 > 0, also after replacing the first by the flux balance p0 rho0 = pT rhoT + p0 rhoR; the textbook densities ((p0-pT)/(p0+pT))^2 rho0 and (2 p0/(p0+pT))^2 rho0 violate them; below the barrier no real nonnegative amplitudes satisfy continuity of psi and psi prime. The final wave of Example 3.8 is the textbook one, quoted rather than derived.

## Evidence

Exact SymPy: step_printed_system_has_no_solution, step_corrected_flux_still_no_solution, step_textbook_coefficients, step_evanescent_real_amplitudes_fail.

Lean:

- none

Exact checks:

- `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

## Limits

Refutes the derivation of the coefficients in the example, not the textbook wave.

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
