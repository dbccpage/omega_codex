# [TFQ-2627] The paper's exact examples have harmonic amplitudes

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `COMPUTATIONALLY_CHECKED`
> **DAG node**: `CAW-PAPER-EXAMPLES-HARMONIC-CLASS`
> **Parent record**: `TFQ-2624`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

The checked local branches have harmonic amplitude and zero Schrodinger residual: a=t^(-1/2), phi=m x^2/(2t), V=0 in one dimension for t>0; the stationary outgoing three-dimensional radial branch a=1/r, phi=p r-p^2 t/(2m), V=0 for r>0; constant-amplitude free phases; a=(sin omega t)^(-1/2), phi=m omega x^2 cot(omega t)/2, V=m omega^2 x^2/2 for 0<omega t<pi; and the free two-dimensional initial-position kernel a=1/t, phi=m r^2/(2t), V=0 for t>0. Overall constant factors are omitted and m,hbar,omega are positive. The 1/r branch is not the time-dependent free kernel in three dimensions. The stationary outgoing two-dimensional radial choice a=r^(-1/2), phi=p r-p^2 t/(2m), V=0 satisfies both classical equations but has nonzero Schrodinger residual for r>0.

## Evidence

Exact SymPy: point_source_1d, point_hole_3d, constant_amplitude_1d, oscillator_point_source_1d and free_kernel_2d pass all three equations; stationary_outgoing_radial_2d fails Schrodinger with residual (hbar^2/8m) r^(-5/2) times the phase. Revised 2026-11-11: the radial fixture was previously mislabelled a two-dimensional point source.

Lean:

- none

Exact checks:

- `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

## Limits

These are checks of the listed local branches, not their normalisation, delta initial limits, wall conditions, composition or unitarity. Exact local branches are not limited to quadratic potentials: a=1, phi=lambda(x^3-3xy^2), V=-9 lambda^2(x^2+y^2)^2/(2m) is an exact branch in a quartic potential (cubic_potential_exact_branch_2d). It does not establish an exact classical propagator for that potential.

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
