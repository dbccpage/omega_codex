# [TFQ-2638] When a classical kernel is the Schrodinger propagator

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `OPEN`
> **DAG node**: `CAW-KERNEL-PROPAGATOR-EQUIVALENCE`
> **Parent record**: `TFQ-2637`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

When is a kernel K(x,t;y,0) built from classical action and density the Schrodinger propagator, and not only a local solution? The obligations are: (i) (i hbar d/dt - H_x) K = 0 for t > 0; (ii) K(x,t;y,0) -> delta(x - y) as t -> 0+ in the distributional sense, with the normalization constant fixed; (iii) the composition law K(t+s) = K(t) K(s) as operators, the integral over the intermediate point included; (iv) unitarity of the evolution and the boundary conditions. Local exactness, (i) alone, is what CAW-PAPER-EXAMPLES-HARMONIC-CLASS checks for the free kernels in one, two and three dimensions and the oscillator kernel; it does not give (ii)-(iv), and a kernel can solve the equation locally without the delta initial condition or the composition law. First target: the free propagator, where normalization, composition and the distributional limit can be established independently of the classical construction. Second target: a nonquadratic potential, with no time-rescaling assumption imported.

## Evidence

Stated 2026-11-11 from the review of the exchange; no check of (ii)-(iv) has been run.

Lean:

- none

Exact checks:

- none

## Limits

Needs distributions (the delta limit), oscillatory Gaussian integrals for the composition law, and unitarity on L^2; none is formalized here. The classical construction in the source is local; the propagator obligations are global.

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
