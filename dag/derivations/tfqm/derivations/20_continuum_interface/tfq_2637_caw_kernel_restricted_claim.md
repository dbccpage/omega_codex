# [TFQ-2637] The authors' restricted reading of Lemma 3.1 and Theorem 3.2

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `OPEN`
> **DAG node**: `CAW-KERNEL-RESTRICTED-CLAIM`
> **Parent record**: `TFQ-2636`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

The September 2026 reply (arXiv:2605.20443v5) distinguishes classical distributional kernel branches from general waves formed by integration against initial data, and explicitly assumes harmonic amplitude for the former. For a branch satisfying the classical Hamilton-Jacobi and continuity equations in the original variables, CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE gives local exactness if and only if its amplitude is harmonic. A finite sum is exact if and only if its residuals sum to zero. For an amplitude R(T(x,t)), Lap R(T) = R''(T)|grad T|^2 + R'(T)Lap T; this need not vanish, but grad T != 0 alone does not imply a nonzero result. The authors instead describe the Duru-Kleinert step as a fixed-energy equivalence of stationary operators. That equivalence must be checked as stated, with measure and domain hypotheses. It does not supply the classical Hamilton-Jacobi equation for the polar phase of a final eigenfunction: the exact oscillator ground state has nonharmonic amplitude and H+Q=0 with H and Q nonzero. Consequently harmonicity is not required of a general mapped eigenwave. Open: the class of potentials with exact classical kernels, the fixed-energy operator equivalence used by the construction, and the propagator obligations of CAW-KERNEL-PROPAGATOR-EQUIVALENCE. Theorem 3.2 is not refuted by the single-branch Gaussian.

## Evidence

Read from arXiv:2605.20443v5, including the fixed-energy distinction. Exact symbolic checks cover the composed-time chain rule, the listed local kernels, and the oscillator ground-state counterexample to an unconditional eigenwave harmonicity requirement. The latter is in dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py. No proof of the complete stationary mapping or general propagator is supplied.

Lean:

- none

Exact checks:

- `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`
- `dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py`

## Limits

Not assessed as a general theorem: needs the stated Duru-Kleinert operator identity for the proposed nonquadratic case, its measure and domain hypotheses, justified continuous superposition, and distributional initial conditions. The later nonlinear-potential follow-up is outside this review.

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
