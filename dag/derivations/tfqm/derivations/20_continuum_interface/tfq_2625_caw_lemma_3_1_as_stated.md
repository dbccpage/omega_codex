# [TFQ-2625] Lemma 3.1 as stated is false

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `REFUTED`
> **DAG node**: `CAW-LEMMA-3-1-AS-STATED`
> **Parent record**: `TFQ-2624`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

Lemma 3.1 of the source, read as printed (every branch wave sqrt(rho_j) exp(i phi_j/hbar) with phi_j solving Hamilton-Jacobi and rho_j any density transported by the classical continuity equation solves the Schrodinger equation exactly), is refuted. Counterexample 1: V = 0, momentum 0 and a Gaussian ensemble of initial positions (an ensemble Theorem 2.4 allows) with probability density rho_0 = exp(-x^2/2 sigma^2)/(sigma sqrt(2 pi)), of integral 1; phi = 0 and rho = rho_0 solve both classical equations, but the Schrodinger residual of sqrt(rho) is (hbar^2/8 m sigma^4)(x^2 - 2 sigma^2) (2 pi sigma^2)^(-1/4) exp(-x^2/4 sigma^2), nonzero; the exact free solution spreads, with |psi(0,t)|^2 = (2 pi sigma^2)^(-1/2) (1 + hbar^2 t^2/4 m^2 sigma^4)^(-1/2), while the construction keeps (2 pi sigma^2)^(-1/2). Counterexample 2, starting from constant amplitude and zero phase: with c = 3 lambda/2m, a = 1/(1 + c x t^2), phi = lambda t x^3 and V = -lambda x^3 - 9 lambda^2 t^2 x^4/2m solve both classical equations where 1 + c x t^2 > 0, with a(x,0) = 1 and phi(x,0) = 0, and the Schrodinger residual is hbar^2 c^2 t^4 / (m (1 + c x t^2)^3) times the phase (18/125 at x = t = m = hbar = lambda = 1). This node does not decide Theorem 3.2: the source's branch construction integrates point-source kernels against initial data, and these data are not shown here to be admitted branches of that construction; see CAW-KERNEL-RESTRICTED-CLAIM.

## Evidence

Refuted for the printed, unrestricted reading by the Gaussian ensemble, checked in exact SymPy together with the Lean exactness criterion: the checks of gaussian_normalised_counterexample_check.py use the density of integral 1 (integral, both classical residuals, the closed form of the Schrodinger residual and that it is not zero, the path integral (2.6), the exact spreading solution with its density proved equal to the closed form for all x and t), and their run is recorded in gaussian_normalised_counterexample_receipt.json, and gaussian_ensemble_at_rest, gaussian_ensemble_fixed_momentum and gaussian_density_is_path_integral_2_6 in classical_action_wave_check.py use the amplitude exp(-x^2/4 sigma^2) without the normalizing constant. Premise correspondence (clause by clause in TFQ-2622): the Gaussian meets every printed premise of Lemma 3.1, namely H piecewise C2, phi the action field of Theorem 2.4 for one defined initial quantity (p_o = 0, positions drawn from an ensemble E), the density equal to the path integral (2.6) along the extremal paths (2.4), rho_0 normalized to integral 1, and the wave piecewise C2; so the refutation of the printed lemma rests on it alone. The constant-start evolution (constant_start_classical_evolution, constant_start_residual_closed_form, constant_start_density_is_path_integral_2_6) meets every premise except normalization of rho_0 = 1 on the whole line; it refutes exactness from Hamilton-Jacobi and continuity alone, and counts against the printed lemma only on the reading that the premises are local (a bounded interval with the walls of Definition 2.1, before reflected paths arrive), so as a source-specific refutation it is conditional on that reading. Revised 2026-11-11: Gaussian residual coefficient corrected from hbar^2/4 to hbar^2/8, second counterexample added, verdict on Theorem 3.2 withdrawn pending CAW-KERNEL-RESTRICTED-CLAIM, premise correspondence added. Revised 2026-11-12: the Gaussian density is stated with its normalizing constant; the earlier text gave rho = exp(-x^2/2 sigma^2), whose integral is sigma sqrt(2 pi), and marked the normalization premise as met; the residual and the spreading formula carry the constant (2 pi sigma^2)^(-1/4) and its square; a separate exact check of the normalized function was added.

Lean:

- `fm/lean/Math/Analysis/ClassicalActionWave.lean::ClassicalActionWave.schrodinger_iff_amplitude_flat`

Exact checks:

- `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`
- `dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py`

## Limits

The counterexamples are SymPy witnesses on explicit real functions, not Lean theorems: a Lean witness needs Mathlib real analysis or a concrete differential ring. The verdict concerns the lemma as printed, not the authors' later restriction to point-source kernels (CAW-SOURCE-EXCHANGE-2026).

The full analysis of the source paper, with the claim table and the counterexamples, is in [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
