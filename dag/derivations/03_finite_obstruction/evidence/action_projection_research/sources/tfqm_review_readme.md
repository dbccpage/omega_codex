# Case 3 — On computing quantum waves exactly from classical action

Winfried Lohmiller and Jean-Jacques Slotine, Nonlinear Systems Laboratory, MIT. *Proceedings of the Royal Society A* 482(2336), article 20250413, published online April 22, 2026. The review finding targets the **published Lemma 3.1 and equation (3.1)**. The preprint uses different numbering. [Journal article](https://doi.org/10.1098/rspa.2025.0413) · [MIT News coverage](https://news.mit.edu/2026/new-study-bridges-classical-and-quantum-physics-0421)

## Recovered review

The current checkout's visible files did not contain the review. The repository's Git history contains the original review, later corrections, and an unsent draft note. The first review is in `8f376e419`. PR #631 records the published edition and October follow-up. PR #636 tightens the complex-action calculation. The links below pin the recovered evidence to commit `2ce578f002f994975ec16f465e69c60ffac420e2` and require repository access.

- [Recovered draft note to the authors](recovered_note_to_the_authors.md) is a byte-for-byte copy of `atlas/classical_action_waves/note_to_the_authors.md` at that commit. Its SHA-256 is `e01c169fc1ff51836f1994efff185ec6f53109ac6847a68d4eac6ce68a738cea`.
- [Full dissection](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/2ce578f002f994975ec16f465e69c60ffac420e2/atlas/classical_action_waves/classical_action_waves.md), [evidence and replay guide](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/2ce578f002f994975ec16f465e69c60ffac420e2/atlas/classical_action_waves/references.md), and [counterexample with premise-by-premise correspondence](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/2ce578f002f994975ec16f465e69c60ffac420e2/dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).
- [Exact SymPy receipt](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/2ce578f002f994975ec16f465e69c60ffac420e2/evidence/classical_action_wave/gaussian_normalised_counterexample_receipt.json) for the normalized Gaussian, [Lean algebra](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/2ce578f002f994975ec16f465e69c60ffac420e2/lean4/ClassicalActionWave.lean) for the product-rule identity under supplied derivations, and [Rust residual checks](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/2ce578f002f994975ec16f465e69c60ffac420e2/evidence/least_action/classical_action_wave_engine/report.md). These are recovered evidence records.
- Our reconstruction states the conditions for exactness, identifies the amplitude term that closes the gap, and gives the scope of finite counterparts. The local revision adds the periodic pendulum audit. [Revised draft](quantum_waves_from_classical_action.md) · [Pinned predecessor](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/2ce578f002f994975ec16f465e69c60ffac420e2/atlas/classical_action_waves/quantum_waves_from_classical_action.md)

## What the printed lemma owes

With constant positive mass, no vector potential, smooth real action and smooth positive density, the published ansatz is $\psi=\sqrt{\rho}\,e^{i\varphi/\hbar}$. Once the classical Hamilton–Jacobi and continuity equations are imposed, the Schrödinger residual is

$$
\left(i\hbar\partial_t + \frac{\hbar^2}{2m}\Delta - V\right)\psi
= \frac{\hbar^2}{2m}e^{i\varphi/\hbar}\Delta\sqrt{\rho}.
$$

Transport along a trajectory still gives a field over space when the initial data range over an ensemble. Its spatial Laplacian contributes to the wave equation. Set $V=0$, $p_0=0$, $\varphi=0$ and use the normalized density $\rho_0(x)=e^{-x^2/(2\sigma^2)}/(\sqrt{2\pi}\sigma)$ on the line. Classical trajectories stay at rest and leave the density unchanged. The residual divided by $\psi$ at $x=0$ is $-\hbar^2/(4m\sigma^2)$. The exact Schrödinger solution from the same initial wave spreads. This refutes the printed single-branch assertion under the reading that admits the normalized initial ensemble. The precise repair for a smooth classical branch in this setting is to establish $\Delta\sqrt{\rho}=0$, or change the dynamics and account for the amplitude term.

The authors' reply treats point-source kernels and a fixed-energy mapping. Local satisfaction of the wave equation leaves kernel normalization, the delta initial condition, composition and the operator domain to be justified. The recovered review leaves Theorem 3.2 under that kernel reading open. The October follow-up changes the equations and has its own scope, including the local complex-action calculation. [Authors' reply v5](https://arxiv.org/abs/2605.20443v5) · [October follow-up v2](https://arxiv.org/abs/2609.14480v2) · [Vattay's first comment](https://arxiv.org/abs/2605.02621) · [Vattay's second comment](https://arxiv.org/abs/2606.05197)

## Pendulum check for the reconstruction

Periodic shooting on Brev recovered seven Mathieu energies from equation (23) in Example 3 of the October follow-up, after converting its energy parameter by $\lambda=2E$. The printed wavefunctions had $L^2$ errors of $0.251$ to $0.390$ against the normalized Mathieu waves. Both corrected constructions agreed within $4.1\times10^{-12}$ on the same grid. The review gives the two corrections, measured periodic closure, energy and shape comparisons, and the earlier five-qubit stationarity check. [Detailed review](pendulum_followup_check.md) · [Shooting receipt](pendulum_shooting_receipt.json) · [Wavefunction samples](pendulum_shooting_wavefunctions.csv) · [Aer receipt](pendulum_benchmark_receipt.json)

## Source custody

| Artifact | Identity | Bytes | SHA-256 |
| --- | --- | ---: | --- |
| [Local arXiv PDF](lohmiller_slotine_arxiv_v11.pdf) | [arXiv:2405.06328v11](https://arxiv.org/abs/2405.06328v11), 30 pages, February 8, 2026 | 934822 | `365a99fb14c345aeb79b8447a239d2fef7a479a76b9e11a2b9191c139d9de9e3` |
| Journal version of record | [DOI 10.1098/rspa.2025.0413](https://doi.org/10.1098/rspa.2025.0413), the edition referenced by the recovered finding | | |
| Press coverage | [Jennifer Chu, MIT News, April 21, 2026](https://news.mit.edu/2026/new-study-bridges-classical-and-quantum-physics-0421) | | |

## What this case tests in Anomalon

The app must preserve separate locators for the journal, preprint, reply, follow-up, and press story. Given the printed lemma, it must map every premise to the Gaussian witness, verify the derivative and normalization, and attach the failure to that statement. It must preserve exact harmonic-amplitude examples as controls, and distinguish branchwise exactness from the local and global properties of a propagator. A proposed Omega Engine operant is to substitute the constructed object into the target equation **before** simplifying under the source equations, then check that the witness lies inside the claimed domain.
