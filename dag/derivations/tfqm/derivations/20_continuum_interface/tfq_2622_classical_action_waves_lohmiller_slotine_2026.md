# [TFQ-2622] Quantum waves from classical action: what holds and where it fails

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `SOURCE_RECORD` (this page); claim nodes `CAW-*` carry their own statuses
> **DAG nodes**: `CAW-LOHMILLER-SLOTINE-2026-SOURCE` and the `CAW-*` nodes listed in section 3
> **Parent record**: `TFQ-0085` (reading order only)

**AuthorityEffect:** None. This page records an external paper, checks its central step exactly, and states which of its claims survive. Nothing in the paper is used as a premise of any result of this repository.

Status: AI-drafted, awaiting human review.

Source: W. Lohmiller and J.-J. Slotine, "On computing quantum waves exactly from classical action", *Proc. R. Soc. A* **482**: 20250413 (2026), doi:10.1098/rspa.2025.0413 (CC BY 4.0). Section, lemma and equation numbers below are the paper's.

## 1. The claim

For each branch $j$ of a multi-valued classical action $\varphi_j$ solving the Hamilton–Jacobi equation, and a density $\rho_j$ transported by the classical continuity equation along the same flow, the paper sets

$$\psi_j=\sqrt{\rho_j}\,e^{i\varphi_j/\hbar}\qquad(3.1)$$

and states (Lemma 3.1) that $\psi_j$ solves the Schrödinger equation exactly, so that the branch sum $\psi=\sum_j\psi_j$ (Theorem 3.2) is an exact Schrödinger wave with no semiclassical approximation. The proof of Lemma 3.1 says that because the density "is only defined along each individual path", its total differential "has no variation with respect to $x$".

## 2. The exact residual

Write $a=\sqrt\rho$ and $E=e^{i\varphi/\hbar}$, with constant mass $m$ and no vector potential. Substituting $aE$ into the Schrödinger operator and keeping every term gives, in any dimension,

$$a\,S[aE]=E\Big(i\hbar\,C-a^2H+\tfrac{\hbar^2}{m}\,a\,\Delta a\Big),$$

where $S$, $H$ and $C$ are twice the Schrödinger residual, twice the Hamilton–Jacobi residual and the continuity residual of $\rho=a^2$. When the two classical equations hold ($H=C=0$) the Schrödinger residual is $\tfrac{\hbar^2}{m}(\Delta a)E$, which is $-2\times$ the familiar Madelung–Bohm term $-\tfrac{\hbar^2}{2m}\tfrac{\Delta\sqrt\rho}{\sqrt\rho}\psi$. Hence:

**Exactness criterion.** Under the Hamilton–Jacobi and continuity equations, with $a$ and $E$ nowhere zero, $\psi_j$ solves the Schrödinger equation if and only if $\Delta\sqrt{\rho_j}=0$.

The step that fails in the paper's proof is the claim that $\rho_j$ has no $x$-dependence: $\rho_j(x,t)$ is a field, the value of the transported density at the point $x$, and its spatial derivatives enter $\Delta\psi_j$.

- **Witnessed (Lean):** the residual identity in one and three dimensions and the criterion, for an arbitrary commutative ring with derivations; `fm/lean/Math/Analysis/ClassicalActionWave.lean` (`residual_identity`, `residual_identity3`, `schrodinger_iff_amplitude_flat`, `schrodinger_iff_amplitude_harmonic3`, `residual_under_classical_equations`), Lean core only, axioms `propext`, `Classical.choice`, `Quot.sound`.
- **Witnessed (exact SymPy):** the same identity for arbitrary functions $a(x,t)$, $\varphi(x,t)$, $V(x,t)$; `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`.
- **Supplied:** the ring and derivations; the phase factor is used only through $\partial E=(i/\hbar)(\partial\varphi)E$; constant isotropic mass.

### Counterexamples to Lemma 3.1 as printed

Lemma 3.1 as printed allows any density transported by the classical continuity equation. Two explicit cases satisfy both classical equations and fail the Schrödinger equation.

*Gaussian ensemble.* Take $V=0$, initial momentum $p_0=0$ and a Gaussian ensemble of initial positions, which Theorem 2.4 allows ("an ensemble E of possible initial density conditions"). Then $\varphi=0$, every path is at rest, and $\rho(x,t)=\tfrac{1}{\sqrt{2\pi}\,\sigma}e^{-x^2/2\sigma^2}$ for all $t$, a density of integral 1. Both classical equations hold, and the paper's wave is the static Gaussian $\psi=(2\pi\sigma^2)^{-1/4}e^{-x^2/4\sigma^2}$. Its Schrödinger residual $i\hbar\partial_t\psi+\tfrac{\hbar^2}{2m}\partial_x^2\psi-V\psi$ is $\tfrac{\hbar^2}{8m\sigma^4}(x^2-2\sigma^2)\,\psi\neq0$. The exact free solution with the same initial data spreads: $|\psi(0,t)|^2=\tfrac{1}{\sqrt{2\pi}\,\sigma}(1+\hbar^2t^2/4m^2\sigma^4)^{-1/2}$, while the construction keeps $|\psi(0,t)|^2=\tfrac{1}{\sqrt{2\pi}\,\sigma}$. The same happens with any fixed momentum $p_0$ (the packet translates rigidly instead of spreading). **Witnessed (exact SymPy, `gaussian_normalised_counterexample_check.py`).** Revised 2026-11-12: this paragraph earlier gave $\rho=e^{-x^2/2\sigma^2}$, whose integral is $\sigma\sqrt{2\pi}$, not 1, and the table below marked the normalization premise as met for it. The checks `gaussian_ensemble_at_rest`, `gaussian_ensemble_fixed_momentum` and `gaussian_density_is_path_integral_2_6` use that amplitude without the constant; both classical equations and the Schrödinger residual are homogeneous in a constant factor of the amplitude, and the normalized function is now checked directly.

*Constant start.* The failure does not need a nonconstant initial amplitude. With $c=3\lambda/2m$, take
$a=1/(1+c\,x\,t^2)$, $\varphi=\lambda t x^3$ and $V=-\lambda x^3-\tfrac{9\lambda^2t^2x^4}{2m}$. On the region $1+cxt^2>0$ both classical equations hold, with $a(x,0)=1$ and $\varphi(x,0)=0$, and the Schrödinger residual divided by the phase is $\tfrac{\hbar^2c^2t^4}{m(1+cxt^2)^3}$, which is $18/125$ at $x=t=m=\hbar=\lambda=1$. This is a local classical evolution from constant amplitude and phase; it is not a normalizable state. **Witnessed (exact SymPy).**

*Premise by premise.* Lemma 3.1 applies to "each branch $j$" with the wave $\psi_j$ of (3.1), built from the action field of Theorem 2.4 and the density path integral (2.6). The table compares each printed premise with the two cases. "Yes" entries are checked in exact SymPy (`gaussian_density_is_path_integral_2_6`, `constant_start_density_is_path_integral_2_6`, and for the normalized Gaussian the checks of `gaussian_normalised_counterexample_check.py`) or read off the formulas.

| Premise of Lemma 3.1 (with Theorem 2.4) | Gaussian ensemble | Constant start |
|---|---|---|
| $H$ piecewise $C^2$ in $(x,t,\nabla\varphi_j)$ | yes: $V=0$ | yes: polynomial $V(x,t)$, time dependence allowed by (2.2) |
| $\varphi_j$ solves (2.2) | yes: $\varphi=px-p^2t/2m$, $p=0$ at rest | yes: $\varphi=\lambda t x^3$ |
| one initial quantity defined, $x_o$ or $p_o$ (Theorem 2.4) | yes: $p_o=p$, positions drawn from an ensemble $E$ | yes: $p_o=0$ at every $x_o$, $\varphi(x,0)=0$ |
| extremal paths (2.4), $m\,\dot x=\nabla\varphi_j$ | yes: $x(t)=x_o+pt/m$ | yes: $x(t)=x_o/(1-c\,x_o t^2)$ |
| density is the path integral (2.6) | yes: $\Delta\varphi=0$, so $\rho=\rho_o(x_o)$ on each path | yes: (2.6) gives $(1-c\,x_o t^2)^2=a^2$ on each path |
| no branch point on the region used (Definition 2.3) | yes: paths never meet | yes on $1+cxt^2>0$; paths run to infinity at $c\,x_o t^2=1$ |
| $\rho_o$ normalized to a probability (after (2.6)) | yes: $\int\tfrac{1}{\sqrt{2\pi}\,\sigma}e^{-x^2/2\sigma^2}dx=1$ (`normalised_density_has_integral_one`) | **no** on the whole line ($\rho_o=1$); yes on a bounded interval, where Definition 2.1 adds walls |
| $\psi_j$ piecewise $C^2$ | yes | yes on the region used |

So the Gaussian meets every printed premise, and the refutation of the printed lemma rests on it alone. The constant start refutes exactness from Hamilton–Jacobi and continuity alone; against the printed lemma it counts only if the premises are read locally (on a bounded interval, before paths reflected at the walls arrive), so as a refutation of the source it is **conditional** on that reading.

*What these do not decide.* The normalised Gaussian refutes the broad printed branchwise assertion. The constant-start case challenges only a local reading that admits its nonnormalisable data. They do not by themselves refute Theorem 3.2, whose branches are point-source kernels integrated against initial data: the data above are not shown to be admitted branches of that construction. The authors' later reply restricts Lemma 3.1 to the density propagated by a point-source kernel and states the harmonicity of its square root as an assumption, with a time rescaling where needed (`CAW-SOURCE-EXCHANGE-2026`). That restricted reading is recorded as open (`CAW-KERNEL-RESTRICTED-CLAIM`).

*The second comment and the reply to it.* The exchange did not stop there. Vattay's second comment (arXiv:2606.05197) reads the authors' rescaling as a position-dependent time $t'(x,t)$ with $\sqrt\rho=R(t'(x,t))$, and applies the chain rule $\Delta R(t')=R''(t')\,|\nabla t'|^2+R'(t')\,\Delta t'$, which need not vanish; nonzero $\nabla t'$ alone does not imply a nonzero Laplacian. The authors' reply (opening arXiv:2605.20443 v5) says they use no such density: their rescaling is the Duru–Kleinert mapping at fixed energy, whose eigenwave $e^{-iE_kt/\hbar}\Psi_k(q)$ does not depend on $t'$. The chain rule itself is correct (**Witnessed, exact SymPy**, `composed_time_chain_rule`); whether it applies depends on which rescaling is meant, and neither side's further assertions are adopted here. The fixed-energy reading requires its own operator-equivalence theorem, including measure and domain hypotheses. It does not imply that the final eigenfunction's polar phase obeys the classical Hamilton–Jacobi equation. The oscillator ground state is exact with nonharmonic amplitude and $H+Q=0$, with both terms nonzero; this is checked in the normalised Gaussian scope checks. That test, and the separate question of whether a classical kernel is the Schrödinger propagator (delta initial condition, composition law, unitarity), are recorded as open (`CAW-KERNEL-RESTRICTED-CLAIM`, `CAW-KERNEL-PROPAGATOR-EQUIVALENCE`).

### Why the paper's own examples come out right

Every exact example in the paper has $\Delta\sqrt{\rho_j}=0$ on each branch, so it lies in the class where the criterion holds:

| Example | $\sqrt{\rho_j}$ | $\Delta\sqrt{\rho_j}$ | Exact |
|---|---|---|---|
| free point source, 1D | $t^{-1/2}$ | 0 | yes |
| point hole, 3D (Example 3.5) | $1/r$ | 0 for $r>0$ | yes |
| constant amplitude (Example 3.7) | constant | 0 | yes |
| oscillator from a point (Example 3.9, eq. 3.12) | $(\sin\omega t)^{-1/2}$ | 0 | yes |
| four reflection branches, Example 3.7 | constant | 0 per branch | each branch yes; the printed sum needs a reflection sign |
| free initial-position kernel, 2D | $t^{-1}$ | 0 | yes |
| stationary outgoing radial ansatz, 2D ($\varphi=pr-p^2t/2m$; not the free kernel) | $r^{-1/2}$ | $\tfrac14 r^{-5/2}\neq0$ | no |

These are cases in which the Van Vleck propagator is already exact (quadratic Lagrangians, or free propagation from a point). The criterion depends on the particular amplitude and solution, not on the degree of the potential. The construction fails exactly where the classically transported amplitude develops a nonzero Laplacian, as for the Gaussian ensemble, the constant-start evolution in a cubic potential above, and the 2D radial ansatz. A nonquadratic potential can also carry an exact branch: $a=1$, $\varphi=\lambda(x^3-3xy^2)$, $V=-\tfrac{9\lambda^2}{2m}(x^2+y^2)^2$ has $\Delta\varphi=0$, $|\nabla\varphi|^2/2m+V=0$ and $\Delta a=0$, so all three equations hold (a local branch, not a propagator for arbitrary data, not a bound state). **Witnessed (exact SymPy)** for each row.

## 3. Claim inventory and verdicts

| Node | Paper | Verdict | Tag |
|---|---|---|---|
| `CAW-LOHMILLER-SLOTINE-2026-SOURCE` | whole paper | source record | Supplied |
| `CAW-SCHRODINGER-RESIDUAL-IDENTITY` | Lemma 3.1, eq. (3.2) | the exact residual has the extra term $\tfrac{\hbar^2}{m}a\Delta a\,E$ | Witnessed (Lean, SymPy) |
| `CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE` | Lemma 3.1 | exact iff $\Delta\sqrt\rho=0$ under both classical equations | Witnessed (Lean) |
| `CAW-LEMMA-3-1-AS-STATED` | Lemma 3.1 as printed | refuted by the Gaussian ensemble, which meets every printed premise; the constant-start evolution refutes exactness from the two classical equations alone and the printed lemma only on a local reading of its normalization premise; Theorem 3.2 not decided | Witnessed (SymPy) |
| `CAW-BRANCH-SUM-OF-EXACT-BRANCHES` | Theorem 3.2, eq. (3.3) | a finite sum of exact branches is exact; the sum is exact if and only if the branch residuals sum to zero. Nonzero branch residuals can cancel ($2+\cos x$ and $2-\cos x$), so exactness of every branch is sufficient but not necessary | Witnessed (Lean, SymPy) |
| `CAW-PAPER-EXAMPLES-HARMONIC-CLASS` | Examples 3.5, 3.7, 3.9 | each branch amplitude is harmonic, so these examples are exact; so is the free 2D kernel | Witnessed (SymPy) |
| `CAW-BOX-EXAMPLE-REFLECTION-SIGN` | Example 3.7 | each branch is exact, but four branches of equal amplitude sum to $4\cos(\pi kx/L)\cos(\pi kx_0/L)$, not the printed $\sin\cdot\sin$; a factor $-1$ per wall reflection must be supplied | Witnessed (SymPy) |
| `CAW-STEP-BARRIER-MATCHING` | Example 3.8 | the printed matching conditions have only the zero solution for $0<p_T<p_0$; with real $\sqrt\rho$ no matching exists below the barrier; the textbook wave is quoted, not derived | Witnessed (SymPy) |
| `CAW-QUATERNION-ACTION-CHAIN-RULE` | §4(b), "Equation (3.2) holds for ... quaternion actions" | fails when the action direction varies: for $A(s)=\tfrac\pi2(\cos s\,\mathbf i+\sin s\,\mathbf j)$, $\tfrac{d}{ds}e^{A}\neq A'e^{A}$ and $\neq e^{A}A'$; holds for a fixed direction, the case the paper uses | Witnessed (SymPy) |
| `CAW-COLLAPSE-AS-DENSITY-UPDATE` | Lemma 3.3 | the density is replaced by a delta at the record by assumption; this is the projection rule restated, not derived from Hamilton–Jacobi dynamics | Supplied |
| `CAW-BORN-RULE-RETAINED` | §3, after Lemma 3.3 | the paper keeps the Born rule as a postulate | Supplied |
| `CAW-BELL-SPINOR-DETECTOR` | Example 4.1, eqs. (4.27)–(4.31) | local models with outcomes in $[-1,1]$ give $\lvert\mathrm{CHSH}\rvert\le2$; $-\mathbf n_1\cdot\mathbf n_2$ reaches $2\sqrt2$; the paper's "classical spinor detector" returns a vector, and its correlation is an inner product of two readouts, not an average of products of local $\pm1$ records. A planning review also found that the printed left side of (4.27) evaluates to $(\mathbf n_1\times\mathbf n_2)\cdot\mathbf e_2$ rather than $-\mathbf n_1\cdot\mathbf n_2$ (not rechecked here) | Witnessed (Lean, existing `CHSHNormAdmission`) |
| `CAW-RELATIVISTIC-EXTENSIONS` | §4(a)–(c) | Klein–Gordon, Pauli, Dirac and Maxwell are obtained "using Lemma 3.1"; their complete residual identities and constructions are not checked here; no verdict is inferred from the nonrelativistic identity | Open |
| `CAW-QUANTIZATION-AND-COULOMB` | Lemma 3.4, Examples 3.9–3.10 | the oscillator spectrum is taken from Feynman's Gaussian kernel expansion, and the hydrogen case from the Duru–Kleinert mapping; neither is obtained from Lemma 3.4 alone. A planning review found the rule $\omega=G/\hbar k$ of p. 13 gives a ground level four times too deep and differs by a factor 2 from the rule used on p. 14 (not rechecked here) | Supplied (imported results) / Open |
| `CAW-SOURCE-EXCHANGE-2026` | arXiv:2605.02621 v1; arXiv:2605.20443 v1–v5; arXiv:2606.05197 v1 | both comments and both replies, recorded by version; the chain rule of the second comment is checked | Supplied |
| `CAW-KERNEL-RESTRICTED-CLAIM` | reply to the comment | Lemma 3.1 restricted to point-source kernels with harmonic propagated $\sqrt\rho$, possibly after a time rescaling; which kernels qualify, and whether the rescaling preserves exactness, is open | Open |
| `CAW-KERNEL-PROPAGATOR-EQUIVALENCE` | Theorem 3.2, Feynman kernel form | when a classical kernel is the Schrödinger propagator: delta initial condition, composition law, unitarity; local exactness alone does not give them; first target the free propagator | Open |

## 4. What a finite reading keeps

The useful content is narrow and exact: the classical pair (action, transported density) determines the Schrödinger wave of a branch exactly when the amplitude is harmonic, and the obstruction otherwise is one explicit term. This is a statement about two supplied continuum descriptions; it does not change the finite programme of this repository and promotes none of its nodes.

## 5. Evidence

- `fm/lean/Math/Analysis/ClassicalActionWave.lean`: nine theorems, Lean core only (no Mathlib), compiled with Lean 4.35.0; axiom audit in `dag/derivations/evidence/classical_action_wave/verification.json`.
- `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`: exact SymPy check, imports no repository code.
- `dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py`: exact SymPy check of the Gaussian counterexample with the density of integral 1; imports no repository code; it is not part of `verify.py`, and its run is recorded in `dag/derivations/evidence/classical_action_wave/gaussian_normalised_counterexample_receipt.json` (script bytes, pinned check names, results).
- `dag/derivations/evidence/classical_action_wave/verify.py`: replays both and writes the receipt.
- Bell comparison: `fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean` (`deterministic_local_bound`, `positive_mixture_bound`, `l2_attainment`), node `FQ-CHSH-NORM-ADMISSION-COMPARISON`.
