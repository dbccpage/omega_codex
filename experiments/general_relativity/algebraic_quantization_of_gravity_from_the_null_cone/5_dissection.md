# The null-cone quantum gravity paper, taken apart and put back together

Venkatesa Chandrasekaran, *"An algebraic quantization of gravity from the null cone"*, Leinweber Institute for Theoretical Physics, Stanford University, November 23, 2026 (`arXiv:2611.34924v1 [hep-th]`, 83 pages; pinned local copy `3_paper.pdf`, SHA-256 `d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af`).

This is written for a reader who has not seen the paper and wants to check the argument rather than accept a verdict. Every statement below is one of three kinds, and says which:

- **the paper shows**: an equation, identity, or conditional result that follows from the equations and hypotheses the paper writes down;
- **the paper assumes**: a choice, domain restriction, extension, or external physical input brought in without derivation, on which the rest depends;
- **the paper claims**: a stronger assertion that goes beyond what the displayed equations and stated assumptions establish.

Equation labels such as `(5.21d)`, `(4.22)`, and `(D.40)` are the paper's own; page numbers refer to the 83-page PDF (`3_paper.pdf`). Nothing below relies on any alternative quantum-gravity theory of ours. Every symbolic identity, numerical constant, and finite-model obstruction reported here is replayed by `8_checks.py` and `8_proofs.lean`.

A short version of the whole thing: the paper constructs a thorough classical characteristic-data and first-order edge-mode framework on intersecting null cones (Section 3, Appendices A–B), solves several exact toy calculations (JT clock states in Section 2, a closed-form dilogarithm sum in `(4.33)`, the `106/45` Gauss-Bonnet replica ratio in `(5.67c)`–`(5.69)`, and the two-sided horizon integral `(5.76)`), and proposes an algebraic nonperturbative quantization of four-dimensional Lorentzian general relativity. The central nonperturbative claims—that a bounded gravitational clock projection yields a well-defined, non-trivial, finite-dimensional Hilbert space $\mathcal{H}_{\mathscr{D}}$ for a macroscopic causal diamond, forces a discrete spectrum for AdS boundary Hamiltonians, eliminates two-boundary factorization obstructions, and recovers one-loop semiclassical gravity without specifying full tensor renormalization and ambiguity control beyond Appendix D.2's local subtraction—rest on unproved operator-domain, uniform cutoff-removal, transverse-focusing, and gluing assumptions that go beyond what the paper's displayed formulas establish.

---

## 1. Sections 5.3–6.2 and Appendix E, sentence by sentence

These closing physics and axiomatic sections state what the null-cone formalism is supposed to establish about black holes, spacetime topology, semiclassical gravity, and Euclidean equivalence. We examine them first, before accepting their interpretation of earlier sections.

### 1.1 "For this reason we use a marginally trapped surface as our local notion of a black hole." (Section 5.3, p. 45)

**The paper shows** correctly that whether a cut $S$ lies on the global event horizon depends on future infall outside $\mathscr{D}$, whereas $\Theta_{(\ell)}|_S = 0$ and $\Theta_{(n)}|_S < 0$ in `(5.51)` are local geometric conditions on the corner data, and on a classical Schwarzschild background they select the bifurcation/horizon sphere where $\nabla_a\varrho\nabla^a\varrho|_S = 0$ in `(5.52a)`.

**The paper assumes**, however, in `(5.66)`–`(5.69)` that this classical marginality condition restricts the trace `Z(ℓ)` in `(5.66)`. In the quantum Hilbert space $\mathcal{H}_{\mathscr{D}}$ of `(5.1)`–`(5.2)`, the projector $P_{\mathscr{D}} = \mathbf{1}_{[0,\ell(\mathscr{D})]}(\widehat{\bar{u}}_*)$ restricts only the averaged affine clock; it contains no projection onto $\widehat{\Theta}_{(\ell)}|_S = 0$.

**What this would need.** An explicit self-adjoint operator realization of $\widehat{\Theta}_{(\ell)}|_S$ on $\mathcal{H}_{\mathscr{D}}$ (or a proof that expanding about the classical Schwarzschild saddle with $\Theta_{(\ell)} = 0$ in `(5.66)` approximates the full trace `Z_{D,1}` over $\mathcal{H}_{\mathscr{D}}$ rather than only a selected saddle-point sector).

### 1.2 "By computing $q$ for the gravitational clock on the future null cone of a marginally trapped surface, we have thus recovered the same logarithmic correction to the entropy of a Schwarzschild black hole at fixed mass." (Section 5.3, p. 49)

**The paper shows** a clean chain of algebra in `(5.56)`–`(5.69)`: if $\frac{1}{\ell}\int_0^\ell Z(\ell') d\ell' = [1 - q + o(1)]Z(\ell)$ with $q \in (0,1)$, then $\log Z_{\mathscr{D},1} = [\frac{q}{1-q} + o(1)]\log(\ell/\ell_0)$, giving the area-ensemble entropy log coefficient $\frac{q}{2(1-q)}$ in `(5.65)`. Using the one-loop conformal anomaly coefficient $\frac{53}{45(4\pi)^2}$ on a smooth $R_{ab}=0$ background with $\int_S R[q] dA = 8\pi$, `(5.67c)` gives $\frac{106}{45}\log s_b$, the measure `(5.66)` shifts the exponent by $+1/2$ to $\frac{257}{90}$ (`q = 257/302` in `(5.68)`), and transforming from horizon area $s_b = 4\pi G_N M^2/\hbar$ to fixed mass $M$ subtracts $1/2$, returning $\frac{q}{2(1-q)} - \frac{1}{2} = \frac{106}{45}$ in `(5.69)`, matching Sen [34].

**The paper claims** more than the derivation supports in two ways. First, `(5.67a)`–`(5.67c)` keeps only the four-dimensional Euler/Gauss-Bonnet Weyl-squared term from the smooth one-loop determinant around a single Schwarzschild saddle, assuming that all UV divergences in the nonperturbative trace cancel identically between cyclic and separate gluings at fixed $s_b$ and that non-spherically-symmetric saddles contribute only $O(1)$ rotational shifts. Second, p. 47 presents `ℓ(D)/r_h > 1 - ε` as a chosen fixed ratio, whereas Footnote 23 (`(5.60)`–`(5.61)`) shows that on the thermal ensemble $\rho_{\mathscr{D}}$ at fixed $4\pi r_h^2 = \langle \widehat{\mathscr{A}}\rangle_\ell$, $x = (1-\epsilon)r_h/\ell$ is not free: $q = \frac{2x^2}{1+x^2} = \frac{257}{302}$ pins $x^2 = \frac{257}{347}$ ($x \approx 0.8606$). Choosing e.g. $x = 1/2$ would violate `(5.54b)`–`(5.61)` unless $q$ changed with $x$.

**What this would need.** State explicitly that $x = (1-\epsilon)r_h/\ell(\mathscr{D})$ is dynamically pinned to $\sqrt{257/347}$ by the one-loop trace saddle rather than freely adjustable, and check whether higher-curvature / boundary counterterms in `Tr(C_b^\dagger C_b)` shift the `106/45` coefficient when `P_D` is included operatorially.

### 1.3 "Any set of more than $d_{\mathscr{D}}$ such fillings therefore admits a null superposition [74]." (Section 5.4, p. 50)

**The paper shows** accurately in `(5.70)` that if $\dim \mathcal{H}_{\mathscr{D}} = d_{\mathscr{D}} < \infty$, any Gram matrix $G_{ij} = \langle v_i | v_j \rangle$ of states $|v_i\rangle \in \mathcal{H}_{\mathscr{D}}$ has $\mathrm{rank}\,G \le d_{\mathscr{D}}$, so more than $d_{\mathscr{D}}$ interior-handle states are linearly dependent.

**The paper assumes** that adding arbitrary interior handles to a cobordism defines maps into the same $\mathcal{H}_{\mathscr{D}}$ constructed from null cones of spherical topology $S^2$ (`∫_S R[q] dA = 8π` in `(D.37)`) and that $\dim\mathcal{H}_{\mathscr{D}} < \infty$ has already been established (Section 5.2, examined in Section 4.5–4.6 below).

**What this would need.** Proof that the gluing path integral on higher-genus interior fillings stays inside the $S^2$-cut Hilbert space $\mathcal{H}_{\mathscr{D}}$ without topological superselection sectors.

### 1.4 "Here that component is null by (5.73), so spatial topology does not correspond to a superselection sector within $\mathcal{B}(\mathcal{H}_{\Sigma})$, whose center contains only multiples of the identity." (Section 5.4, p. 50)

**The paper claims** that `(5.73)` eliminates the Marolf–Maxfield factorization obstruction [74] (where a wormhole state $|\mathscr{M}\rangle$ can have a nonzero component orthogonal to all disconnected product states $|q_{ij}\rangle = u_i \sqcup u_j^\dagger$).

**The paper assumes** the conclusion in `(5.71)`. Equation `(5.71)` sets $\langle \mathscr{M}_1 | \mathscr{M}_2 \rangle = \mathrm{Tr}_{\mathcal{H}_\Sigma}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$ by inserting a complete orthonormal basis at *each* boundary independently. If the gravitational path integral has a baby-universe or global topological sector (non-factorizing $\alpha$-parameters as in [74]), gluing two connected fillings along their two boundaries produces $\langle \mathscr{M} | \mathscr{M} \rangle = \mathrm{Tr}(N_{\mathscr{M}}^\dagger N_{\mathscr{M}}) + \Delta_{\mathrm{BU}}$ with $\Delta_{\mathrm{BU}} > 0$ (measured on finite boundary data by the positive-semidefinite Schur complement residual $S = G_{CC} - G_{CP} G_{PP}^+ G_{PC}$ in `scripts/gram_audit.py`). By `8_proofs.lean` (`int_additive_defect_vanishes_iff_zero`, `gram_orthogonal_residual_iff_in_span`, and `gram_example_schur_witness`), the squared norm in `(5.73)` vanishes if and only if the orthogonal residual vanishes, i.e. $\Delta_{\mathrm{BU}} = 0$ is already assumed in `(5.71)`.

**What this would need.** A derivation from the four-dimensional Lorentzian path integral—not an ansatz `(5.71)` that sums only over single-boundary states—showing why baby-universe correlations across disjoint closed boundaries vanish.

### 1.5 "Thus the area fluctuations on the disconnected caps reproduce the dependence on affine parameter along one Schwarzschild horizon generator from $-u_L$ to $u_R$." (Section 5.4, p. 51)

**The paper shows** a genuine calculation in `(5.75)`–`(5.77b)`: pairing linearized odd-parity quadrupole graviton modes at frequency $\omega$ in the Hartle–Hawking entangled state `(5.75)` gives the exact contour/Fourier integral `(5.76)`, which evaluates to $-c_\perp/(u_L + u_R)^2$, and the Raychaudhuri equation `(5.77a)` yields the second-derivative area correlator $2 c_\perp^2 / (u_L + u_R)^4$ in `(5.77b)`.

**The paper assumes** the regime $\ell_P \ll u_L, u_R \ll r_h$, linearized perturbations around fixed Schwarzschild backgrounds, and normal ordering in the freely falling vacuum. This is a valid perturbative two-sided entanglement check; it does not depend on the nonperturbative finite-dimensionality claims of Section 5.2.

### 1.6 "In this limit, invariance of the amplitude under field shifts in the interior yields the Einstein equations in each subregion, and matching Cauchy data across the intermediate slices joins their solutions into a single spacetime between the external boundaries, as in Figure 19." (Section 6, pp. 51–52)

**The paper shows** in `(6.1a)`–`(6.4)` that if an incoming state in $\mathcal{H}_\omega$ is sharply peaked at $(\phi_i)$ with $O(\hbar)$ variance and the relative $S$-matrix satisfies the shift invariance `(4.2d)`, then stationary-phase evaluation at $\hbar \to 0$ recovers the classical constraint equations `(3.5)` and Einstein equations $R_{ab} - \frac{1}{2}R g_{ab} + \Lambda g_{ab} = 0$ in `(6.4)`.

**The paper assumes** that coherent incoming states of arbitrarily sharp phase-space localization $O(\hbar)$ exist *inside* $\mathcal{H}_{\mathscr{D}} = P_{\mathscr{D}} \mathcal{H}_\omega$ (after the clock cutoff) and evolve cleanly without hitting null caustics before $\Sigma_1$, and that the formal operator identity `(4.2d)` holds in a representation of the full nonlinear reduced action.

**What this would need.** Existence of a unitary representation satisfying `(4.2d)`–`(4.2e)` for the nonlinear reduced phase space, plus verification that coherent states supported below $\ell(\mathscr{D})$ remain peaked over finite evolution times.

### 1.7 "the equation for the expectation value becomes" $E_{ab}[\bar{g}] + \langle E^{(2)}_{ab}[h,h]\rangle_{\mathcal{G}} = O(\hbar^2)$ (keeping terms through $O(\hbar)$ in `(6.11)`–`(6.12)`, Section 6.2, p. 53)

**The paper shows** formally that expanding classical variation families $E_{ab}[g(\phi)] = 0$ around $\phi_0$ up to second order in $\Delta\phi^I$ produces `(6.12)` and `(6.13)`, and that at order $\varepsilon^2$ the classical contracted Bianchi identity gives $\nabla^a E^{(2)}_{ab}[h, h] = 0$ in `(6.15)`.

**The paper claims** that differentiating the smeared two-point function at separated points and taking $p' \to p$ in `(6.14)` produces a finite conserved source `⟨E^{(2)}_{ab}[h,h]⟩_G` for `E_{ab}[g_bar]`. Appendix D.2 (p. 71, immediately before `(D.21)`, cross-referencing `(6.14)`) explicitly states: `"We subtract the local vacuum singularity before taking coincidence in both the affine and transverse coordinates, then integrate against the transverse smearing function"` `[33, 63]`. With that local subtraction acknowledged, two mathematical gaps remain here:
1. Specifying how that local subtraction defines the *full* tensor backreaction source in `(6.13)`, how finite renormalization ambiguities (whose local curvature terms depend on the model, background, scheme, and perturbative order) are fixed, and how Ward/Bianchi conservation is enforced on the renormalized source.
2. Verifying whether the actual smearing map $S$ in `(6.14)` (`"With smearing held fixed"` on p. 54) preserves $\ker E^{(1)}$ and the linearized constraint subspaces: finite combinations of exact on-shell modes from `(6.11)`–`(6.12)` remain on shell (`[L, S] = 0`), whereas a generic spacetime filter need not preserve $\ker E^{(1)}$ (`8_checks.py` tests both cases).

**What this would need.** An explicit full-tensor renormalization and finite-ambiguity prescription for `(6.13)` with verified Ward/Bianchi conservation, together with specification of the smearing map $S$ and proof that $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$ (or a bound on any residual violation).

### 1.8 "In Appendix E we show that first order gravity satisfies Lorentzian axioms under which amplitudes on closed spacetimes determine a Hilbert space on a cut and a trace on boundary observables. These axioms are equivalent to the Euclidean axioms of [36] when the Euclidean cylinder has finite trace." (Section 1 / Appendix E, p. 5, pp. 76–80)

**The paper shows** an operator-algebraic theorem in Appendix E.2 (`(E.6)`–`(E.14c)`): *assuming* a functional $\zeta_L$ on cobordisms satisfies Axioms 1–5 (`(E.1a)`–`(E.5)`, including finite compact-energy trace $\zeta_L(\mathrm{cl}_\Sigma(F_{\Sigma,g}^\dagger F_{\Sigma,h})) < \infty$), analytic continuation of boundary time/boost translations yields a Hilbert algebra, a bounded-below Hamiltonian, and an isometric intertwiner $V$ to a Euclidean theory satisfying the axioms of `[36]`, with positive integer sector weights $m(\mu)$.

**The paper claims** in Appendix E.3 (`(E.15)`–`(E.18)`) that first-order gravity realizes Axioms 1–5. However, Axiom 5 on the causal-diamond sector (`(E.17)`) directly imports `d_D = dim H_D < infinity` from `(5.39c)`, and Axiom 5 on the AdS boundary (`(E.18)`) directly imports `Z_beta < infinity` from `(5.45)`–`(5.46)`. Moreover, `(E.15a)` assumes closing a cobordism in the path integral equals `Tr_{H_Sigma}(a_hat)`—which is precisely the gluing/factorization property questioned in Sections 1.4, 4.5, and 4.6.

**What this would need.** Independent verification of `(5.39c)`, `(5.45)`, and path-integral-to-trace identity `(E.15a)` before Appendix E.3 can discharge the hypotheses of Appendix E.2.

---

## 2. The Conclusion, sentence by sentence

The paper has no separate numbered "Conclusion" section at the end of Section 6; its concluding synthesis of claims appears in the Abstract (p. 1) and the Section 1 overview (pp. 4–5). Below we dissect each numbered claim from those synthesis statements against what was derived.

### 2.1 "Starting from first order gravity, we solve the gravitational constraints on intersecting null cones of a bulk subregion and obtain the reduced phase space at finite $G_N$." (Abstract, p. 1)

**The paper shows** this locally on smooth caustic-free truncated null cones `(e, e_Sigma) in B_epsilon` (`(3.18)`–`(3.19)`), deriving the Raychaudhuri clock `(3.27)` and symplectic form `(3.42b)`, `(A.14)`, `(A.39)`.

**The paper assumes** an invertible tetrad and a single Plebański simplicity branch `(3.4)`, smooth data without caustics inside each diamond, and a globally hyperbolic cover `(3.31)` whose overlapping diamonds match `(e_i, omega_i)` up to local Lorentz gauge.

### 2.2 "We promote its canonical Poisson brackets to commutation relations and use deformations of the reduced action to define an algebra of observables." (Abstract, p. 1)

**The paper shows** the Weyl relations `(4.20)` for linear canonical variables and the Buchholz–Fredenhagen generators `S_I(F)` in `(4.1)`–`(4.2e)`.

**The paper assumes** in `(4.2d)`–`(4.2e)` that *unitary representations* satisfying the nonlinear field-shift identity `S_I(F^s + Delta_s I) = S_I(F)` and causal factorization actually exist for the full four-dimensional constrained reduced action, so that the supremum seminorm `||x||_u = sup_pi ||pi(x)||` is non-degenerate. No such representation is constructed beyond the quadratic/Gaussian Fock space at fixed area.

### 2.3 "Equipped with this, we use Gaussian wavefunctions of canonical pairs to construct a nonperturbative Hilbert space representation, for which this algebra generates a type I factor." (Abstract, p. 1)

**The paper shows** that on the incoming fixed-area Fock space $\mathcal{K}_{\mathscr{A}}$ `(4.7)`–`(4.11)`, rank-one projectors generate $\mathcal{B}(\mathcal{K}_{\mathscr{A}})$, and that *if* $\omega$ is a pure extension of $\langle \Omega_{\mathscr{A}} | \cdot | \Omega_{\mathscr{A}} \rangle$ to $\mathcal{A}$ (choosing one pure extension via `[60]` in `(4.16)`, a standard existence step once a nonzero $C^*$-algebra and subalgebra exist, without claiming uniqueness), then the GNS representation $\pi_\omega$ is irreducible and hence $\pi_\omega(\mathcal{A})'' = \mathcal{B}(\mathcal{H}_\omega)$ is a type $\mathrm{I}_\infty$ factor `(4.17)`. Note also that a finite set of bosonic modes remains infinite-dimensional unless occupation numbers are bounded by a confining energy/clock constraint, and finite Fock occupation truncation modifies `[q, p] = i hbar I`.

**The paper assumes** that `H_omega` carries nontrivial unitary area-changing observables `U_M = S_{I_0}(V_M)` in `(4.18)`, that the intended representation is compatible with the nonlinear dynamical relations `(4.2d)–(4.2e)`, and that the choice of pure extension $\omega$ does not affect target observables (Footnote 20 explicitly defers unitary equivalence across choices of $\omega$ to future work).

### 2.4 "By composing amplitudes between states prepared on null cones, we then obtain a Lorentzian path integral in which each sum over intermediate states converges absolutely." (Abstract, p. 1)

**The paper shows** in `(4.29)`–`(4.31)` a pure Hilbert-space identity: for any unitary operators $U_1, U_2$ on a Hilbert space and normalized vectors $|\phi\rangle, |\psi\rangle$, inserting a resolution of the identity $\sum_\alpha |e_\alpha\rangle\langle e_\alpha| = \hat{1}$ satisfies $\sum_\alpha |\langle\phi|U_2|e_\alpha\rangle\langle e_\alpha|U_1|\psi\rangle| \le \|\phi\|\|\psi\|$ by Cauchy–Schwarz.

**What this would need.** This inequality applies to already constructed Hilbert vectors and bounded unitary operators on $\mathcal{H}_\omega$. It does not establish finiteness of closed thermal traces $\mathrm{Tr}(C^\dagger C) < \infty$ or define the interacting generator `Q(H_c)` / `e^{Xi_hat}` on $\mathcal{H}_\omega$, nor does it prove that the formal path-integral measure `(4.5)` equals `(4.18)` beyond perturbation theory.

### 2.5 "As a check, we compute the amplitude for graviton pair creation and annihilation on a null cone nonperturbatively in $G_N$ and find a finite closed form expression, even though expanding first in $G_N$ yields a logarithmic divergence." (Abstract, p. 1)

**The paper shows** a clean exact sum in `(4.33)`: $\sum_{k=1}^\infty 2(\Delta q_k)^4 e^{-2ik/s} = \mathrm{Li}_2(e^{-2i/s})/(2s^2)$ for $(\Delta q_k)^2 = 1/(2sk)$, which is finite for every $s > 0$ while its termwise Taylor expansion yields $\frac{G_N^3}{3!}\frac{\partial^3}{\partial G_N^3}[\dots]|_{G_N=0} = -\frac{i}{s^3}\sum_{k=1}^N \frac{1}{k} = -\frac{i}{s^3}[\log N + O(1)]$ in `(4.34)` (exact rational Taylor coefficient $-i H_N$ verified in `8_checks.py`, where `|_{G_N=0}` applies to the derivative and leaves the outer $G_N^3$ factor intact).

**The paper assumes** two external choices in `(4.32)`–`(4.34)`: (1) a single fixed angular harmonic `(l, m, p)` (suppressing the sum over angular harmonics, which would multiply by $(2l+1)$), and (2) an affine shift `1/(s omega_1)` proportional to $G_N$ in the second source operator, motivated heuristically in Footnote 17 rather than derived from gravitational backreaction of the inserted pair.

### 2.6 "We next use diffeomorphism invariance of the path integral to show that a macroscopic causal diamond with a given maximum size has a finite dimensional Hilbert space." (Abstract, p. 1)

**The paper claims** that $\dim \mathcal{H}_{\mathscr{D}} < \infty$ follows from `(5.19)`, `(5.29)`, and `(5.38)`.

**What this would need.** Three unmet obligations block this deduction: (a) **Uniform cutoff removal & occupation budget** (`(5.19)`): `(4.22)` is un-normal-ordered and has divergent Gaussian expectation on $|\Omega_{\mathscr{A}}\rangle$ in both radial and angular modes (removing $|\Omega_{\mathscr{A}}\rangle$ from the form domain, though divergent expectation in one vector does not by itself imply an empty finite-clock sector or absence of a dense domain, as shown by $T e_n = 2^n e_n$, $|\psi_n|^2 = 2^{-n}$), while `(C.15a)`–`(C.16d)` only handle finite-resolution sets $\mathcal{L}$, `(5.16)` uses a heuristic for noncommuting operators (fn. 18), and finite bosonic mode sets still need an occupation/confining bound; (b) **Clock `(5.2)` vs transverse focusing `(D.40)`**: `(5.2)` omits Appendix D.3's $\Theta_{(n)}$ focusing functional `Q[h]` (`(D.38)–(D.46c)`), leaving open whether orthogonal high-$l$ states violate finite rank via the spectral Markov bound $\mathrm{rank}\,\mathbf{1}_{[0,\Lambda]}(T) \ge m(1 - E/\Lambda)$ (and because $[P_{\mathrm{clock}}, P_Q] \neq 0$ in general, joining both cutoffs requires a declared joint closed subspace or combined positive constraint rather than raw projector multiplication); (c) **Cut-gluing under relative boost** (`(5.38)`): `(5.29)` evaluates the uncut correlator using perturbative saddle expansion while assuming the non-local clock projector `P_D` commutes with closing the cut at $S$ under a relative boost without extra corner/horizon dressing terms or closed-trace divergence.

### 2.7 "and hence that its area operator has a discrete spectrum." (Section 1, p. 4)

**The paper shows** trivially in `(5.40)` that if $\dim \mathcal{H}_{\mathscr{D}} = d_{\mathscr{D}} < \infty$, any self-adjoint operator on $\mathcal{H}_{\mathscr{D}}$ has at most $d_{\mathscr{D}}$ eigenvalues.

**What this would need.** Since discreteness here is solely a corollary of $\dim\mathcal{H}_{\mathscr{D}} < \infty$, it inherits every gap in Claim 2.6 above.

### 2.8 "From the Lorentzian trace we obtain the Bekenstein Hawking entropy for marginally trapped surfaces and calculate its logarithmic correction for large Schwarzschild black holes, recovering at one loop the coefficient Sen obtained through Euclidean methods." (Abstract, p. 1)

**The paper shows** the exact arithmetic linking `(5.58)`, `(5.67c)`, `(5.68)`, and `(5.69)`.

**The paper assumes** in `(5.66)` that the full Lorentzian trace `Z(ℓ)` over $\mathcal{H}_{\mathscr{D}}$ can be evaluated by expanding around a classical Schwarzschild saddle satisfying $\Theta_{(\ell)}|_S = 0$ and that UV divergences cancel across cyclic vs separate gluings, while Footnote 23 pins $x = (1-\epsilon)r_h/\ell(\mathscr{D}) = \sqrt{257/347}$ rather than leaving $\ell(\mathscr{D})/r_h$ arbitrary.

### 2.9 "With the boundary conditions held fixed, we show in Section 5.4 that a state prepared on a connected slice can also be represented by an entangled superposition on two disconnected spatial components, realizing the algebraic criterion for ER = EPR derived by [35]." (Section 1, p. 4)

**The paper claims** that `(5.73)` removes non-factorizing spatial topology sectors.

**What this would need.** As shown in Section 1.4, `(5.71)` presupposes single-boundary trace factorization $\langle\mathscr{M}_1|\mathscr{M}_2\rangle = \mathrm{Tr}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$, leaving no room for the baby-universe variance that `[74]` studies.

### 2.10 "We end by deriving the semiclassical Einstein equations to one loop as the low energy limit of this theory." (Abstract, p. 1)

**The paper shows** classical stationarity `(6.4)` at $\hbar\to 0$ (assuming sharp coherent states in $\mathcal{H}_{\mathscr{D}}$ and exact `(4.2d)` shift invariance) and the formal second-variation identity `(6.12)`–`(6.13)`.

**What this would need.** As shown in Section 1.7, Appendix D.2 (before `(D.21)`, citing `(6.14)`) explicitly subtracts the local vacuum singularity before coincidence, leaving open the full tensor prescription in `(6.13)`, finite renormalization ambiguities, Ward/Bianchi conservation, and verification that the smearing map $S$ preserves $\ker E^{(1)}$ and the constraint subspaces.

---

## 3. What enters from nowhere: the imported machinery

The table below lists the mathematical structures, assumptions, and constructions that enter the argument without derivation from first principles in the paper.

| Imported thing | First appears (Source location) | Would have to be | The paper gives |
|---|---|---|---|
| Invertible tetrad & single Plebański branch | `(3.4)`, p. 12 | Derived or constrained quantum mechanically across signature/orientation branches | Chosen classical solution of $\mathfrak{S} = 0$ (`(3.4)`) with invertible tetrad |
| Caustic-free cap domain $\mathscr{B}_\epsilon$ & diamond cover | `(3.18)`, `(3.31)`, pp. 14–17 | Quantized on a single cover-independent measure/Hilbert space | Classical existence of convex normal covers `(3.31)`; no quantum cover sum |
| Unitary representations of nonlinear `(4.2d)`–`(4.2e)` | `(4.2d)`–`(4.2e)`, p. 25 | Constructed for the full constrained 4D gravitational action $I$ | Axiomatic `C*`-seminorm definition assuming unitary $\pi$ exist |
| Fiducial Gaussian centers $(q_j^0, p_j^0)$ and widths $\Delta q_j$ | `(4.7)`, p. 27 | Shown unitarily equivalent or physically selected | Arbitrary positive widths $\Delta q_j > 0$ fixing all moments at finite $G_N$ |
| Kadison–Singer pure extension $\omega$ to $\mathcal{A}$ | `(4.16)`, p. 29 | Constructed / verified compatible with `(4.2d)` and observable extension dependence | Non-constructive Hahn–Banach / Kadison–Singer `[60]` existence choice; uniqueness not claimed and equivalence deferred (fn. 20) |
| Unitary cap evolution $U_{\mathscr{M}} = S_{I_0}(V_{\mathscr{M}})$ | `(4.18)`, p. 29 | Shown well-defined and self-adjoint for nonlinear $H_c$ | Asserted assuming $I_0 + V_{\mathscr{M}}$ shares reduced phase space and constraints |
| Un-normal-ordered shear integral $\widehat{\Xi}_y(v)$ | `(4.22)`, p. 30 | Regulated/renormalized with uniform `(L, K)` cutoff removal and occupation budget on $\mathcal{K}_{\mathscr{A}}$ | Pointwise square sum `(4.22)` with divergent $\langle\widehat{\Xi}_y(v)\rangle_{\Omega_{\mathscr{A}}}$ (removing $|\Omega_{\mathscr{A}}\rangle$ from form domain without proving empty sector) |
| Area-scaled affine shift $1/(s\omega_1) \propto G_N$ | `(4.32)`, p. 33, fn. 17 | Derived dynamically from pair backreaction | Inserted by hand into the second boundary unitary |
| Noncommuting tail heuristic for `1 - <Omega_A\|Psi_L>` | `(5.16)`, p. 37, fn. 18 | Operator bound on noncommuting $\widehat{\varrho}_S$, $\hat{\mathfrak{a}}$, and $\widehat{\Xi}_y(v)$ | Classical Wigner integral bound `(C.16c)` explicitly flagged as a heuristic (fn. 18) |
| Boost-invariant cut gluing at $S$ with $P_{\mathscr{D}}$ active | `(5.38)`, p. 43 | Proof that cutting at $S$ commutes with $P_{\mathscr{D}}$ under relative boost | Asserted via diffeomorphism invariance of uncut `(4.5)` |
| Transverse focusing bound $\int \Theta_{(n)} d\mathrm{A} \le Q_*$ | `(D.38)`–`(D.40)`, pp. 73–74 | Reconciled with $P_{\mathscr{D}}$ (`(5.2)`) via a declared joint subspace or combined constraint (since `[P_clock, P_Q] != 0`) | Imposed only in Appendix D.3; absent from $\widehat{\bar{u}}_* \le \ell(\mathscr{D})$ |
| Unconditional net convergence on disjoint $\mathrm{AdS} \sqcup \mathscr{D}$ | `(5.44)`, p. 44 | Derived before assuming $\mathrm{Tr}(C^\dagger C) < \infty$ | Asserted for arbitrary finite nets $F$, equivalent to assuming `(5.45)` |
| Ground-state projection $Q_0 \in \mathcal{M}_\partial$ | p. 45 (`[17]`) | Proved for the nonperturbative AdS boundary algebra | Cited from perturbative holographic reconstruction `[17]` |
| Marginality $\Theta_{(\ell)}|_S = 0$ in `Tr(C_b^\dagger C_b)` | `(5.51)`, `(5.66)`, pp. 45, 48 | Operator projector on $\mathcal{H}_{\mathscr{D}}$ | Classical condition on the Schwarzschild saddle in `(5.66)` |
| Single-boundary trace ansatz $\langle\mathscr{M}_1|\mathscr{M}_2\rangle = \mathrm{Tr}(N_1^\dagger N_2)$ | `(5.71)`, p. 50 | Derived from 4D path integral including multi-boundary wormholes | Assumed by inserting single-boundary basis at both ends |
| Coincidence-limit tensor prescription in `(6.14)` | `(6.14)`, `(D.21)`, pp. 54, 71 | Full renormalized tensor source in `(6.13)`, controlled finite ambiguities, Ward/Bianchi conservation, and verified `S(ker E^(1)) <= ker E^(1)` | Appendix D.2 subtracts the local vacuum singularity before coincidence `[33, 63]`; full tensor ambiguities and smearing kernel preservation remain open |

---

## 4. The mathematics, in plain terms

Each subsection isolates one mathematical module of the paper, states what holds in our checks, identifies where an assumption or obstruction enters, and specifies the **Repair (and price)**.

### 4.1 The JT gravity prologue (Section 2, pp. 5–11)

**The paper shows** in `(2.1)`–`(2.15)` a clean two-dimensional control case. Using global $\mathrm{AdS}_2$ coordinates $(\tau, \sigma)$ and caps at $\lambda_c = \epsilon w/2$, the normalized affine clock reading is
$$u_*(w) = L_{\mathrm{AdS}}\frac{\sinh[w/(2L_{\mathrm{AdS}})] - \sinh(\epsilon w/(2L_{\mathrm{AdS}}))}{\cosh(\epsilon w/(2L_{\mathrm{AdS}}))},$$
which increases strictly with width $w$ from $0$ (`u_* -> L_AdS sinh(w/(2L_AdS))` as $\epsilon \to 0$, checked in `8_checks.py`). Integrating the null constraint `(2.5)` shows that matter shock $\partial_u\varphi$ lowers $\Phi(S_R)$ at fixed $u_*$. Even with $\Phi(S_L), \Phi(S_R)$ and the matter state $|\xi\rangle$ fixed, the homogeneous dilaton mode $\Delta\Phi = c\sin\tau/\cos\sigma$ in `(2.9b)` vanishes at both corners and leaves $p_{u_*}$ unbounded, so the phase-modulated states $\Psi_n(u_*) = h(u_*) e^{2\pi i n F(u_*)}|\xi\rangle$ in `(2.14a)` are orthonormal, separated by the Weyl dilation $\mathcal{Q}(u_* p_{u_*})$ in `(2.15)`, and enter `Tr(W) = N e^{-2\pi(\mathscr{K}_L+\mathscr{K}_R)/\hbar} -> infinity` in `(2.17b)`.

**Repair (and price):** None required for Section 2 as a 2D contrast model; its role is to motivate why 4D requires shear-clock coupling.

### 4.2 Classical 4D null-cone phase space and Raychaudhuri clock (Section 3 & Appendices A–B, pp. 11–24, 54–64)

**The paper shows** how Plebański constrained BF theory `(3.2)`–`(3.5)` reduces to Einstein's equations on the invertible branch `(3.4)` and how the boundary action `(3.15a)`–`(3.15b)` cancels normal variations of the spin connection `(3.9)`. Along an expanding null cone with $v = \varrho/\varrho_S \in [\epsilon, 1]$, the Raychaudhuri equation `(3.25f)` integrates explicitly to `(3.26b)`–`(3.27)`:
$$u_*(y) = p_{\epsilon,y}[u(1,y) - u(\epsilon,y)] = \varrho_S(y)\int_\epsilon^1 e^{\Xi_y(v)}\,dv, \qquad \Xi_y(v) = \frac{1}{8}\int_\epsilon^v s\,(\partial_s\bar{q})^{AB}\partial_s\bar{q}_{AB}\,ds.$$
SymPy check (`plebanski_and_raychaudhuri_clock` in `8_checks.py`) confirms that $\varrho'(u) = p_{\epsilon,y} e^{-\Xi_y(\varrho/\varrho_S)}$ satisfies `(3.25f)` identically and that $u_*(y)$ is invariant under positive rescaling of $u$. Appendix A.2–A.3 computes the reduced symplectic form `(3.42b)` and `(A.14)`, `(A.39)` on caustic-free truncated null cones $\mathscr{B}_\epsilon$.

**What is missing:** Everything here is classical and restricted to smooth, caustic-free domains `(3.18)`. When caustics form (`Fig. 8`, `Fig. 10`), the paper glues overlapping classical diamonds `(3.30)`–`(3.31)`, but never constructs a quantum sum over covers or a measure invariant under changing covers beyond formal gauge invariance.

**Repair (and price):** Explicitly restrict Section 3's reduced phase space to the fixed-cover classical symplectic sector `(3.19)` and state cover-independence at finite $\hbar$ as an open quantization obligation.

### 4.3 Observable algebra and Kadison–Singer extension (Sections 4.1–4.2, pp. 24–29)

**The paper shows** that on the fixed-area Gaussian Fock space $\mathcal{K}_{\mathscr{A}}$ `(4.7)`–`(4.11)`, smeared canonical operators generate all rank-one projections `|u><v|` (`(C.19b)`–`(C.22)`), so $\mathcal{M}_{\mathscr{A}} = \mathcal{B}(\mathcal{K}_{\mathscr{A}})$.

**The paper assumes** two large leaps to pass to the full algebra $\mathcal{A}$:
1. In `(4.2d)`–`(4.2e)`, $\mathcal{A}$ is defined by taking the supremum norm over unitary representations satisfying the nonlinear field-shift relation $S_I(F^s + \Delta_s I) = S_I(F)$. No non-trivial unitary representation of `(4.2d)`–`(4.2e)` is constructed for 4D gravity, and finite bosonic mode sets remain infinite-dimensional without a confining/occupation bound (while finite Fock occupation truncation alters `[q, p] = i hbar I`).
2. In `(4.16)`, choosing one pure extension $\omega$ of the Gaussian state from $\mathcal{B}(\mathcal{K}_{\mathscr{A}})$ to $\mathcal{A}$ via `[60]` is a standard existence step once a nonzero $C^*$-algebra and genuine subalgebra are established; the paper does not claim uniqueness and Footnote 20 explicitly defers unitary equivalence across choices of $\omega$ to future work, leaving open which observables depend on $\omega$.

**Repair (and price):** Replace the claim of a canonical nonperturbative Hilbert space with the conditional phrasing: *conditional on constructing a unitary representation compatible with `(4.2d)`–`(4.2e)`, specifying a confining/occupation budget, and tracking observable dependence on the pure extension $\omega$.*

### 4.4 The $\mathrm{Li}_2(e^{-2i/s})$ pair amplitude and $G_N \to 0$ limit exchange (Section 4.4, pp. 31–34)

**The paper shows** in `(4.29)`–`(4.31)` that inserting an orthonormal basis between unitary evolution operators on $\mathcal{H}_\omega$ converges absolutely by Cauchy–Schwarz (which applies to already constructed Hilbert vectors and unitaries and does not establish closed thermal trace finiteness $\mathrm{Tr}(C^\dagger C) < \infty$). In `(4.32)`–`(4.33)`, for a single angular harmonic and radial modes $k \ge 1$ with $(\Delta q_k)^2 = \frac{1}{2sk}$, the connected pair amplitude sums to
$$\lim_{N\to\infty} 2\sum_{k=1}^N (\Delta q_k)^4 e^{-2ik/s} = \frac{\mathrm{Li}_2(e^{-2i/s})}{2s^2},$$
which converges absolutely for every $s = \mathscr{A}/(4G_N\hbar) > 0$, whereas its finite-$N$ Taylor expansion yields $\frac{G_N^3}{3!}\frac{\partial^3}{\partial G_N^3}[\dots]\big|_{G_N=0} = -\frac{i}{s^3}\sum_{k=1}^N \frac{1}{k} = -\frac{i}{s^3}[\log N + O(1)]$ in `(4.34)`. The Taylor notation `(G_N^3/3!) ∂^3/∂G_N^3[...]|_{G_N=0}` is algebraically sound: `|_{G_N=0}` applies to the derivative, leaving the exterior $G_N^3$ factor intact (exact rational cubic coefficient $-i H_N$ verified in `8_checks.py`).

**What is imported:** First, the phase rotation `1/(s omega_1) ~ G_N` in `(4.32)` is inserted by hand into the second boundary unitary (motivated heuristically in Footnote 17 by string-brane analogies), rather than arising from dynamical gravitational interaction. Second, `(4.33)` sums over only one fixed angular harmonic, avoiding the $(2l+1)$ angular multiplicity sum.

**Repair (and price):** State explicitly that `(4.33)`–`(4.34)` is a sound one-angular-mode kinematic model with an externally prescribed $O(G_N)$ shift, not a dynamical 4D multi-harmonic gravitational amplitude.

### 4.5 The UV zero-point divergence and angular vs transverse cutoffs (Sections 4.3, 5.1, Appendix C.2, Appendix D.3)

This is the most consequential technical gap in the paper's proof that $\mathcal{H}_{\mathscr{D}}$ is non-trivial and finite-dimensional.

**The paper shows** in `(4.21a)`–`(4.22)` that the unimodular metric $\bar{q}_{AB}(z^1, z^2)$ has $\det\bar{q} = 1$ and DeWitt metric $\mathrm{diag}(1, e^{2z^1})$, so
$$\widehat{\Xi}_y(v) = \frac{1}{4}\int_\epsilon^v s\left[(\partial_s \hat{z}^1)^\dagger \partial_s \hat{z}^1 + (\partial_s \hat{z}^2)^\dagger e^{2\hat{z}^1}\partial_s \hat{z}^2\right]ds$$
is formally nonnegative.

**Where the construction has open gaps (`8_proofs.lean` `zero_point_angular_sum_diverges`, `second_arg_invariant_pred_unbounded_and_penalty_bound`, `two_cutoff_mode_cost_bounds`, `infinite_mean_finite_cutoff_mass`, and `spectral_markov_rank_bound`):**
1. **Un-normal-ordered UV zero-point divergence and uniform cutoff removal:** Equation `(4.22)` has *no* normal ordering (`: ... :`), because positivity $\widehat{\Xi}_y(v) \ge 0$ is needed for the lower bound `(5.21c)` $\widehat{\bar{u}}_* \ge (1-\epsilon)(\widehat{\mathscr{A}}/4\pi)^{1/2}$. On the Gaussian state `|Omega_A>` of `(4.7)`, each mode contributes a positive Heisenberg zero-point variance (`~ k / s` from `(4.32)` and `(D.41)` — though the nonlinear operator also needs an explicit mode-normalization lemma linking `(4.7)`, `(4.32)`, and `(D.41)`). Summing over angular harmonics $l \ge 2$ (`sum_{l=2}^L (2l+1) = (L+1)^2 - 4`) makes $\langle \Omega_{\mathscr{A}} | \widehat{\Xi}_y(v) | \Omega_{\mathscr{A}} \rangle = +\infty$, removing `|Omega_A>` from the form domain. An infinite expectation in one vector does not by itself establish an empty finite-clock sector or absence of a dense domain (for instance, `T e_n = 2^n e_n` with `|psi_n|^2 = 2^{-n}` has infinite expectation yet finite-cutoff probability `1 - 2^{-N}` and a dense finite-support domain, consistent with `(5.4)–(5.19)` and `infinite_mean_finite_cutoff_mass`). The sharper gap is that `(C.15a)`–`(C.16d)` only check a *finite* set $\mathcal{L}$ (`"For the finite set L of reduced canonical pairs"` on p. 66), `(5.16)` relies on Footnote 18's `"heuristic for the noncommuting operators in (4.26)"`, no uniform `(L, K)` cutoff-removal bound is proved, and finite bosonic mode sets admit unbounded occupation numbers without a confining budget.
2. **Clock `(5.2)` vs Appendix D.3's $\Theta_{(n)}$ transverse focusing (`(D.38)`–`(D.46c)`):** In `(4.22)` and `(4.26)`, $\widehat{\Xi}_y(v)$ contains only $\partial_v \hat{z}^\alpha$ and no angular derivatives $\mathring{\nabla}_A$, and `(5.2)` enforces only $\widehat{\bar{u}}_* \le \ell(\mathscr{D})$ without Appendix D.3's transverse focusing functional `Q[h]` (`(D.40)`). Classical amplitude rescaling does not establish infinitely many mutually orthogonal quantum states under one spectral cutoff, nor does omitting $\mathring{\nabla}_A$ in `(4.22)` settle whether the constrained quantum operator is angular-blind. Instead, the decisive target is the spectral Markov rank bound (`spectral_markov_rank_bound` in `8_proofs.lean`): for $m$ orthonormal form-domain states with $\langle e_i, T e_i \rangle \le E < \Lambda$, $\mathrm{rank}\,\mathbf{1}_{[0,\Lambda]}(T) \ge m(1 - E/\Lambda)$, paired with `two_cutoff_mode_cost_bounds` (`k^2 + l(l+1) <= B k -> k <= B` and `l(l+1) <= B^2`). (Notice also that the second term in `(D.40)`, $\frac{v^2}{8}|\partial_v h_I|^2$, matches the radial derivative weight in `(4.22)` via $\frac{v}{8} - (1-v)\frac{v}{8} = \frac{v^2}{8}$, verified in `8_checks.py`.)

**Repair (and price):** Either (a) impose a uniform `(L, K)` cutoff and confining/occupation budget—making $\mathcal{H}_{\mathscr{D}}$ a regulated cutoff space with explicit regulator dependence—or (b) combine $\widehat{\bar{u}}_*$ with $\widehat{Q}[h] \le Q_*$ via a declared joint closed subspace, combined positive constraint operator, or sequential protocol (because `[P_clock, P_Q] != 0` in general, as verified in `8_checks.py`, raw projector multiplication `P_clock P_Q` is neither self-adjoint nor a projector), and replace Footnote 18's heuristic bound with a proved noncommuting resolvent-tail estimate.

### 4.6 The cycle-permutation finite-dimension proof (Section 5.2 & Appendix D.2, pp. 38–44, 70–73)

**The paper shows** an ingenious contradiction strategy:
- In `(5.29)` / `(D.19)`, a relative boost $\ell_R^a \mapsto e^\eta \ell_R^a$ scales the flat-space vacuum shear correlator across $S$ by $\frac{4e^\eta}{(1+e^\eta)^2} = 1 - \tanh^2(\eta/2)$, producing $\delta_\eta = \langle 0 | \Delta_\eta \widehat{\mathcal{O}} | 0 \rangle > 0$ (`(5.34)`).
- In `(D.35)`–`(D.36)`, suppressing $|\langle \Delta_\eta \widehat{\mathcal{O}}\rangle|$ below $\delta_\eta/2$ forces normal-ordered shear energy $\int g^2 \langle :\widehat{\sigma}_\perp^2: \rangle du \gtrsim c_f/d$, whereas the uncut smooth background preparation $C_b$ has $O(c_f B/b^2)$.
- If $\dim\mathcal{H}_{\mathscr{D}} = \infty$, partitioning $[0, s_*]$ into narrow intervals finds an infinite-dimensional interval $I$; grouping states into cycles of length $r$ with at most 1 outside state gives variance $\le (\Delta s)^2 + \frac{s_*^2}{r e^{-s_*} m_{b,\mathscr{D}}}$ (`(D.25)`), forcing $|\langle \Delta_\eta \widehat{\mathcal{O}}\rangle_P| \le \delta_\eta/2$ and `Z_P[X] <= 0 < Z[X]` (`(5.38)`).

**Where the assumptions enter:** In addition to assuming $\mathcal{H}_{\mathscr{D}}$ is nontrivial (`5.19`), `(5.38)` assumes that cutting and cyclically gluing $\mathcal{H}_{\mathscr{D}}$ at $S$ under a relative boost commutes with $P_{\mathscr{D}}$ exactly as an identity resolution `(4.29)` without extra corner/edge-mode dressing terms, and uses a one-loop semiclassical saddle evaluation (`(5.28a)`) for `Z[X] > 0` inside a supposedly nonperturbative proof.

**Repair (and price):** State `(5.38)` as conditional on non-triviality of $\mathcal{H}_{\mathscr{D}}$, exact boost-cut invariance of $P_{\mathscr{D}}$, and the one-loop dominance estimate `(D.36)`.

### 4.7 Disjoint AdS boundary spectrum from `dim H_D < infinity` (Section 5.2, pp. 44–45)

**The paper claims** in `(5.44)`–`(5.46)` that because $\dim \mathcal{H}_{\mathscr{D}} < \infty$, closing a thermal AdS cylinder *disjoint* from $\mathscr{D}$ with the zero-mean insertion $\mathbf{1}_I(\widehat{\mathscr{A}}) - p\hat{1}$ on $\mathscr{D}$ forces $Z_\beta = \mathrm{Tr}(e^{-\beta(\hat{H}-E_0)}) < \infty$.

**Where the argument is circular (`8_proofs.lean` `nat_prefix_sum_unbounded_iff_neg_mul_unbounded_below`, `disjoint_product_l1_sum_factorizes`, and `disjoint_cut_paired_zero_vs_neg_subset`):** The two spacetime components $\mathscr{D}$ and the AdS cylinder are completely disjoint. The finite partial sum `(5.44)` over $F \subset \mathbb{N} \times \{1,\dots,d_{\mathscr{D}}\}$ factors as $\sum_{(i,a)\in F} w_i v_a (\mathbf{1}_I(\mathscr{A}_a) - p)$. For $v = (1/2, 1/2)$, $p = 1/2$, and $w_i = 1$, paired rows cancel to $+1/4 - 1/4 = 0$ while finite subsets of negative entries grow as $-N/4$; more generally, $\sum_{i,a}|w_i c_a| = (\sum_i w_i)(\sum_a |c_a|)$. As proved in `8_proofs.lean`, if $\sum_i w_i$ is unbounded, choosing negative entries drives finite subsets below any negative bound `-M`. Therefore, asserting unconditional net convergence over arbitrary finite sets $F$ *is already equivalent to assuming $\sum_i w_i < \infty$* (trace-class $C^\dagger C$ on the AdS cylinder). A finite-dimensional disjoint factor $\mathcal{H}_{\mathscr{D}}$ adds zero information about whether $\sum_i w_i$ converges.

**Repair (and price):** Drop the claim that finite-dimensionality of a disjoint causal diamond forces discreteness of the AdS boundary Hamiltonian; instead, treat $Z_\beta < \infty$ as an independent hypothesis on the AdS boundary theory (which matches how Appendix E.2 actually uses `(5.45)`).

### 4.8 Schwarzschild entropy, `q = 257/302`, and Sen's `106/45` (Section 5.3, pp. 45–49)

**The paper shows** exact algebraic consistency (`8_proofs.lean` `sen_log_coefficient_and_fn23_consistency`):
- Gauss equation `(5.67b)` holds identically on both Schwarzschild ($R[q] = 2/r_h^2$, $2K^{ab}K^{(n)}_{ab}=0$, $-2 R_{abcd}\ell^a n^b \ell^c n^d = 2/r_h^2$) and flat-space spheres ($R_{abcd}=0$, $2K^{ab}K^{(n)}_{ab} = -2/r^2 = R[q] + 2\Theta_{(\ell)}\Theta_{(n)}$).
- `(5.67c)` gives $\frac{53}{45(4\pi)^2} \cdot (8\pi)^2 \cdot \frac{1}{2} = \frac{106}{45}$.
- `(5.68)` shifts the exponent by $+1/2$ from `(5.66)`'s measure `ds_b / sqrt(4 pi s_b)` to $\alpha = \frac{257}{90}$, solving $\frac{q}{1-q} = 2\alpha = \frac{257}{45} \implies q = \frac{257}{302}$.
- `(5.69)` converts area to fixed mass $M$: $\frac{q}{2(1-q)} - \frac{1}{2} = \frac{106}{45}$.
- Footnote 23 (`(5.61)`) gives $q = \frac{2x^2}{1+x^2}$ and $\frac{q}{2(1-q)} = \frac{x^2}{1-x^2}$; at $x^2 = \frac{257}{347}$, this evaluates to $q = \frac{257}{302}$ and respects $q^2 < x^2 < q$ (`(5.54b)`–`(5.54c)`).

**What is incomplete:** As noted in Sections 1.1–1.2, marginality `(5.51)` is imposed on the classical saddle in `(5.66)`, not on $\mathcal{H}_{\mathscr{D}}$, and p. 47 treats $\ell(\mathscr{D})/r_h$ as an arbitrary ratio while the thermal calculation pins $x = (1-\epsilon)r_h/\ell = \sqrt{257/347}$.

**Repair (and price):** Document the pinned value $x = \sqrt{257/347}$ explicitly and clarify that `(5.67c)`–`(5.69)` is a saddle-point trace evaluation restricted to smooth $R_{ab}=0$ backgrounds with assumed UV cancellation across cyclic vs separate gluings.

### 4.9 Two-boundary gluing and two-sided horizon correlator (Section 5.4, pp. 49–51)

**The paper shows** that for an entangled quadrupole pair state `(5.75)`, summing thermal modes gives `(5.76)` $-\frac{c_\perp}{(u_L + u_R)^2}$ (confirmed to $10^{-10}$ by quadrature in `8_checks.py`) and `(5.77b)` $\frac{2 c_\perp^2}{(u_L + u_R)^4}$.

**The paper assumes** in `(5.71)` that $\langle \mathscr{M}_1 | \mathscr{M}_2 \rangle = \mathrm{Tr}_{\mathcal{H}_\Sigma}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$, which presupposes single-boundary completeness and therefore sets the Schur Gram residual $S = G_{CC} - G_{CP} G_{PP}^+ G_{PC}$ (checked on exact rational PSD Gram data in `scripts/gram_audit.py` and `gram_orthogonal_residual_iff_in_span` / `gram_example_schur_witness` in `8_proofs.lean`) and any baby-universe / wormhole variance $\Delta_{\mathrm{BU}}$ to zero by assumption rather than deriving their absence.

**Repair (and price):** Replace the claim that `(5.73)` resolves `[74]` with the conditional phrasing: *under the single-boundary trace-pairing ansatz `(5.71)`, connected fillings lie in $\mathcal{H}_\Sigma \otimes \mathcal{H}_\Sigma^*$; whether 4D Lorentzian gravity satisfies `(5.71)` with vanishing Schur residual $S = 0$ remains open.*

### 4.10 Semiclassical limit and one-loop backreaction (Section 6 & Appendix D.1–D.2, pp. 51–54, 68–71)

**The paper shows** `(6.4)` in the $\hbar \to 0$ stationary-phase limit (given sharp coherent states and `(4.2d)`), the classical second-variation identity `(6.12)` + contracted Bianchi conservation `(6.15)`, and explicit local vacuum singularity subtraction before coincidence in Appendix D.2 (p. 71, before `(D.21)`, cross-referencing `(6.14)`).

**What remains open:** Extending Appendix D.2's local subtraction to a full renormalized tensor prescription in `(6.13)` with controlled finite ambiguities and Ward/Bianchi conservation, and verifying that the actual smearing map $S$ in `(6.14)` preserves $\ker E^{(1)}$ (`S(ker E^(1)) <= ker E^(1)` holds for on-shell mode filters, whereas generic spacetime filters can fail, as shown in `8_checks.py`).

**Repair (and price):** Specify the full renormalized tensor prescription, finite ambiguity fixing, and Ward/Bianchi identity for `(6.13)`–`(6.16)`, together with the exact smearing map $S$ and proof that $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$.

---

## 5. Put back together: what the paper establishes

Stated so that each result stays within its actual mathematical support:

1. **A complete classical characteristic-data & edge-mode kinematics on truncated null cones (Section 3, Appendices A–B).** On smooth caustic-free truncated null cones $\mathscr{B}_\epsilon$, Plebański constrained BF theory reduces to Einstein gravity, boundary terms cancel normal spin-connection variations, and the Raychaudhuri equation integrates explicitly to the rescaling-invariant clock $u_*(y)$ in `(3.27)`.
2. **A clean JT gravity counterexample to purely geometric clock bounds (Section 2).** In 2D JT gravity with a massless scalar, fixed corner dilatons and a bounded clock reading $\ell(\mathscr{D})$ admit infinitely many orthogonal states `(2.14a)` and a type $\mathrm{I}_\infty$ algebra.
3. **A conditional `C*`/GNS framework and fixed-area Fock space (Sections 4.1–4.2, Appendix C.3).** At fixed corner area $\mathscr{A}$, Gaussian excitations form a bosonic Fock space $\mathcal{K}_{\mathscr{A}}$ on which smeared canonical operators generate $\mathcal{B}(\mathcal{K}_{\mathscr{A}})$, extending (given a unitary representation of `(4.2d)`–`(4.2e)` and a choice of pure state $\omega$) to an irreducible representation $\mathcal{B}(\mathcal{H}_\omega)$.
4. **An exact one-mode nonperturbative $\mathrm{Li}_2$ toy amplitude (Section 4.4).** With fixed variance $1/(2sk)$ and an externally chosen $1/(s\omega_1)$ shift, summing over all radial modes $k \ge 1$ converges for all $s > 0$ to $\mathrm{Li}_2(e^{-2i/s})/(2s^2)$, demonstrating explicitly how exchanging $N\to\infty$ and $G_N \to 0$ creates a spurious $\log N$ divergence in `(4.34)`.
5. **A conditional Schwarzschild saddle trace reproducing Sen's `106/45` coefficient (Section 5.3).** Conditional on saddle-point reduction to $R_{ab}=0$ Schwarzschild interiors with $\Theta_{(\ell)}|_S = 0$ and UV cancellation between cyclic and separate gluings, the Gauss–Bonnet anomaly factor `106/45`, exponent shift `q = 257/302` (`x = sqrt(257/347)`), and fixed-mass conversion reproduce Sen's one-loop log coefficient `106/45` in `(5.69)`.
6. **A perturbative two-sided horizon correlator and conditional axiomatic bridge (Section 5.4, Appendix E).** Entangled quadrupole modes `(5.75)` reproduce the $-c_\perp/(u_L+u_R)^2$ two-sided horizon correlator `(5.76)`, and Appendix E.2 connects Lorentzian Axioms 1–5 to Euclidean cylinder axioms `[36]` whenever those axioms hold.

What would turn the stronger nonperturbative claims into results, in order:

- Construct a concrete unitary representation compatible with the nonlinear field-shift identity `(4.2d)` and causal factorization `(4.2e)` for 4D constrained BF theory, and determine observable dependence across pure extensions $\omega$ (Footnote 20).
- Establish a uniform `(L, K)` cutoff-removal bound and confining/occupation budget on the regulated clock/shear operator `(4.22)`, prove the mode-normalization lemma linking `(4.7)`/`(4.32)`/`(D.41)`, and replace Footnote 18's heuristic bound `(5.16)` with an operator inequality on noncommuting operators.
- Reconcile Appendix D.3's transverse focusing bound `Q[h]` (`(D.40)`) with the causal-diamond projector $P_{\mathscr{D}}$ `(5.2)` via a declared joint subspace or combined positive constraint (accounting for `[P_clock, P_Q] != 0`) and check the spectral Markov rank bound.
- Prove (rather than assume) that cutting at $S$ under a relative boost commutes with $P_{\mathscr{D}}$ in `(5.38)` without extra corner dressing terms, and establish closed thermal trace finiteness `Tr(C^dagger C) < infinity` with a remainder bound below the boost margin.
- Remove the circular disjoint-cut argument `(5.44)`–`(5.45)` and obtain AdS trace-class finiteness `Z_beta < infinity` from AdS boundary/bulk dynamics directly.
- Derive single-boundary trace pairing `(5.71)` from a 4D path integral over topologies or test boundary completeness via the Schur Gram residual `S = G_{CC} - G_{CP} G_{PP}^+ G_{PC}`.
- Extend Appendix D.2's local subtraction (`(D.21)`, `(6.14)`) to the full renormalized tensor prescription, finite ambiguity control, and Ward/Bianchi conservation in `(6.13)`–`(6.16)`, and verify that the smearing map $S$ preserves $\ker E^{(1)}$.

---

## 6. For anyone who wants to push back

Each item below is a concrete statement anchored to a specific equation or page of `3_paper.pdf`. Each can be refuted by pointing to the exact line or calculation in the paper that answers it.

1. **Equations `(4.22)` and `(4.26)`, pp. 30–31:** $\widehat{\Xi}_y(v)$ is un-normal-ordered; on the Gaussian state `(4.7)` with mode variances scaling as $1/(s k)$ (`(4.32)`, `(D.41)`), $\langle\Omega_{\mathscr{A}}|\widehat{\Xi}_y(v)|\Omega_{\mathscr{A}}\rangle$ diverges over both radial modes $k$ and angular harmonics $l \ge 2$ ($\sum_{l=2}^L (2l+1) = (L+1)^2 - 4$), removing $|\Omega_{\mathscr{A}}\rangle$ from the form domain (without by itself establishing an empty finite-clock sector or absence of a dense domain).
2. **Appendix C.2, pp. 66–67:** Equations `(C.15a)`–`(C.16d)` prove convergence only `"For the finite set L of reduced canonical pairs"`, leaving a uniform `(L, K)` cutoff-removal bound and bosonic occupation budget unproved for `(4.27)`.
3. **Equation `(5.16)` and Footnote 18, p. 37:** Footnote 18 explicitly notes that estimating `(5.7)` from `(C.16c)` is `"a heuristic for the noncommuting operators in (4.26)"`, so `(5.19)` lacks a rigorous operator bound at finite $G_N$ and $\hbar$.
4. **Equations `(4.22)`, `(4.26)` vs `(D.39)`–`(D.40)`, pp. 30–31, 74:** $\widehat{\Xi}_y(v)$ contains only $\partial_v \hat{z}^\alpha$ and no angular derivatives $\mathring{\nabla}_A$, and `(5.2)` omits Appendix D.3's transverse focusing bound `Q[h]` (`(D.40)`), leaving high-$l$ orthogonal-state finiteness (via the spectral Markov bound `rank 1_{[0,Lambda]}(T) >= m(1 - E/Lambda)`) open and requiring a declared joint subspace when `[P_clock, P_Q] != 0`.
5. **Equations `(4.2d)`–`(4.2e)`, `(4.16)`, and Footnote 20, pp. 25, 29, 38:** Choosing a pure extension $\omega$ via `[60]` is an existence step (uniqueness is not claimed, and equivalence across choices is deferred in `Footnote 20`), whereas no unitary representation compatible with the nonlinear shift relation `(4.2d)` is constructed for 4D gravity and observable dependence on $\omega$ remains open.
6. **Equations `(4.32)`–`(4.34)`, pp. 33–34:** While the finite-$N$ Taylor notation in `(4.34)` is algebraically sound (giving cubic coefficient $-i H_N$), `(4.32)` sums one angular harmonic only and inserts the shift `1/(s omega_1)` by hand (`Footnote 17`).
7. **Equation `(5.38)`, p. 43:** The contradiction assumes that cutting at $S$ with $P_{\mathscr{D}}$ commutes with a relative boost as an ordinary resolution of the identity `(4.29)`, while `Z[X] > 0` uses a perturbative saddle expansion `(5.28a)` and closed thermal trace finiteness `Tr(C^dagger C) < infinity` is not supplied by one-cut Cauchy–Schwarz `(4.30)`.
8. **Equations `(5.44)`–`(5.46)`, p. 44:** On a disconnected manifold $\mathscr{D} \sqcup \mathrm{AdS}$, paired rows can cancel to $0$ while negative-only finite subsets grow as $-N/4$, and asserting unconditional net convergence of `(5.44)` as $F \to \infty$ is algebraically equivalent to already assuming $Z_\beta = \sum_i w_i < \infty$ (`8_proofs.lean` `nat_prefix_sum_unbounded_iff_neg_mul_unbounded_below`, `disjoint_product_l1_sum_factorizes`).
9. **Equations `(5.51)` and `(5.66)`, pp. 45, 48:** Marginality $\Theta_{(\ell)}|_S = 0$ is imposed as a classical condition on the Schwarzschild saddle in `(5.66)`, not as an operator projector inside $P_{\mathscr{D}}$ (`(5.2)`) on $\mathcal{H}_{\mathscr{D}}$.
10. **Page 47 and Footnote 23 `(5.60)`–`(5.61)`, p. 48:** Page 47 writes as if $\ell(\mathscr{D})/r_h > 1 - \epsilon$ were a chosen free parameter, whereas `(5.61)` and `(5.68)` pin $x^2 = [(1-\epsilon)r_h/\ell]^2 = 257/347$ ($x \approx 0.8606$) whenever $q = 257/302$.
11. **Equation `(5.67c)`, p. 49:** Recovering Sen's `106/45` from `Tr(C_b^\dagger C_b)` keeps only the smooth $R_{ab}=0$ Euler/Weyl term and assumes UV divergences cancel identically between cyclic and separate gluings at fixed $s_b$.
12. **Equations `(5.71)`–`(5.73)`, p. 50:** Equation `(5.71)` defines the inner product by single-boundary trace pairing $\mathrm{Tr}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$, which assumes vanishing Schur Gram residual $S = G_{CC} - G_{CP} G_{PP}^+ G_{PC} = 0$ and excludes disconnected-channel variance $\Delta_{\mathrm{BU}} > 0$ by ansatz (`8_proofs.lean` `int_additive_defect_vanishes_iff_zero`, `gram_orthogonal_residual_iff_in_span`, `gram_example_schur_witness`).
13. **Equations `(6.13)`–`(6.15)` and `(D.21)`, pp. 53–54, 71:** Although Appendix D.2 (p. 71, before `(D.21)`, citing `(6.14)`) explicitly subtracts the local vacuum singularity before coincidence, Section 6.2 leaves open the full renormalized tensor prescription in `(6.13)`, finite renormalization ambiguities, Ward/Bianchi conservation, and verification that the smearing map $S$ preserves $\ker E^{(1)}$.
14. **Appendix E.3 `(E.15)`–`(E.18)`, pp. 79–80:** Verification of Lorentzian Axiom 5 imports `(5.39c)` ($\dim\mathcal{H}_{\mathscr{D}} < \infty$) and `(5.45)` ($Z_\beta < \infty$), so Appendix E.3 is conditional on Sections 5.2's unclosed arguments.
15. **Equation `(D.45a)`–`(D.46c)` and p. 75:** The flat-space bound $Q_* \lesssim_\epsilon 1 + [\ell(\mathscr{D})/\varrho_S - (1-\epsilon)]^{1/3}$ leaves the $s Q_*$ scaling sensitive to how $\ell(\mathscr{D})/\varrho_S$ behaves as $\varrho_S \to 0$ when $\mathscr{D}$ is not spherically symmetric, and `Q[h]` is not enforced by `(5.2)`.
16. **PDF Page 12 & Page 48 provenance:** In `3_paper.pdf`, p. 12 contains clipped TikZ labels in Figures 7–8 that `pypdf` extracts as ghost text (avoided by PyMuPDF), and p. 48 interleaves `(5.60)`–`(5.61)` (Footnote 23) and `(5.63)`–`(5.64)` (Footnote 24) inside the main equation sequence `(5.59), (5.62), (5.65)`.

Where any of these points is answered by a passage we overlooked, the dissection improves. Where none is, the surviving conditional core remains valuable—and the unpaid derivations separating it from the abstract's global claims are now explicit.
