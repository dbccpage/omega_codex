# The null-cone quantum gravity paper, taken apart and put back together

Venkatesa Chandrasekaran, *"An algebraic quantization of gravity from the null cone"*, Leinweber Institute for Theoretical Physics, Stanford University, manuscript dated November 23, 2026 (`arXiv:2611.34924v1 [hep-th]`, submitted November 25, 2026, 83 pages; pinned local copy `3_paper.pdf`, SHA-256 `d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af`).

This is written for a reader who has not seen the paper and wants to check the argument rather than accept a verdict. Every statement below is one of three kinds, and says which:

- **the paper shows**: an equation, identity, or conditional result that follows from the equations and hypotheses the paper writes down;
- **the paper assumes**: a choice, domain restriction, extension, or external physical input brought in without derivation, on which the rest depends;
- **the paper claims**: a stronger assertion that goes beyond what the displayed equations and stated assumptions establish.

Equation labels such as `(5.21d)`, `(4.22)`, and `(D.40)` are the paper's own; page numbers refer to the 83-page PDF (`3_paper.pdf`). Nothing below relies on any alternative quantum-gravity theory of ours. The symbolic identities, finite-model counterexamples, exact rational Schur certificates, and citation joins cited below are executed by `8_checks.py`, `7_paper_rewritten_checks.py`, and `8_proofs.lean`.

A short version of the whole thing: the paper constructs a thorough classical characteristic-data and first-order edge-mode framework on intersecting null cones (Section 3, Appendices A–B), solves several exact calculations (JT clock states in Section 2, a closed-form dilogarithm sum in one angular channel in `(4.33)`, the `106/45` Gauss-Bonnet replica ratio in `(5.67c)`–`(5.69)`, and the two-sided horizon contour integral `(5.76)`), and proposes an algebraic nonperturbative quantization of four-dimensional Lorentzian general relativity. The central nonperturbative claims—that a bounded gravitational clock projection yields a well-defined, non-trivial, finite-dimensional Hilbert space $\mathcal{H}_{\mathscr{D}}$ for a macroscopic causal diamond, forces a discrete spectrum for AdS boundary Hamiltonians, establishes two-boundary product completeness without assuming `(5.71)`, and recovers one-loop semiclassical gravity without specifying full graviton tensor renormalization, ambiguity control, and smearing kernel preservation beyond Appendix D.2's local subtraction—rest on unproved operator-domain, uniform cutoff-removal, transverse-focusing, and gluing assumptions that go beyond what the paper's displayed formulas establish.

---

## 1. Sections 5.3–6.2 and Appendix E, sentence by sentence

These closing physics and axiomatic sections state what the null-cone formalism is supposed to establish about black holes, spacetime topology, semiclassical gravity, and Euclidean equivalence. We examine them first, before accepting their interpretation of earlier sections.

### 1.1 "For this reason we use a marginally trapped surface as our local notion of a black hole." (Section 5.3, p. 45)

**The paper shows** accurately that whether a cut $S$ lies on the global event horizon depends on future infall outside $\mathscr{D}$, whereas $\Theta_{(\ell)}|_S = 0$ and $\Theta_{(n)}|_S < 0$ in `(5.51)` are local geometric conditions on the corner data, and on a classical Schwarzschild background they select the bifurcation/horizon sphere where $\nabla_a\varrho\nabla^a\varrho|_S = 0$ in `(5.52a)`.

**The paper assumes**, however, in `(5.66)`–`(5.69)` that this classical marginality condition restricts the trace `Z(ℓ)` in `(5.66)`. In the quantum Hilbert space $\mathcal{H}_{\mathscr{D}}$ of `(5.1)`–`(5.2)`, the projector $P_{\mathscr{D}} = \mathbf{1}_{[0,\ell(\mathscr{D})]}(\widehat{\bar{u}}_*)$ restricts only the averaged affine clock; it contains no projection onto $\widehat{\Theta}_{(\ell)}|_S = 0$.

**What this would need.** An explicit self-adjoint operator realization of $\widehat{\Theta}_{(\ell)}|_S$ on $\mathcal{H}_{\mathscr{D}}$ (or a demonstration that expanding about the classical Schwarzschild saddle with $\Theta_{(\ell)} = 0$ in `(5.66)` approximates the full trace `Z_{D,1}` over $\mathcal{H}_{\mathscr{D}}$ rather than only a selected saddle-point sector).

### 1.2 "By computing $q$ for the gravitational clock on the future null cone of a marginally trapped surface, we have thus recovered the same logarithmic correction to the entropy of a Schwarzschild black hole at fixed mass." (Section 5.3, p. 49)

**The paper shows** a clean chain of algebra in `(5.56)`–`(5.69)`: if $\frac{1}{\ell}\int_0^\ell Z(\ell') d\ell' = [1 - q + o(1)]Z(\ell)$ with $q \in (0,1)$, then $\log Z_{\mathscr{D},1} = [\frac{q}{1-q} + o(1)]\log(\ell/\ell_0)$, giving the area-ensemble entropy log coefficient $\frac{q}{2(1-q)}$ in `(5.65)`. Using the one-loop conformal anomaly coefficient $\frac{53}{45(4\pi)^2}$ on a smooth $R_{ab}=0$ background with $\int_S R[q] dA = 8\pi$, `(5.67c)` gives $\frac{106}{45}\log s_b$, the measure `(5.66)` shifts the exponent by $+1/2$ to $\frac{257}{90}$ (`q = 257/302` in `(5.68)`), and transforming from horizon area $s_b = 4\pi G_N M^2/\hbar$ to fixed mass $M$ subtracts $1/2$, returning $\frac{q}{2(1-q)} - \frac{1}{2} = \frac{106}{45}$ in `(5.69)`, matching Sen [34].

**The paper claims** more than the derivation supports in two ways. First, `(5.67a)`–`(5.67c)` keeps only the four-dimensional Euler/Gauss-Bonnet Weyl-squared term from the smooth one-loop determinant around a single Schwarzschild saddle, assuming that all UV divergences in the nonperturbative trace cancel identically between cyclic and separate gluings at fixed $s_b$ and that non-spherically-symmetric saddles contribute only $O(1)$ rotational shifts. Second, p. 47 presents `ℓ(D)/r_h > 1 - ε` as a chosen fixed ratio, whereas Footnote 23 (`(5.60)`–`(5.61)`) gives an asymptotic one-loop saddle consistency relation on $\rho_{\mathscr{D}}$ at fixed $4\pi r_h^2 = \langle \widehat{\mathscr{A}}\rangle_\ell$: the rational identity $q = \frac{2x^2}{1+x^2} = \frac{257}{302}$ links the limiting saddle ratio $x = (1-\epsilon)r_h/\ell$ to $x^2 = \frac{257}{347}$ ($x \approx 0.8606$, exact rational algebra applied to the asymptotic large-area saddle rather than a finite-size operator identity).

**What this would need.** State explicitly that on the asymptotic one-loop trace saddle $x = (1-\epsilon)r_h/\ell(\mathscr{D})$ satisfies the consistency relation $x = \sqrt{257/347}$ rather than remaining independent of $q$, and check whether higher-curvature / boundary counterterms in `Tr(C_b^\dagger C_b)` shift the `106/45` coefficient when `P_D` is included operatorially.

### 1.3 "Any set of more than $d_{\mathscr{D}}$ such fillings therefore admits a null superposition [74]." (Section 5.4, p. 50)

**The paper shows** accurately in `(5.70)` that if $\dim \mathcal{H}_{\mathscr{D}} = d_{\mathscr{D}} < \infty$, any Gram matrix $G_{ij} = \langle v_i | v_j \rangle$ of states $|v_i\rangle \in \mathcal{H}_{\mathscr{D}}$ has $\mathrm{rank}\,G \le d_{\mathscr{D}}$, so more than $d_{\mathscr{D}}$ interior-handle states are linearly dependent.

**The paper assumes** that adding arbitrary interior handles to a cobordism defines maps into the same $\mathcal{H}_{\mathscr{D}}$ constructed from null cones of spherical topology $S^2$ (`∫_S R[q] dA = 8π` in `(D.37)`) and that $\dim\mathcal{H}_{\mathscr{D}} < \infty$ has already been established (Section 5.2, examined in Sections 4.5–4.6 below).

**What this would need.** A derivation showing that the gluing path integral on higher-genus interior fillings stays inside the $S^2$-cut Hilbert space $\mathcal{H}_{\mathscr{D}}$ without topological superselection sectors.

### 1.4 "Here that component is null by (5.73), so spatial topology does not correspond to a superselection sector within $\mathcal{B}(\mathcal{H}_{\Sigma})$, whose center contains only multiples of the identity." (Section 5.4, p. 50)

**The paper claims** that `(5.73)` eliminates the Marolf–Maxfield factorization obstruction [74] (where a connected filling $|\mathscr{M}\rangle$ can have a nonzero component orthogonal to disconnected product preparations $|q_{ij}\rangle = u_i \sqcup u_j^\dagger$).

**The paper assumes** the norm and product-completeness identification in `(5.71)`. Once `(5.71)` sets $\langle \mathscr{M}_1 | \mathscr{M}_2 \rangle = \mathrm{Tr}_{\mathcal{H}_\Sigma}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$ by inserting an orthonormal single-boundary basis at each boundary, `(5.73)` follows directly by Parseval's identity. If a gravitational path integral instead includes non-factorizing superselection sectors as in `[74]` where connected states carry weight orthogonal to the product sector, `(5.71)` fails by an additive norm defect $\Delta_{\mathrm{BU}} > 0$. On any finite sample of PSD Gram data, `scripts/gram_audit.py` computes the exact rational Schur residual $S = G_{CC} - G_{CP} G_{PP}^+ G_{PC}$ to test `complete_for_supplied_connected_preparations` (`8_proofs.lean` `int_additive_defect_vanishes_iff_zero`, `gram_orthogonal_residual_iff_in_span`, and `gram_example_schur_witness`). Note the scope boundary on that finite test: correlations can exist inside a factorized Hilbert space without forcing $S > 0$, and $S > 0$ on an incomplete product sample does not refute global factorization (for example, on $\mathbb{C}^2 \otimes \mathbb{C}^2$, supplying $P = \{|00\rangle\}$ and $C = \{|11\rangle\}$ yields $S = [[1]]$, whereas enlarging $P$ to the full four-state product basis gives $S = [[0]]$).

**What this would need.** A derivation of the single-boundary trace-pairing and product-completeness relation `(5.71)` from the four-dimensional Lorentzian gravitational path integral rather than introducing `(5.71)` by assumption.

### 1.5 "Thus the area fluctuations on the disconnected caps reproduce the dependence on affine parameter along one Schwarzschild horizon generator from $-u_L$ to $u_R$." (Section 5.4, p. 51)

**The paper shows** a genuine analytic calculation in `(5.75)`–`(5.77b)`: pairing linearized odd-parity quadrupole graviton modes at frequency $\omega$ in the Hartle–Hawking entangled state `(5.75)` produces the Fourier integral `(5.76)`, which evaluates analytically by contour residue summation at $z_n = i n$ via $\int_0^\infty \frac{x\cos(ax)}{\sinh(\pi x)}\,dx = \frac{1}{4\cosh^2(a/2)}$ at $a = \log(u_L/u_R)$ to $-c_\perp/(u_L + u_R)^2$ (cross-checked numerically by quadrature in `8_checks.py`), and Gaussian Wick contractions under the Raychaudhuri relation `(5.77a)` yield the factor $2$ in the second-derivative area correlator $2 c_\perp^2 / (u_L + u_R)^4$ in `(5.77b)`.

**The paper assumes** the regime $\ell_P \ll u_L, u_R \ll r_h$, linearized perturbations around fixed Schwarzschild backgrounds, and Gaussian normal ordering in the freely falling vacuum. This is a sound perturbative two-sided entanglement calculation; it does not depend on the nonperturbative finite-dimensionality claims of Section 5.2.

### 1.6 "In this limit, invariance of the amplitude under field shifts in the interior yields the Einstein equations in each subregion, and matching Cauchy data across the intermediate slices joins their solutions into a single spacetime between the external boundaries, as in Figure 19." (Section 6, pp. 51–52)

**The paper shows** in `(6.1a)`–`(6.4)` that if an incoming state in $\mathcal{H}_\omega$ is sharply peaked at $(\phi_i)$ with $O(\hbar)$ variance and the relative $S$-matrix satisfies the shift invariance `(4.2d)`, then stationary-phase evaluation at $\hbar \to 0$ recovers the classical constraint equations `(3.5)` and Einstein equations $R_{ab} - \frac{1}{2}R g_{ab} + \Lambda g_{ab} = 0$ in `(6.4)`.

**The paper assumes** that coherent incoming states of sharp phase-space localization $O(\hbar)$ exist *inside* $\mathcal{H}_{\mathscr{D}} = P_{\mathscr{D}} \mathcal{H}_\omega$ (after the clock cutoff) and evolve without hitting null caustics before $\Sigma_1$, and that the formal operator identity `(4.2d)` holds in a representation of the full nonlinear reduced action.

**What this would need.** Existence of a unitary representation satisfying `(4.2d)`–`(4.2e)` for the nonlinear reduced phase space, plus verification that coherent states supported below $\ell(\mathscr{D})$ remain peaked over finite evolution times.

### 1.7 "the equation for the expectation value becomes" $E_{ab}[\bar{g}] + \langle E^{(2)}_{ab}[h,h]\rangle_{\mathcal{G}} = O(\hbar^2)$ (keeping terms through $O(\hbar)$ in `(6.11)`–`(6.12)`, Section 6.2, p. 53)

**The paper shows** formally that expanding exact classical solution families $E_{ab}[g(\phi)] = 0$ around $\phi_0$ in `(6.6)`–`(6.12)` keeps tangent variations on shell ($E^{(1)}[\delta_I g] = 0$), produces the second-order identity `(6.12)`–`(6.13)`, and satisfies $\nabla^a E^{(2)}_{ab}[h, h] = 0$ in `(6.15)` at order $\varepsilon^2$ by the classical contracted Bianchi identity.

**The paper claims** that differentiating the smeared two-point function at separated points and taking $p' \to p$ in `(6.14)` defines a finite conserved tensor source `⟨E^{(2)}_{ab}[h,h]⟩_G` for `E_{ab}[g_bar]`. Appendix D.2 (p. 71, immediately before `(D.21)`, cross-referencing `(6.14)`) explicitly states: `"We subtract the local vacuum singularity before taking coincidence in both the affine and transverse coordinates, then integrate against the transverse smearing function"` `[33, 63]`. With that local subtraction acknowledged, two concrete mathematical tasks remain:
1. Extending the cited scalar point-splitting construction `[63]` to specify the *full* four-dimensional graviton tensor backreaction prescription in `(6.13)`, fixing finite local curvature renormalization ambiguities, and verifying Ward/Bianchi conservation after subtraction.
2. Identifying the paper's specific smearing map $S$ in `(6.14)` (`"With smearing held fixed"` on p. 54) and checking that it preserves the linearized solution space, $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$ (which is strictly weaker than full commutation $[E^{(1)}, S] = 0$, as verified by exact matrix witnesses in `8_checks.py`, though non-preserving filters still fail).

**What this would need.** An explicit full-tensor renormalization and finite-ambiguity prescription for `(6.13)` with verified Ward/Bianchi conservation, together with identification of the specific smearing map $S$ in `(6.14)` and verification that $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$.

### 1.8 "In Appendix E we show that first order gravity satisfies Lorentzian axioms under which amplitudes on closed spacetimes determine a Hilbert space on a cut and a trace on boundary observables. These axioms are equivalent to the Euclidean axioms of [36] when the Euclidean cylinder has finite trace." (Section 1 / Appendix E, p. 5, pp. 76–80)

**The paper shows** an operator-algebraic theorem in Appendix E.2 (`(E.6)`–`(E.14c)`): *assuming* a functional $\zeta_L$ on cobordisms satisfies Axioms 1–5 (`(E.1a)`–`(E.5)`, including finite compact-energy trace $\zeta_L(\mathrm{cl}_\Sigma(F_{\Sigma,g}^\dagger F_{\Sigma,h})) < \infty$), analytic continuation of boundary time/boost translations yields a Hilbert algebra, a bounded-below Hamiltonian, and an isometric intertwiner $V$ to a Euclidean theory satisfying the axioms of `[36]`, with positive integer sector weights $m(\mu)$.

**The paper claims** in Appendix E.3 (`(E.15)`–`(E.18)`) that first-order gravity realizes Axioms 1–5. However, Axiom 5 on the causal-diamond sector (`(E.17)`) directly imports `d_D = dim H_D < infinity` from `(5.39c)`, and Axiom 5 on the AdS boundary (`(E.18)`) directly imports `Z_beta < infinity` from `(5.45)`–`(5.46)`. Moreover, `(E.15a)` assumes closing a cobordism in the path integral equals `Tr_{H_Sigma}(a_hat)`. Thus Appendix E.3 inherits the unresolved obligations of Sections 5.2 and 5.4 without independent verification (an unclosed upstream dependency rather than a logical cycle).

**What this would need.** Independent verification of `(5.39c)`, `(5.45)`, and the path-integral-to-trace closure identity `(E.15a)` before Appendix E.3 can discharge the hypotheses of Appendix E.2.

---

## 2. The Conclusion, sentence by sentence

The paper has no separate numbered "Conclusion" section at the end of Section 6; its concluding synthesis of claims appears in the Abstract (p. 1) and the Section 1 overview (pp. 4–5). Below we dissect each numbered claim from those synthesis statements against what was derived.

### 2.1 "Starting from first order gravity, we solve the gravitational constraints on intersecting null cones of a bulk subregion and obtain the reduced phase space at finite $G_N$." (Abstract, p. 1)

**The paper shows** this locally on smooth caustic-free truncated null cones `(e, e_Sigma) in B_epsilon` (`(3.18)`–`(3.19)`), deriving the Raychaudhuri clock `(3.27)` and symplectic form `(3.42b)`, `(A.14)`, `(A.39)`.

**The paper assumes** an invertible tetrad and a single Plebański simplicity branch `(3.4)`, smooth data without caustics inside each diamond, and a globally hyperbolic cover `(3.31)` whose overlapping diamonds match `(e_i, omega_i)` up to local Lorentz gauge (legitimate classical domain declarations, while quantum compatibility across refinements or transport maps between covers remains to be constructed).

### 2.2 "We promote its canonical Poisson brackets to commutation relations and use deformations of the reduced action to define an algebra of observables." (Abstract, p. 1)

**The paper shows** the Weyl relations `(4.20)` for linear canonical variables and the Buchholz–Fredenhagen generators `S_I(F)` in `(4.1)`–`(4.2e)`.

**The paper assumes** in `(4.2d)`–`(4.2e)` that *unitary representations* satisfying the nonlinear field-shift identity `S_I(F^s + Delta_s I) = S_I(F)` and causal factorization exist for the full four-dimensional constrained reduced action, so that the supremum seminorm `||x||_u = sup_pi ||pi(x)||` is non-degenerate. No such representation is constructed beyond the quadratic/Gaussian Fock space at fixed area.

### 2.3 "Equipped with this, we use Gaussian wavefunctions of canonical pairs to construct a nonperturbative Hilbert space representation, for which this algebra generates a type I factor." (Abstract, p. 1)

**The paper shows** that on the incoming fixed-area Fock space $\mathcal{K}_{\mathscr{A}}$ `(4.7)`–`(4.11)`, the incoming Weyl $C^*$-subalgebra has weak/von Neumann closure $\mathcal{B}(\mathcal{K}_{\mathscr{A}})$ containing all rank-one projectors, and that *if* $\omega$ is a pure extension of $\langle \Omega_{\mathscr{A}} | \cdot | \Omega_{\mathscr{A}} \rangle$ from that incoming $C^*$-subalgebra to $\mathcal{A}$ via `[60]` in `(4.16)` (a standard existence step once a nonzero $C^*$-algebra and subalgebra exist, without claiming uniqueness), then the GNS representation $\pi_\omega$ is irreducible and its weak closure $\pi_\omega(\mathcal{A})'' = \mathcal{B}(\mathcal{H}_\omega)$ is a type $\mathrm{I}_\infty$ factor `(4.17)`. Note also that a finite set of bosonic modes remains infinite-dimensional unless occupation numbers are bounded by a confining energy/clock constraint, and finite Fock occupation truncation modifies `[q, p] = i hbar I`.

**The paper assumes** that `H_omega` carries nontrivial unitary area-changing observables `U_M = S_{I_0}(V_M)` in `(4.18)`, that the intended representation is compatible with the nonlinear dynamical relations `(4.2d)–(4.2e)`, and that the choice of pure extension $\omega$ does not affect target observables (Footnote 20 explicitly defers unitary equivalence across choices of $\omega$ to future work).

### 2.4 "By composing amplitudes between states prepared on null cones, we then obtain a Lorentzian path integral in which each sum over intermediate states converges absolutely." (Abstract, p. 1)

**The paper shows** in `(4.29)`–`(4.31)` a Hilbert-space identity: for any unitary operators $U_1, U_2$ on a Hilbert space and normalized vectors $|\phi\rangle, |\psi\rangle$, inserting a resolution of the identity $\sum_\alpha |e_\alpha\rangle\langle e_\alpha| = \hat{1}$ satisfies $\sum_\alpha |\langle\phi|U_2|e_\alpha\rangle\langle e_\alpha|U_1|\psi\rangle| \le \|\phi\|\|\psi\|$ by Cauchy–Schwarz.

**What this would need.** This inequality applies to already constructed Hilbert vectors and bounded unitary operators on $\mathcal{H}_\omega$. It does not establish finiteness of closed thermal traces $\mathrm{Tr}(C^\dagger C) < \infty$ or define the interacting generator `Q(H_c)` / `e^{Xi_hat}` on $\mathcal{H}_\omega$, nor does it show that the formal path-integral measure `(4.5)` equals `(4.18)` beyond perturbation theory.

### 2.5 "As a check, we compute the amplitude for graviton pair creation and annihilation on a null cone nonperturbatively in $G_N$ and find a finite closed form expression, even though expanding first in $G_N$ yields a logarithmic divergence." (Abstract, p. 1)

**The paper shows** an exact sum in one angular channel (summing infinitely many radial modes $k \ge 1$) in `(4.33)`: $\sum_{k=1}^\infty 2(\Delta q_k)^4 e^{-2ik/s} = \mathrm{Li}_2(e^{-2i/s})/(2s^2)$ for $(\Delta q_k)^2 = 1/(2sk)$, with tail bound $|A(g) - A_N(g)| \le g^2/(2N)$ for $g = 1/s > 0$. Its finite-$N$ Taylor expansion yields $\frac{G_N^3}{3!}\frac{\partial^3}{\partial G_N^3}[\dots]|_{G_N=0} = -\frac{i}{s^3}\sum_{k=1}^N \frac{1}{k} = -\frac{i}{s^3}[\log N + O(1)]$ in `(4.34)` (exact rational cubic coefficient $-i H_N$ verified in `8_checks.py`), explained analytically by the nonanalytic $i g^3[\log(2g)-1]$ term in the small-$g$ expansion of $\frac{g^2}{2}\mathrm{Li}_2(e^{-2ig})$.

**The paper assumes** two external choices in `(4.32)`–`(4.34)`: (1) a single fixed angular channel `(l, m, p)` (suppressing the sum over angular harmonics, which multiplies by $(2l+1)$), and (2) an affine shift `1/(s omega_1)` proportional to $G_N$ in the second source operator, motivated heuristically in Footnote 17 rather than derived from gravitational backreaction of the inserted pair.

### 2.6 "We next use diffeomorphism invariance of the path integral to show that a macroscopic causal diamond with a given maximum size has a finite dimensional Hilbert space." (Abstract, p. 1)

**The paper claims** that $\dim \mathcal{H}_{\mathscr{D}} < \infty$ follows from `(5.19)`, `(5.29)`, and `(5.38)`.

**What this would need.** Three unmet obligations block this deduction: (a) **Limiting clock operator construction & uniform cutoff removal** (`(5.19)`): if the nonlinear operator `(4.22)` obeys a uniform positive per-mode floor across angular harmonics, $\langle\Omega_{\mathscr{A}}|\widehat{\Xi}_y(v)|\Omega_{\mathscr{A}}\rangle$ diverges (removing $|\Omega_{\mathscr{A}}\rangle$ from the form domain, though on any closed densely defined self-adjoint $T \ge 0$ the spectral theorem still gives $\mathbf{1}_{[0,\ell]}(T)\psi \to \psi$ even when $\langle\psi, T\psi\rangle = +\infty$, as illustrated by $T e_n = 2^n e_n$, $|\psi_n|^2 = 2^{-n}$); the substantive gap is that `(C.15a)`–`(C.16d)` treat only finite mode sets $\mathcal{L}$, `(5.16)` relies on Footnote 18's heuristic, and pointwise regulator limits (such as $f_N(L) = N/(L+N) \to 0$ at fixed $N$ with $\sup_N f_N(L) = 1$) do not construct the closed densely defined limiting clock operator; (b) **Clock `(5.2)` vs Appendix D.3 transverse focusing `(D.40)`**: although Appendix D.3 discusses transverse-focusing occupation bounds $\sum_i n_i \nu_i \le Q_*$ (`(D.38)–(D.46c)`), `(5.2)` projects on the affine clock alone, leaving unproved that Appendix D.3's one-loop focusing sector controls the full clock-projected space against the spectral Markov bound $\mathrm{rank}\,\mathbf{1}_{[0,\Lambda)}(T) \ge m(1 - E/\Lambda)$; (c) **Cut-gluing under relative boost** (`(5.38)`): `(5.38)` assumes the non-local projector `P_D` commutes with closing the cut at $S$ under a relative boost without extra corner dressing terms or assuming closed-trace finiteness in advance (which on $0 \le s \le s_* I$ is already equivalent to $\dim\mathcal{H}_{\mathscr{D}} < \infty$).

### 2.7 "and hence that its area operator has a discrete spectrum." (Section 1, p. 4)

**The paper shows** directly in `(5.40)` that if $\dim \mathcal{H}_{\mathscr{D}} = d_{\mathscr{D}} < \infty$, any self-adjoint operator on $\mathcal{H}_{\mathscr{D}}$ has at most $d_{\mathscr{D}}$ eigenvalues.

**What this would need.** Since discreteness here is a corollary of $\dim\mathcal{H}_{\mathscr{D}} < \infty$, it inherits every obligation in Claim 2.6 above.

### 2.8 "From the Lorentzian trace we obtain the Bekenstein Hawking entropy for marginally trapped surfaces and calculate its logarithmic correction for large Schwarzschild black holes, recovering at one loop the coefficient Sen obtained through Euclidean methods." (Abstract, p. 1)

**The paper shows** the exact arithmetic linking `(5.58)`, `(5.67c)`, `(5.68)`, and `(5.69)`.

**The paper assumes** in `(5.66)` that the full Lorentzian trace `Z(ℓ)` over $\mathcal{H}_{\mathscr{D}}$ reduces to expanding around a classical Schwarzschild saddle satisfying $\Theta_{(\ell)}|_S = 0$ with UV cancellation across cyclic vs separate gluings, while Footnote 23's asymptotic one-loop saddle consistency relation gives $x = (1-\epsilon)r_h/\ell(\mathscr{D}) = \sqrt{257/347}$ rather than leaving $\ell(\mathscr{D})/r_h$ independent of $q$.

### 2.9 "With the boundary conditions held fixed, we show in Section 5.4 that a state prepared on a connected slice can also be represented by an entangled superposition on two disconnected spatial components, realizing the algebraic criterion for ER = EPR derived by [35]." (Section 1, p. 4)

**The paper claims** that `(5.73)` removes non-factorizing spatial topology sectors.

**What this would need.** As shown in Section 1.4, `(5.73)` follows by Parseval once the single-boundary trace-pairing and product-completeness relation $\langle\mathscr{M}_1|\mathscr{M}_2\rangle = \mathrm{Tr}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$ in `(5.71)` is assumed; deriving `(5.71)` from the 4D gravitational path integral remains open.

### 2.10 "We end by deriving the semiclassical Einstein equations to one loop as the low energy limit of this theory." (Abstract, p. 1)

**The paper shows** classical stationarity `(6.4)` at $\hbar\to 0$ (assuming sharp coherent states in $\mathcal{H}_{\mathscr{D}}$ and `(4.2d)` shift invariance) and the second-variation identity `(6.12)`–`(6.13)`.

**What this would need.** As shown in Section 1.7, Appendix D.2 (before `(D.21)`, citing `(6.14)`) explicitly subtracts the local vacuum singularity before coincidence, leaving open the full graviton tensor prescription in `(6.13)` beyond scalar `[63]`, finite renormalization ambiguities, Ward/Bianchi conservation, and identification of the paper's specific smearing map $S$ with verification that $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$.

---

## 3. What enters from nowhere: the imported machinery

The table below lists the mathematical structures, scope declarations, and unproved analytical steps that enter the argument without derivation from earlier equations in the paper. Classical domain restrictions (such as working on an invertible tetrad branch or caustic-free chart) are legitimate scope choices, whereas unproved operator or gluing steps directly bound the downstream claims.

| Imported thing | First appears (Source location) | Would have to be | The paper gives |
|---|---|---|---|
| Invertible tetrad & single Plebański branch | `(3.4)`, p. 12 | Declared classical scope, or dynamically constrained across signature/orientation branches at quantum level | Declared classical solution branch of $\mathfrak{S} = 0$ (`(3.4)`) with invertible tetrad |
| Caustic-free cap domain $\mathscr{B}_\epsilon$ & diamond cover | `(3.18)`, `(3.31)`, pp. 14–17 | Compatible quantum refinement/transport maps across covers or a cover-independent construction | Classical convex normal covers `(3.31)` matched up to local Lorentz gauge |
| Unitary representations of nonlinear `(4.2d)`–`(4.2e)` | `(4.2d)`–`(4.2e)`, p. 25 | Constructed for the full constrained 4D gravitational action $I$ | Axiomatic `C*`-seminorm definition assuming unitary $\pi$ exist |
| Fiducial Gaussian centers $(q_j^0, p_j^0)$ and widths $\Delta q_j$ | `(4.7)`, p. 27 | Shown unitarily equivalent or physically selected | Positive widths $\Delta q_j > 0$ fixing Gaussian moments at finite $G_N$ |
| Pure state extension $\omega$ from incoming Weyl $C^*$-subalgebra to $\mathcal{A}$ | `(4.16)`, p. 29 | Compatible with `(4.2d)` with observable dependence on $\omega$ tracked | Hahn–Banach / `[60]` existence step from the incoming $C^*$-subalgebra (whose weak closure is $\mathcal{B}(\mathcal{K}_{\mathscr{A}})$); equivalence deferred (fn. 20) |
| Unitary cap evolution $U_{\mathscr{M}} = S_{I_0}(V_{\mathscr{M}})$ | `(4.18)`, p. 29 | Shown well-defined and unitary for nonlinear $H_c$ | Asserted assuming $I_0 + V_{\mathscr{M}}$ shares reduced phase space and constraints |
| Limiting clock operator from un-normal-ordered $\widehat{\Xi}_y(v)$ | `(4.22)`, `(4.26)`, pp. 30–31 | Closed densely defined self-adjoint limit with uniform `(L, K)` cutoff removal and confining budget | Finite-$\mathcal{L}$ formulas `(C.15a)`–`(C.16d)`; mode-sum divergence if a uniform positive mode floor holds |
| Area-scaled affine shift $1/(s\omega_1) \propto G_N$ in one angular channel | `(4.32)`, p. 33, fn. 17 | Derived dynamically from multi-channel gravitational backreaction | Prescribed externally in one angular channel `(4.32)` |
| Noncommuting tail heuristic for `1 - <Omega_A\|Psi_L>` | `(5.16)`, p. 37, fn. 18 | Uniform operator bound on noncommuting $\widehat{\varrho}_S$, $\hat{\mathfrak{a}}$, and $\widehat{\Xi}_y(v)$ | Classical Wigner integral bound `(C.16c)` explicitly flagged as a heuristic (fn. 18) |
| Boost-invariant cut gluing at $S$ with $P_{\mathscr{D}}$ active | `(5.38)`, p. 43 | Demonstration that cutting at $S$ commutes with $P_{\mathscr{D}}$ under relative boost without presupposing $\mathrm{Tr}(e^{-s}) < \infty$ | Asserted via diffeomorphism invariance of uncut `(4.5)` |
| Full-space control from Appendix D.3 focusing bound | `(5.2)`, `(D.38)`–`(D.40)`, pp. 35, 73–74 | Demonstration that Appendix D.3's one-loop $\sum_i n_i\nu_i \le Q_*$ bound controls the full clock-projected space `(5.2)` (or a declared joint subspace when `[P_clock, P_Q] != 0`) | Occupation bound analyzed in Appendix D.3 one-loop sector; `(5.2)` projects on $\widehat{\bar{u}}_* \le \ell(\mathscr{D})$ alone |
| Unconditional net convergence on disjoint $\mathrm{AdS} \sqcup \mathscr{D}$ | `(5.44)`, p. 44 | Independently justified closed-gluing convergence principle or direct AdS trace-class proof | Asserted for arbitrary finite subsets $F$, which has the exact scalar strength of `(5.45)` $Z_\beta < \infty$ |
| Marginality $\Theta_{(\ell)}|_S = 0$ in `Tr(C_b^\dagger C_b)` | `(5.51)`, `(5.66)`, pp. 45, 48 | Operator projector on $\mathcal{H}_{\mathscr{D}}$ or saddle-dominance bound | Classical condition on the Schwarzschild saddle in `(5.66)` |
| Single-boundary trace pairing $\langle\mathscr{M}_1|\mathscr{M}_2\rangle = \mathrm{Tr}(N_1^\dagger N_2)$ | `(5.71)`, p. 50 | Derived from 4D Lorentzian path integral with product completeness | Assumed by inserting single-boundary basis at both ends, from which `(5.73)` follows by Parseval |
| Full graviton tensor renormalization & smearing map $S$ in `(6.14)` | `(6.13)`–`(6.15)`, `(D.21)`, pp. 53–54, 71 | Full graviton tensor prescription beyond scalar `[63]`, ambiguity control, Ward/Bianchi conservation, and specific $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$ | Appendix D.2 subtracts local vacuum singularity before coincidence `[33, 63]`; tensor ambiguities and specific map $S$ remain open |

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

**What is missing:** Working on an invertible tetrad branch and smooth caustic-free truncated cones `(3.18)` is a clean classical domain choice. When caustics form (`Fig. 8`, `Fig. 10`), the paper glues overlapping classical diamonds `(3.30)`–`(3.31)`, leaving open how compatible quantum transport/refinement maps or a cover-independent quantum construction glue representations across covers.

**Repair (and price):** Explicitly scope Section 3's reduced phase space to the fixed-cover classical symplectic sector `(3.19)` and state quantum compatibility under cover refinement/transport at finite $\hbar$ as an open quantization obligation.

### 4.3 Observable algebra and pure state extension (Sections 4.1–4.2, pp. 24–29)

**The paper shows** that on the fixed-area Gaussian Fock space $\mathcal{K}_{\mathscr{A}}$ `(4.7)`–`(4.11)`, the incoming canonical Weyl $C^*$-subalgebra has weak/von Neumann closure $\mathcal{M}_{\mathscr{A}} = \mathcal{B}(\mathcal{K}_{\mathscr{A}})$ containing all rank-one projections `|u><v|` (`(C.19b)`–`(C.22)`).

**The paper assumes** two substantial inputs to pass to the full algebra $\mathcal{A}$:
1. In `(4.2d)`–`(4.2e)`, $\mathcal{A}$ is defined by taking the supremum norm over unitary representations satisfying the nonlinear field-shift relation $S_I(F^s + \Delta_s I) = S_I(F)$. No non-trivial unitary representation of `(4.2d)`–`(4.2e)` is constructed for 4D gravity, and finite bosonic mode sets remain infinite-dimensional without a confining/occupation bound (while finite Fock occupation truncation alters `[q, p] = i hbar I`).
2. In `(4.16)`, extending the Gaussian pure state from the incoming Weyl $C^*$-subalgebra (distinguished from its weak closure $\mathcal{B}(\mathcal{K}_{\mathscr{A}})$) to a pure state $\omega$ on $\mathcal{A}$ via `[60]` is a standard existence step once a nonzero $C^*$-algebra containing that subalgebra is established; the paper does not claim uniqueness and Footnote 20 explicitly defers unitary equivalence across choices of $\omega$ to future work, leaving open which observables depend on $\omega$.

**Repair (and price):** Replace the claim of a canonical nonperturbative Hilbert space with the conditional phrasing: *conditional on constructing a unitary representation compatible with `(4.2d)`–`(4.2e)` containing the incoming Weyl $C^*$-subalgebra, specifying a confining/occupation budget, and tracking observable dependence on the pure extension $\omega$.*

### 4.4 The $\mathrm{Li}_2(e^{-2i/s})$ pair amplitude in one angular channel (Section 4.4, pp. 31–34)

**The paper shows** in `(4.29)`–`(4.31)` that inserting an orthonormal basis between unitary evolution operators on $\mathcal{H}_\omega$ converges absolutely by Cauchy–Schwarz (which applies to already constructed Hilbert vectors and unitaries and does not establish closed thermal trace finiteness $\mathrm{Tr}(C^\dagger C) < \infty$). In `(4.32)`–`(4.33)`, within one angular channel summing all radial modes $k \ge 1$ with $(\Delta q_k)^2 = \frac{1}{2sk}$ and $g = 1/s > 0$, the connected pair amplitude sums to
$$A(g) = \lim_{N\to\infty} A_N(g) = \lim_{N\to\infty} \frac{g^2}{2}\sum_{k=1}^N \frac{e^{-2ikg}}{k^2} = \frac{g^2}{2}\mathrm{Li}_2(e^{-2ig}) = \frac{\mathrm{Li}_2(e^{-2i/s})}{2s^2},$$
with explicit truncation bound $|A(g) - A_N(g)| \le \frac{g^2}{2}\sum_{k=N+1}^\infty \frac{1}{k^2} \le \frac{g^2}{2N}$. Its finite-$N$ cubic Taylor term $\frac{G_N^3}{3!}\frac{\partial^3}{\partial G_N^3}[\dots]\big|_{G_N=0} = -\frac{i}{s^3}\sum_{k=1}^N \frac{1}{k} = -\frac{i}{s^3}H_N$ in `(4.34)` uses standard Taylor notation (verified in exact rationals in `8_checks.py`), and the divergence of $-i H_N$ as $N \to \infty$ matches the exact small-$g$ expansion
$$A(g) = \frac{\pi^2 g^2}{12} - \frac{\pi g^3}{2} + i g^3[\log(2g) - 1] + O(g^4),$$
whose nonanalytic $i g^3 \log(2g)$ term prevents thrice-differentiability at $g = 0$.

**What is imported:** First, the phase rotation `1/(s omega_1) ~ G_N` in `(4.32)` is inserted externally into the second boundary unitary (motivated heuristically in Footnote 17), rather than arising from dynamical gravitational interaction. Second, `(4.33)` evaluates one fixed angular channel `(l, m, p)` (summing infinitely many radial modes $k \ge 1$ while omitting the $(2l+1)$ angular sum).

**Repair (and price):** State explicitly that `(4.33)`–`(4.34)` is a sound calculation in one angular channel with an externally prescribed $O(G_N)$ shift, illustrating how nonanalytic $g^3\log(2g)$ behavior obstructs termwise $G_N \to 0$ expansion without constituting a multi-channel 4D amplitude.

### 4.5 Conditional UV mode sums, regulator non-uniformity, and transverse focusing (Sections 4.3, 5.1, Appendix C.2, Appendix D.3)

This is the central analytical gap in the argument that $\mathcal{H}_{\mathscr{D}}$ is well-defined, non-trivial, and finite-dimensional.

**The paper shows** in `(4.21a)`–`(4.22)` that the unimodular metric $\bar{q}_{AB}(z^1, z^2)$ has $\det\bar{q} = 1$ and DeWitt metric $\mathrm{diag}(1, e^{2z^1})$, so
$$\widehat{\Xi}_y(v) = \frac{1}{4}\int_\epsilon^v s\left[(\partial_s \hat{z}^1)^\dagger \partial_s \hat{z}^1 + (\partial_s \hat{z}^2)^\dagger e^{2\hat{z}^1}\partial_s \hat{z}^2\right]ds$$
is formally nonnegative.

**Where the construction has open obligations (`8_proofs.lean` `zero_point_angular_sum_diverges`, `second_arg_invariant_pred_unbounded_and_penalty_bound`, `two_cutoff_mode_cost_bounds`, `infinite_mean_finite_cutoff_mass`, and `spectral_markov_rank_bound`):**
1. **Conditional vacuum divergence, spectral theorem domain behavior, and non-uniform cutoff removal:** Equation `(4.22)` omits normal ordering (`: ... :`) to retain positivity $\widehat{\Xi}_y(v) \ge 0$ for `(5.21c)`. *If* the nonlinear operator `(4.22)` satisfies a uniform positive per-mode expectation floor $c > 0$ across angular harmonics $l \ge 2$, then $\sum_{l=2}^L (2l+1) = (L+1)^2 - 4$ makes $\langle \Omega_{\mathscr{A}} | \widehat{\Xi}_y(v) | \Omega_{\mathscr{A}} \rangle = +\infty$ (though establishing that uniform nonlinear floor linking `(4.7)`, `(4.32)`, and `(D.41)` is itself open). Conversely, on *any* closed densely defined nonnegative self-adjoint operator $T$, the spectral theorem gives $\mathbf{1}_{[0,\ell]}(T)\psi \to \psi$ as $\ell \to \infty$ even when $\langle\psi, T\psi\rangle = +\infty$ (illustrated by $T e_n = 2^n e_n$ with $|\psi_n|^2 = 2^{-n}$ having spectral mass $1 - 2^{-N}$ in `infinite_mean_finite_cutoff_mass`). The actual mathematical debt is constructing that closed densely defined limiting clock operator: Appendix C.2 (`(C.15a)`–`(C.16d)`) establishes convergence only `"For the finite set L of reduced canonical pairs"` (p. 66), `(5.16)` relies on Footnote 18's `"heuristic for the noncommuting operators in (4.26)"`, and pointwise decay at each fixed regulator (witnessed by $f_N(L) = \frac{N}{L+N} \to 0$ as $L \to \infty$ at fixed $N$ while $\sup_N f_N(L) = 1$) does not establish a uniform cutoff-removed limit.
2. **Clock `(5.2)` vs Appendix D.3's transverse-focusing occupation bound (`(D.38)`–`(D.46c)`):** Appendix D.3 explicitly analyzes one-loop transverse-focusing constraints and occupation bounds of the form $\sum_i n_i \nu_i \le Q_*$ via `Q[h]` in `(D.40)` (whose radial weight satisfies $\frac{v}{8} - (1-v)\frac{v}{8} = \frac{v^2}{8}$). However, the Hilbert-space definition `(5.2)` on p. 35 projects on the affine clock $\widehat{\bar{u}}_* \le \ell(\mathscr{D})$ alone. What remains unproved is why the one-loop transverse-focusing sector of Appendix D.3 controls the *entire* clock-projected space in `(5.2)`, preventing large orthonormal families below $\Lambda$ under the spectral Markov bound $\mathrm{rank}\,\mathbf{1}_{[0,\Lambda)}(T) \ge m(1 - E/\Lambda)$ (`spectral_markov_rank_bound`). Moreover, because $[P_{\mathrm{clock}}, P_Q] \neq 0$ in general (`8_checks.py`), combining both cutoffs operatorially requires a declared joint closed subspace or combined positive form rather than raw projector multiplication $P_{\mathrm{clock}} P_Q$.

**Repair (and price):** Construct the closed densely defined limiting clock form (or retain explicit `(L, K)` regulator dependence), replace Footnote 18's heuristic with a uniform noncommuting resolvent bound, and either prove that `(5.2)` enforces Appendix D.3's $\sum_i n_i \nu_i \le Q_*$ bound across the full space or define $\mathcal{H}_{\mathscr{D}}$ via a joint clock-and-focusing quadratic form.

### 4.6 Cycle-permutation finiteness and bounded-area trace equivalence (Section 5.2 & Appendix D.2, pp. 38–44, 70–73)

**The paper shows** an ingenious contradiction strategy:
- In `(5.29)` / `(D.19)`, a relative boost $\ell_R^a \mapsto e^\eta \ell_R^a$ scales the flat-space vacuum shear correlator across $S$ by $\frac{4e^\eta}{(1+e^\eta)^2} = 1 - \tanh^2(\eta/2)$, producing $\delta_\eta = \langle 0 | \Delta_\eta \widehat{\mathcal{O}} | 0 \rangle > 0$ (`(5.34)`).
- In `(D.35)`–`(D.36)`, suppressing $|\langle \Delta_\eta \widehat{\mathcal{O}}\rangle|$ below $\delta_\eta/2$ forces normal-ordered shear energy $\int g^2 \langle :\widehat{\sigma}_\perp^2: \rangle du \gtrsim c_f/d$, whereas the uncut smooth background preparation $C_b$ has $O(c_f B/b^2)$.
- If $\dim\mathcal{H}_{\mathscr{D}} = \infty$, partitioning $[0, s_*]$ into narrow intervals finds an infinite-dimensional interval $I$; grouping states into cycles of length $r$ with at most 1 outside state gives variance $\le (\Delta s)^2 + \frac{s_*^2}{r e^{-s_*} m_{b,\mathscr{D}}}$ (`(D.25)`), forcing $|\langle \Delta_\eta \widehat{\mathcal{O}}\rangle_P| \le \delta_\eta/2$ and `Z_P[X] <= 0 < Z[X]` (`(5.38)`).

**Where the assumptions enter:** Notice first an exact operator equivalence (`C8a`, `P5a` in `7_paper_rewritten.md`): on the bounded-area sector $0 \le s \le s_* I$ with $C_{\mathscr{D}}^\dagger C_{\mathscr{D}} = e^{-s}$ (`(5.21d)`, `(5.23b)`), $e^{-s_*} I \le e^{-s} \le I$ gives $N e^{-s_*} \le \mathrm{Tr}(e^{-s}) \le N$ on every $N$-dimensional orthonormal subspace, so $\mathrm{Tr}(C_{\mathscr{D}}^\dagger C_{\mathscr{D}}) < \infty \iff \dim\mathcal{H}_{\mathscr{D}} < \infty$ directly. Thus one cannot assume closed thermal trace finiteness on $\mathcal{H}_{\mathscr{D}}$ in advance without already assuming finite dimensionality. Instead, `(5.38)` depends on non-triviality of $\mathcal{H}_{\mathscr{D}}$ (`(5.19)`), exact commutativity of $P_{\mathscr{D}}$ with cutting and cyclically gluing at $S$ under a relative boost without corner dressing defects, convergence of the closed cycle-glued amplitude, and one-loop saddle remainder bounds in `(5.28a)`.

**Repair (and price):** State `(5.38)` as conditional on non-triviality of $\mathcal{H}_{\mathscr{D}}$, boost-cut invariance of $P_{\mathscr{D}}$, closed cycle-gluing convergence (without presupposing $\mathrm{Tr}(e^{-s}) < \infty$), and the saddle remainder bound `(D.36)`.

### 4.7 Disjoint AdS boundary trace and ground-state spectral calculus (Section 5.2, pp. 44–45)

**The paper claims** in `(5.44)`–`(5.46)` that because $\dim \mathcal{H}_{\mathscr{D}} < \infty$, closing a thermal AdS cylinder *disjoint* from $\mathscr{D}$ with the zero-mean insertion $\mathbf{1}_I(\widehat{\mathscr{A}}) - p\hat{1}$ on $\mathscr{D}$ establishes $Z_\beta = \mathrm{Tr}(e^{-\beta(\hat{H}-E_0)}) < \infty$.

**Exact strength of `(5.44)`:** On the disjoint union $\mathrm{AdS} \sqcup \mathscr{D}$, set $c_a = v_a(\mathbf{1}_I(\mathscr{A}_a) - p)$ with $\sum_a v_a = 1$ and $p = \sum_{a \in I} v_a \in (0, 1)$. Exact finite algebra (`8_proofs.lean` `disjoint_product_l1_sum_factorizes`, `disjoint_cut_paired_zero_vs_neg_subset`, and `nat_prefix_sum_unbounded_iff_neg_mul_unbounded_below`) gives $\sum_a c_a = 0$, $\sum_a |c_a| = 2p(1-p)$, and $\sum_{i,a}|w_i c_a| = 2p(1-p)\sum_i w_i$ (for $v = (1/2, 1/2)$, $p = 1/2$, $w_i = 1$, completed rows sum to $0$ while negative-only subsets sum to $-N/4$). Combining that exact finite factorization with the standard real/complex analysis theorem equating unconditional convergence over arbitrary finite subsets $F$ and absolute summability shows that asserting unconditional subset convergence in `(5.44)` has the exact mathematical strength of $2p(1-p)Z_\beta < \infty$, i.e. $Z_\beta < \infty$. Row cancellation and one-cut Cauchy–Schwarz `(4.30)` do not supply this step, though an independently justified closed-gluing convergence principle would.

*Note on p. 45 minimal projections (withdrawn objection `W7`):* Page 45 defines the boundary von Neumann algebra $\mathcal{M}_\partial$ to contain bounded functions of the Hamiltonian $\hat{H}$. Consequently, *once* `(5.45)` supplies a finite-multiplicity ground state, its ground-state projector $Q_0 = \mathbf{1}_{\{E_0\}}(\hat{H})$ belongs to $\mathcal{M}_\partial$ automatically by bounded Borel spectral calculus without needing `[17]`, and the rank-one sandwich $O_i P_0 O_j^\dagger = |v_i\rangle\langle v_j|$ in `(5.47)`–`(5.48)` holds algebraically (`given_rank_one_projector_sandwich`).

**Repair (and price):** Either supply an independent closed-gluing convergence principle for `(5.44)` or state $Z_\beta < \infty$ in `(5.45)` as an explicit AdS boundary hypothesis, after which $Q_0 \in \mathcal{M}_\partial$ and `(5.47)`–`(5.48)` follow cleanly on the cyclic sector.

### 4.8 Schwarzschild entropy, `q = 257/302`, and Sen's `106/45` (Section 5.3, pp. 45–49)

**The paper shows** exact algebraic consistency (`8_proofs.lean` `sen_log_coefficient_and_fn23_consistency`):
- Gauss equation `(5.67b)` holds identically on both Schwarzschild ($R[q] = 2/r_h^2$, $2K^{ab}K^{(n)}_{ab}=0$, $-2 R_{abcd}\ell^a n^b \ell^c n^d = 2/r_h^2$) and flat-space spheres ($R_{abcd}=0$, $2K^{ab}K^{(n)}_{ab} = -2/r^2 = R[q] + 2\Theta_{(\ell)}\Theta_{(n)}$).
- `(5.67c)` gives $\frac{53}{45(4\pi)^2} \cdot (8\pi)^2 \cdot \frac{1}{2} = \frac{106}{45}$.
- `(5.68)` shifts the exponent by $+1/2$ from `(5.66)`'s measure `ds_b / sqrt(4 pi s_b)` to $\alpha = \frac{257}{90}$, solving $\frac{q}{1-q} = 2\alpha = \frac{257}{45} \implies q = \frac{257}{302}$.
- `(5.69)` converts area to fixed mass $M$: $\frac{q}{2(1-q)} - \frac{1}{2} = \frac{106}{45}$.
- Footnote 23 (`(5.61)`) gives the asymptotic one-loop saddle relation $q = \frac{2x^2}{1+x^2}$ and $\frac{q}{2(1-q)} = \frac{x^2}{1-x^2}$; at $x^2 = \frac{257}{347}$, this evaluates in exact rationals to $q = \frac{257}{302}$ and respects $q^2 < x^2 < q$ (`(5.54b)`–`(5.54c)`).

**What is incomplete:** Marginality `(5.51)` is imposed on the classical saddle in `(5.66)`, not operatorially on $\mathcal{H}_{\mathscr{D}}$, and p. 47 treats $\ell(\mathscr{D})/r_h$ as independent of $q$ whereas the asymptotic one-loop saddle relation links $x = (1-\epsilon)r_h/\ell$ to $\sqrt{257/347}$.

**Repair (and price):** Document the asymptotic saddle consistency relation $x = \sqrt{257/347}$ explicitly and clarify that `(5.67c)`–`(5.69)` is a one-loop saddle trace evaluation around smooth $R_{ab}=0$ backgrounds with assumed UV cancellation across cyclic vs separate gluings.

### 4.9 Two-boundary pairing and analytic horizon residue (Section 5.4, pp. 49–51)

**The paper shows** analytically by contour residue summation ($\sum_{n=1}^\infty (-1)^{n-1} n e^{-na} = \frac{1}{4\cosh^2(a/2)}$) that for the entangled quadrupole state `(5.75)`, the horizon integral `(5.76)` equals $-\frac{c_\perp}{(u_L + u_R)^2}$ (cross-checked to $10^{-15}$ by quadrature in `8_checks.py`), and Gaussian Wick contractions give `(5.77b)` $\frac{2 c_\perp^2}{(u_L + u_R)^4}$.

**The paper assumes** in `(5.71)` the norm and completeness identification $\langle \mathscr{M}_1 | \mathscr{M}_2 \rangle = \mathrm{Tr}_{\mathcal{H}_\Sigma}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$, from which `(5.73)` follows by Parseval. On any finite PSD Gram matrix of boundary preparations, `scripts/gram_audit.py` evaluates $S = G_{CC} - G_{CP} G_{PP}^+ G_{PC}$ to certify `complete_for_supplied_connected_preparations` (`gram_orthogonal_residual_iff_in_span`, `gram_example_schur_witness`), while our $\mathbb{C}^2 \otimes \mathbb{C}^2$ control confirms that $S > 0$ on an incomplete product sample ($P = \{|00\rangle\}, C = \{|11\rangle\}$) vanishes ($S = [[0]]$) once the full product basis is supplied.

**Repair (and price):** State `(5.73)` as conditional on the single-boundary trace-pairing and product-completeness relation `(5.71)`, leaving a path-integral derivation of `(5.71)` as an open obligation.

### 4.10 Semiclassical limit and one-loop backreaction (Section 6 & Appendix D.1–D.2, pp. 51–54, 68–71)

**The paper shows** `(6.4)` in the $\hbar \to 0$ stationary-phase limit (given sharp coherent states and `(4.2d)`), on-shell tangent variations $E^{(1)}[\delta_I g] = 0$ and the second-variation identity `(6.12)` + contracted Bianchi conservation `(6.15)`, and explicit local vacuum singularity subtraction before coincidence in Appendix D.2 (p. 71, before `(D.21)`, cross-referencing `(6.14)`).

**What remains open:** Extending Appendix D.2's local subtraction beyond scalar Hollands–Wald citations `[63]` to a full graviton tensor prescription in `(6.13)` with controlled finite curvature ambiguities and Ward/Bianchi conservation, and identifying the paper's specific smearing map $S$ in `(6.14)` to check $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$ (which does not require $[E^{(1)}, S] = 0$, as checked in `8_checks.py`).

**Repair (and price):** Specify the full renormalized graviton tensor prescription, finite ambiguity fixing, and Ward/Bianchi identity for `(6.13)`–`(6.16)`, together with the specific smearing map $S$ and verification that $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$.

---

## 5. Put back together: what the paper establishes

Stated so that each result stays within its checked mathematical support:

1. **A complete classical characteristic-data & edge-mode kinematics on truncated null cones (Section 3, Appendices A–B).** On smooth caustic-free truncated null cones $\mathscr{B}_\epsilon$ in an invertible tetrad branch, Plebański constrained BF theory reduces to Einstein gravity, boundary terms cancel normal spin-connection variations, and the Raychaudhuri equation integrates explicitly to the rescaling-invariant clock $u_*(y)$ in `(3.27)`.
2. **A clean JT gravity counterexample to purely geometric clock bounds (Section 2).** In 2D JT gravity with a massless scalar, fixed corner dilatons and a bounded clock reading $\ell(\mathscr{D})$ admit infinitely many orthogonal states `(2.14a)` and a type $\mathrm{I}_\infty$ algebra.
3. **A conditional `C*`/GNS framework and fixed-area Fock space (Sections 4.1–4.2, Appendix C.3).** At fixed corner area $\mathscr{A}$, Gaussian excitations form a bosonic Fock space $\mathcal{K}_{\mathscr{A}}$ whose incoming Weyl $C^*$-subalgebra has weak closure $\mathcal{B}(\mathcal{K}_{\mathscr{A}})$, extending (given a unitary representation of `(4.2d)`–`(4.2e)` and a choice of pure extension $\omega$) to an irreducible representation with weak closure $\mathcal{B}(\mathcal{H}_\omega)$.
4. **An exact $\mathrm{Li}_2$ pair amplitude in one angular channel (Section 4.4).** Summing all radial modes $k \ge 1$ in one angular channel with variance $1/(2sk)$ and an external $1/(s\omega_1)$ shift converges with tail $\le g^2/(2N)$ to $\mathrm{Li}_2(e^{-2i/s})/(2s^2)$, whose nonanalytic $i g^3\log(2g)$ small-$g$ term explains the $-i H_N$ cubic Taylor divergence in `(4.34)`.
5. **A conditional Schwarzschild saddle trace reproducing Sen's `106/45` coefficient (Section 5.3).** Conditional on one-loop saddle reduction to $R_{ab}=0$ Schwarzschild interiors with $\Theta_{(\ell)}|_S = 0$ and UV cancellation between cyclic and separate gluings, the Gauss–Bonnet anomaly factor `106/45`, exponent shift `q = 257/302` (with Footnote 23's asymptotic saddle relation $x = \sqrt{257/347}$), and fixed-mass conversion reproduce Sen's one-loop log coefficient `106/45` in `(5.69)`.
6. **An analytic two-sided horizon residue integral and conditional axiomatic bridge (Section 5.4, Appendix E).** Contour residue summation on `(5.75)` yields the exact $-c_\perp/(u_L+u_R)^2$ horizon correlator `(5.76)` (and Gaussian Wick factor $2$ in `(5.77b)`), ground-state membership $Q_0 \in \mathcal{M}_\partial$ holds by spectral calculus once a finite-multiplicity ground state is given, and Appendix E.2 connects Lorentzian Axioms 1–5 to Euclidean cylinder axioms `[36]` whenever Axioms 1–5 hold.

What would turn the stronger nonperturbative claims into established theorems, in order:

- Construct a concrete unitary representation compatible with the nonlinear field-shift identity `(4.2d)` and causal factorization `(4.2e)` for 4D constrained BF theory, and determine observable dependence across pure extensions $\omega$ (Footnote 20).
- Construct the closed densely defined limiting clock form/operator beyond finite mode sets $\mathcal{L}$ (`(C.15a)`–`(C.16d)`) and replace Footnote 18's heuristic `(5.16)` with a uniform noncommuting operator bound.
- Prove that Appendix D.3's transverse-focusing occupation bound $\sum_i n_i \nu_i \le Q_*$ (`(D.40)`) controls the full clock-projected space `(5.2)` against the spectral Markov bound (or define $\mathcal{H}_{\mathscr{D}}$ on a joint clock-and-focusing form domain).
- Establish boost-cut commutativity of $P_{\mathscr{D}}$ at $S$, closed cycle-gluing convergence (without presupposing $\mathrm{Tr}(e^{-s}) < \infty$), and saddle remainder control in `(5.38)`.
- Supply an independent closed-gluing convergence principle or direct AdS dynamics proof for $Z_\beta < \infty$ in `(5.45)` rather than inferring it from `(5.44)` on $\mathrm{AdS} \sqcup \mathscr{D}$.
- Derive single-boundary trace pairing and product completeness `(5.71)` from the 4D Lorentzian path integral.
- Extend Appendix D.2's local subtraction (`(D.21)`, `(6.14)`) beyond scalar `[63]` to the full graviton tensor prescription, finite ambiguity control, and Ward/Bianchi conservation in `(6.13)`–`(6.16)`, and identify the specific smearing map $S$ satisfying $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$.

---

## 6. For anyone who wants to push back

Each item below is a concrete statement anchored to a specific equation or page of `3_paper.pdf`. Each can be refuted by pointing to the exact line or calculation in the paper that answers it.

1. **Equations `(4.22)` and `(4.26)`, pp. 30–31:** $\widehat{\Xi}_y(v)$ is un-normal-ordered; *if* the nonlinear operator obeys a uniform positive per-mode floor across angular harmonics $l \ge 2$ ($\sum_{l=2}^L (2l+1) = (L+1)^2 - 4$), $\langle\Omega_{\mathscr{A}}|\widehat{\Xi}_y(v)|\Omega_{\mathscr{A}}\rangle$ diverges, while on any closed densely defined self-adjoint $T \ge 0$ the spectral theorem still gives $\mathbf{1}_{[0,\ell]}(T)\psi \to \psi$ even when $\langle\psi, T\psi\rangle = +\infty$; constructing that closed densely defined limiting clock operator remains open.
2. **Appendix C.2, pp. 66–67:** Equations `(C.15a)`–`(C.16d)` establish convergence only `"For the finite set L of reduced canonical pairs"`, and pointwise regulator decay (such as $f_N(L) = N/(L+N) \to 0$ at fixed $N$ with $\sup_N f_N(L) = 1$) does not establish a uniform `(L, K)` cutoff-removed limit for `(4.27)`.
3. **Equation `(5.16)` and Footnote 18, p. 37:** Footnote 18 explicitly notes that estimating `(5.7)` from `(C.16c)` is `"a heuristic for the noncommuting operators in (4.26)"`, so `(5.19)` lacks a uniform operator bound at finite $G_N$ and $\hbar$.
4. **Equation `(5.2)` vs Appendix D.3 `(D.38)`–`(D.46c)`, pp. 35, 73–75:** Although Appendix D.3 analyzes one-loop occupation bounds $\sum_i n_i \nu_i \le Q_*$ via `(D.40)`, `(5.2)` projects on the affine clock alone; what shows that Appendix D.3's focusing sector controls the full clock-projected space against the spectral Markov bound `rank 1_{[0,Lambda)}(T) >= m(1 - E/Lambda)` (and reconciles `[P_clock, P_Q] != 0`) is not derived.
5. **Equations `(4.2d)`–`(4.2e)`, `(4.16)`, and Footnote 20, pp. 25, 29, 38:** Extending the Gaussian state from the incoming Weyl $C^*$-subalgebra (whose weak closure is $\mathcal{B}(\mathcal{K}_{\mathscr{A}})$) via `[60]` is an existence step with equivalence deferred in `Footnote 20`, whereas no unitary representation of nonlinear `(4.2d)` is constructed for 4D gravity.
6. **Equations `(4.32)`–`(4.34)`, pp. 33–34:** Within one angular channel (summing infinitely many radial modes $k \ge 1$), `(4.33)` obeys $|A(g)-A_N(g)| \le g^2/(2N)$ and has a nonanalytic $i g^3[\log(2g)-1]$ small-$g$ term explaining `-i H_N` in `(4.34)`, while omitting the angular multiplicity sum and inserting `1/(s omega_1)` externally (`Footnote 17`).
7. **Equations `(5.21d)`, `(5.23b)`, and `(5.38)`, pp. 39–43:** On $0 \le s \le s_* I$, $\mathrm{Tr}(e^{-s}) \ge N e^{-s_*}$ makes $\mathrm{Tr}(C_{\mathscr{D}}^\dagger C_{\mathscr{D}}) < \infty$ directly equivalent to $\dim\mathcal{H}_{\mathscr{D}} < \infty$, while `(5.38)` assumes boost-cut commutativity of $P_{\mathscr{D}}$ at $S$, closed cycle-gluing convergence, and perturbative saddle control `(5.28a)`.
8. **Equations `(5.44)`–`(5.46)`, p. 44:** On $\mathrm{AdS} \sqcup \mathscr{D}$, exact finite algebra gives $\sum_{i,a}|w_i c_a| = 2p(1-p)Z_\beta$ (`8_proofs.lean` `disjoint_product_l1_sum_factorizes`, `disjoint_cut_paired_zero_vs_neg_subset`, `nat_prefix_sum_unbounded_iff_neg_mul_unbounded_below`), so by standard scalar series analysis unconditional arbitrary-subset convergence in `(5.44)` has the exact strength of $Z_\beta < \infty$ unless an independent closed-gluing principle supplies it.
9. **Equations `(5.51)` and `(5.66)`, pp. 45, 48:** Marginality $\Theta_{(\ell)}|_S = 0$ is imposed as a classical condition on the Schwarzschild saddle in `(5.66)`, not as an operator projector inside $P_{\mathscr{D}}$ (`(5.2)`) on $\mathcal{H}_{\mathscr{D}}$.
10. **Page 47 and Footnote 23 `(5.60)`–`(5.61)`, p. 48:** Footnote 23's asymptotic one-loop saddle consistency relation $q = \frac{2x^2}{1+x^2}$ with $q = \frac{257}{302}$ (`(5.68)`) gives $x^2 = \frac{257}{347}$ ($x \approx 0.8606$), so $\ell(\mathscr{D})/r_h$ is not independent of $q$ on that asymptotic saddle.
11. **Equation `(5.67c)`, p. 49:** Recovering Sen's `106/45` from `Tr(C_b^\dagger C_b)` keeps only the smooth $R_{ab}=0$ Euler/Weyl term and assumes UV divergences cancel identically between cyclic and separate gluings at fixed $s_b$.
12. **Equations `(5.71)`–`(5.73)`, p. 50:** Once `(5.71)` assumes $\langle\mathscr{M}_1|\mathscr{M}_2\rangle = \mathrm{Tr}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$, `(5.73)` follows by Parseval; `scripts/gram_audit.py` tests `complete_for_supplied_connected_preparations` via $S = G_{CC} - G_{CP} G_{PP}^+ G_{PC}$ on finite PSD Gram samples (`gram_orthogonal_residual_iff_in_span`, `gram_example_schur_witness`), while deriving `(5.71)` from the 4D path integral remains open.
13. **Equations `(6.13)`–`(6.15)` and `(D.21)`, pp. 53–54, 71:** Although Appendix D.2 (p. 71, before `(D.21)`, citing `(6.14)`) subtracts the local vacuum singularity before coincidence and `(6.6)`–`(6.12)` keep tangent modes in $\ker E^{(1)}$, Section 6.2 still owes the full graviton tensor prescription in `(6.13)` beyond scalar `[63]`, finite ambiguity control, Ward/Bianchi conservation, and identification of the specific smearing map $S$ satisfying $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$ (which does not require $[E^{(1)}, S] = 0$).
14. **Appendix E.3 `(E.15)`–`(E.18)`, pp. 79–80:** Verification of Lorentzian Axiom 5 inherits Section 5.2's unresolved obligations `(5.39c)` ($\dim\mathcal{H}_{\mathscr{D}} < \infty$) and `(5.45)` ($Z_\beta < \infty$) plus closure `(E.15a)` without independent verification.
15. **Equation `(D.45a)`–`(D.46c)` and p. 75:** The flat-space bound $Q_* \lesssim_\epsilon 1 + [\ell(\mathscr{D})/\varrho_S - (1-\epsilon)]^{1/3}$ leaves the $s Q_*$ scaling sensitive to how $\ell(\mathscr{D})/\varrho_S$ behaves as $\varrho_S \to 0$ when $\mathscr{D}$ is not spherically symmetric, and `Q[h]` is not part of `(5.2)`.
16. **PDF Page 12 & Page 48 provenance:** In `3_paper.pdf`, p. 12 contains clipped TikZ labels in Figures 7–8 that `pypdf` extracts as ghost text (avoided by PyMuPDF), and p. 48 interleaves `(5.60)`–`(5.61)` (Footnote 23) and `(5.63)`–`(5.64)` (Footnote 24) inside the main equation sequence `(5.59), (5.62), (5.65)`.

Where any of these points is answered by a passage we overlooked, the dissection improves. Where none is, the surviving conditional core remains valuable—and the unpaid derivations separating it from the abstract's global claims are now explicit.
