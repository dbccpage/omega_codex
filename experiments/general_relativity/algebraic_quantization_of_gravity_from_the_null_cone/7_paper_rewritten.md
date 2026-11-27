# Null-Cone Classical Kinematics and Conditional Algebraic Subregions: Clean-Room Reconstruction

This document rebuilds the surviving mathematical core of Chandrasekaran (2026) under explicit hypotheses (`H1`–`H9`), separates what follows into numbered propositions (`P1`–`P8`) and formal obstruction propositions (`X1`–`X4`), and records the remaining unpaid obligations (`O1`–`O6`). All symbolic and numerical checks are replayed by `7_paper_rewritten_checks.py`.

---

## Conventions

- Spacetime signature is $(-,+,+,+)$; $G_N$ and $\hbar$ are retained explicitly; $\ell_P = \sqrt{G_N\hbar}$.
- $S$ denotes the smooth two-sphere intersection corner of incoming ($\mathscr{H}_p$) and outgoing ($\mathscr{H}_q$) null cones truncated at spacelike caps $\Sigma_0, \Sigma_1$.
- $v = \varrho/\varrho_S(y) \in [\epsilon, 1]$ is the normalized area-radius coordinate along expanding null generators ($\partial_u\varrho > 0$, $0 < \epsilon < 1$).

---

## Hypotheses

- **H1 (Plebański invertible branch):** On a cobordism $\mathscr{M}: \Sigma_0 \to \Sigma_1$, $B^{\mu\nu} = \frac{1}{2}\epsilon^{\mu\nu}{}_{\rho\sigma} e^\rho \curlywedge e^\sigma$ with invertible tetrad $e^\mu{}_a$ and $\epsilon^{\mu\nu\rho\sigma}\Phi_{\mu\nu\rho\sigma} = 4\Lambda$.
- **H2 (Regular caustic-free null cones):** $(e, \mathfrak{e}_\Sigma) \in \mathscr{B}_\epsilon$ with $\partial_u\varrho > 0$ on $[\epsilon, 1]$ and smooth conformal metric $\bar{q}_{AB}(v, y)$ ($\det\bar{q} = \det\epsilon_0$).
- **H3 (JT prologue setup):** $\mathrm{AdS}_2$ metric $ds^2 = L_{\mathrm{AdS}}^2 \sec^2\sigma(-d\tau^2 + d\sigma^2)$ with $\lambda_c = \epsilon w/2$ and massless scalar $\varphi$.
- **H4 (Fixed-area Gaussian Fock space):** At fixed $\mathscr{A} > 0$, countable canonical pairs $(q_j, p_j)$ carry Gaussian reference state $|\Omega_{\mathscr{A}}\rangle$ of `(4.7)` on $\mathcal{K}_{\mathscr{A}} \simeq \bigoplus_{m\ge 0} \mathrm{Sym}^m \ell^2(\mathbb{N})$.
- **H5 (Nonlinear shift algebra & pure extension):** There exists a non-degenerate unitary representation $\pi_\omega$ compatible with `(4.2d)`–`(4.2e)` extending $\mathcal{B}(\mathcal{K}_{\mathscr{A}})$ via pure state $\omega$ `(4.16)` with unitary cap evolutions $U_{\mathscr{M}}$ (with observable dependence on $\omega$ tracked explicitly).
- **H6 (Regulated mode cutoff $\mathcal{L}$, confining budget, and joint transverse subspace):** Mode space is restricted either to a finite canonical set $\mathcal{L}$ (`(C.15a)`) with an occupation/confining budget, or by a declared joint closed subspace / combined positive constraint incorporating $\widehat{Q}[h] \le Q_*$ (`(D.40)`) alongside $\widehat{\bar{u}}_*$ (accounting for $[P_{\mathrm{clock}}, P_Q] \neq 0$).
- **H7 (Boost-cut invariance, closed trace finiteness, & one-loop dominance):** Cutting $\mathscr{D}$ at $S$ commutes with $P_{\mathscr{D}}$ under relative boosts, closed thermal trace $\mathrm{Tr}(C^\dagger C) < \infty$ holds, and the uncut expectation $\langle\Delta_\eta\widehat{\mathcal{O}}\rangle_{C_b}$ is dominated by the smooth one-loop saddle `(5.28a)` with remainder below the boost margin.
- **H8 (Schwarzschild saddle marginality):** The thermal trace `Z(ell)` is evaluated around classical $R_{ab}=0$ Schwarzschild saddles satisfying $\Theta_{(\ell)}|_S = 0$ with UV cancellation across cyclic vs separate gluings.
- **H9 (Single-boundary trace pairing):** Connected two-boundary fillings satisfy $\langle\mathscr{M}_1|\mathscr{M}_2\rangle = \mathrm{Tr}_{\mathcal{H}_\Sigma}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$, i.e., vanishing Schur Gram residual $S = G_{CC} - G_{CP} G_{PP}^+ G_{PC} = 0$.

---

## Surviving Propositions and Theorems

- **Proposition P1 (JT clock & orthogonal fixed-dilaton states, under H3):** The affine clock $u_*(w)$ of `(2.4c)` is strictly increasing in $w$, vanishes at $\epsilon = 1$, and approaches $L_{\mathrm{AdS}}\sinh(w/(2L_{\mathrm{AdS}}))$ as $\epsilon \to 0$. The homogeneous mode $\Delta\Phi = c\sin\tau/\cos\sigma$ solves `(2.8)` while vanishing at both corners, leaving $p_{u_*}$ unbounded and producing infinitely many orthogonal states $\Psi_n$ `(2.14a)` distinguished by $\mathcal{Q}(u_* p_{u_*})$ in `(2.15)`.
- **Proposition P2 (4D Raychaudhuri clock & unimodular DeWitt metric, under H1–H2):** On $\mathscr{B}_\epsilon$, $\partial_u\varrho = p_{\epsilon,y} e^{-\Xi_y(v)}$ solves `(3.25f)`, the clock $u_*(y) = \varrho_S(y)\int_\epsilon^1 e^{\Xi_y(v)} dv$ is invariant under positive affine rescaling, and `(4.21a)` has $\det\bar{q} = 1$ with DeWitt metric `diag(1, exp(2 z^1))`.
- **Proposition P3 (Fixed-area ray algebra & GNS irreducibility, under H4–H5):** On $\mathcal{K}_{\mathscr{A}}$, Weyl-quantized Schwartz operators generate all rank-one projections so $\mathcal{M}_{\mathscr{A}} = \mathcal{B}(\mathcal{K}_{\mathscr{A}})$, and a pure extension $\omega$ yields an irreducible representation $\pi_\omega(\mathcal{A})'' = \mathcal{B}(\mathcal{H}_\omega)$ with unitary cap evolution `(4.18)` and one-cut Cauchy–Schwarz bound `(4.30)` on constructed vectors/unitaries (which does not by itself establish closed thermal trace finiteness $\mathrm{Tr}(C^\dagger C) < \infty$).
- **Proposition P4 (One-mode $\mathrm{Li}_2$ pair amplitude, under H4):** For a single angular harmonic with $(\Delta q_k)^2 = 1/(2sk)$ and prescribed unitary phase $e^{-i k/s}$ per graviton, $\sum_{k=1}^\infty 2(\Delta q_k)^4 e^{-2ik/s} = \mathrm{Li}_2(e^{-2i/s})/(2s^2)$ converges absolutely for all $s > 0$, whereas termwise expansion in $1/s$ gives $\frac{G_N^3}{3!}\frac{\partial^3}{\partial G_N^3}[\dots]|_{G_N=0} = -\frac{i}{s^3}\sum_{k=1}^N \frac{1}{k}$ (exact Taylor coefficient $-i H_N$).
- **Proposition P5 (Conditional clock-area bound & finite dimension, under H4–H7):** On any regulated space where $P_{\mathscr{D}}$ satisfies H6, $(1-\epsilon)^2 \widehat{\mathscr{A}} \le 4\pi \widehat{\bar{u}}_*^2 \le 4\pi \ell(\mathscr{D})^2$, and the cycle-permutation bound `(D.25)` + boost ratio $\frac{4e^\eta}{(1+e^\eta)^2} = 1 - \tanh^2(\eta/2)$ yield $\dim\mathcal{H}_{\mathscr{D}} < \infty$.
- **Theorem T6 (Conditional Schwarzschild entropy log coefficient, under H5–H8):** On the $R_{ab}=0$ Schwarzschild saddle with $\Theta_{(\ell)}|_S = 0$ and $\int_S R[q]\,dA = 8\pi$, `(5.67c)` gives $\frac{106}{45}\log s_b$, the measure `(5.66)` gives $\alpha = \frac{257}{90}$ and $q = \frac{257}{302}$, Footnote 23 pins $x^2 = \frac{257}{347}$, and fixed-mass conversion yields $\frac{q}{2(1-q)} - \frac{1}{2} = \frac{106}{45}$.
- **Proposition P7 (Perturbative two-sided horizon correlator):** Under linearized odd-parity quadrupole pairing `(5.75)`, the thermal integral `(5.76)` evaluates to $-c_\perp/(u_L+u_R)^2$ and the second-derivative area correlator `(5.77b)` equals $2c_\perp^2/(u_L+u_R)^4$.
- **Proposition P8 (Conditional Lorentzian–Euclidean equivalence):** Any cobordism amplitude $\zeta_L$ satisfying Axioms 1–5 `(E.1)–(E.5)` (including finite compact-energy traces) intertwines isometrically with the Euclidean axioms of `[36]`.

---

## Obstruction Propositions (Where Unconditional Claims Fail)

- **Obstruction X1 (Conditional UV domain divergence & uniform cutoff-removal gap on $\mathcal{K}_{\mathscr{A}}$):** Without normal ordering or a finite cutoff $\mathcal{L}$, `(4.22)` sums angular tensor harmonics with multiplicity $\sum_{l=2}^L (2l+1) = (L+1)^2 - 4$: under a uniform positive per-mode lower bound $c_l \ge c_0 > 0$ (`8_proofs.lean`: `zero_point_angular_sum_diverges`), this partial sum diverges as $L \to \infty$ (removing $|\Omega_{\mathscr{A}}\rangle$ from the form domain without establishing an empty finite-clock sector or no dense domain, as witnessed by $T e_n = 2^n e_n$ with $|\psi_n|^2 = 2^{-n}$ and finite-cutoff probability $1 - 2^{-N}$). Positivity alone does not yield divergence ($c_l = \frac{2^{-l}}{2l+1} > 0$ gives $\sum_{l=2}^L (2l+1)c_l = \frac{1}{2} - 2^{-L} < \frac{1}{2}$), so establishing the mode-normalization lower bound for the nonlinear shear operator `(4.22)` remains an open obligation alongside the lack of a uniform `(L, K)` cutoff-removal bound beyond `(C.15a)–(C.16d)` and Footnote 18's heuristic `(5.16)` and the absence of a bosonic occupation budget.
- **Obstruction X2 (Clock `(5.2)` vs transverse focusing `(D.40)` and noncommuting projectors):** `(4.22)` and `(5.2)` omit Appendix D.3's $\Theta_{(n)}$ transverse focusing bound `Q[h] <= Q_*` (`(D.38)–(D.46c)`), leaving open whether `P_D` alone admits arbitrarily many orthogonal states under one spectral cutoff via the spectral Markov bound $\mathrm{rank}\,\mathbf{1}_{[0,\Lambda]}(T) \ge m(1 - E/\Lambda)$ (and because $[P_{\mathrm{clock}}, P_Q] \neq 0$ in general, naive projector multiplication fails self-adjointness and idempotence).
- **Obstruction X3 (Disjoint-union AdS trace circularity):** On $\mathscr{D} \sqcup \mathrm{AdS}$, paired rows can sum to $0$ while negative-only finite subsets grow as $-N/4$, and $\sum_{i,a}|w_i c_a| = (\sum_i w_i)(\sum_a |c_a|)$; thus unconditional convergence of the finite-subset net `(5.44)` to $0$ holds if and only if $\sum_i w_i < \infty$ already holds (`8_proofs.lean`), independently of $\dim\mathcal{H}_{\mathscr{D}}$.
- **Obstruction X4 (Wormhole Schur residual & backreaction tensor renormalization):** Under H9, the Schur Gram residual $S = G_{CC} - G_{CP} G_{PP}^+ G_{PC}$ is zero by assumption (`(5.71)`). In `(6.13)–(6.15)`, Appendix D.2 (before `(D.21)`, citing `(6.14)`) explicitly subtracts the local vacuum singularity before coincidence, leaving open the full tensor prescription in `(6.13)`, finite renormalization ambiguities, Ward/Bianchi conservation, and verification that the actual smearing map $S$ preserves $\ker E^{(1)}$ (`S(ker E^{(1)}) \subseteq \ker E^{(1)}`).

---

## Open Problems (`O1`–`O6`)

- **O1:** Construct a concrete unitary representation compatible with `(4.2d)–(4.2e)` for 4D constrained BF theory and determine which observables depend on the chosen pure extension $\omega$.
- **O2:** Establish a uniform `(L, K)` resolvent-tail / cutoff-removal bound on the regulated positive clock operator across the full infinite-mode Fock space (closing Footnote 18's heuristic) together with an occupation/confining budget.
- **O3:** Reconcile `Q[h]` `(D.40)` with $P_{\mathscr{D}}$ `(5.2)` on a declared joint subspace (accounting for $[P_{\mathrm{clock}}, P_Q] \neq 0$) and establish boost-cut commutativity of `P_D` at $S$ nonperturbatively.
- **O4:** Prove $Z_\beta < \infty$ from AdS boundary/bulk dynamics without disjoint-union circularity.
- **O5:** Test connected vs product boundary completeness via the Schur Gram residual $S = G_{CC} - G_{CP} G_{PP}^+ G_{PC}$ in `(5.71)–(5.73)` within the 4D Lorentzian path integral.
- **O6:** Extend Appendix D.2's local subtraction to a full renormalized tensor prescription in `(6.13)` with controlled finite ambiguities, Ward/Bianchi conservation, and smearing kernel preservation $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$.

---

## Assumption Ledger

| Supplied in paper / setup | Required, repaired, or open |
|---|---|
| Invertible tetrad `(3.4)` and smooth $\mathscr{B}_\epsilon$ `(3.18)` | Quantum cover-independence and caustic-sector sum |
| Fixed-area Fock space $\mathcal{K}_{\mathscr{A}}$ `(4.7)` | Representation of nonlinear `(4.2d)` and observable dependence on $\omega$ (fn. 20) |
| Finite-$\mathcal{L}$ Wigner convergence `(C.15)–(C.16)` | Uniform `(L, K)` cutoff removal, occupation budget, and noncommuting bound (fn. 18) |
| Classical `Theta_(n)` focusing bound `Q[h]` `(D.40)` | Joint subspace / spectral Markov bound inside $P_{\mathscr{D}}$ (`[P_clock, P_Q] != 0`) |
| Smooth $R_{ab}=0$ Schwarzschild saddle in `(5.66)` | Operator marginality on $\mathcal{H}_{\mathscr{D}}$ and explicit $x=\sqrt{257/347}$ pin |
| Trace-pairing `(5.71)` and App. D.2 local subtraction (`(6.14)`) | Schur Gram residual $S=0$ proof, full tensor prescription/ambiguities/Ward–Bianchi, and $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$ |
