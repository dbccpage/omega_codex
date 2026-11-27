# Comments on "An algebraic quantization of gravity from the null cone"

**Paper.** Venkatesa Chandrasekaran, *An algebraic quantization of gravity from the null cone*, arXiv:2611.34924v1 [hep-th], 23 November 2026 (83 pages; SHA-256 `d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af`).  
**Date.** 26 November 2026.  
**From.** [reviewers]

Dear Dr. Chandrasekaran,

We have read your 83-page manuscript and its five appendices line by line and checked its derivations, algebraic identities, numerical integrals, and structural assumptions. We are writing because while the classical null-cone kinematics and several exact calculations are solid, the central nonperturbative claims depend on operator-domain, UV-regularization, angular-mode, and gluing steps that do not follow as written. Most of these gaps can be repaired or explicitly scoped, and we specify how below. Every computation reported here is replayed by `8_checks.py` and `8_proofs.lean`. Where we have misread a passage, we would welcome the correction and will publish an update.

## Summary of our reading

The manuscript contains:

1. a classical first-order edge-mode and Raychaudhuri-clock formulation on truncated intersecting null cones (Section 3, Appendices A–B), contrasted with a 2D JT gravity prologue (Section 2);
2. a `C*`/GNS algebraic framework with a fixed-area Fock space and a closed-form $\mathrm{Li}_2$ one-mode pair amplitude (Section 4, Appendix C);
3. a cycle-permutation argument for $\dim\mathcal{H}_{\mathscr{D}} < \infty$, an AdS boundary trace bound, a Schwarzschild logarithmic entropy calculation, and a two-boundary factorization argument (Section 5, Appendix D);
4. a coherent-state semiclassical and one-loop backreaction derivation (Section 6) and a Lorentzian-to-Euclidean axiomatic equivalence (Appendix E).

Our main findings are:

- The classical null-cone phase space (Section 3), JT counterexample (Section 2), unimodular metric `(4.21a)–(4.22)`, `Li_2(e^{-2i/s})/(2s^2)` sum `(4.33)`, Sen `106/45` / `257/302` arithmetic `(5.67c)–(5.69)`, and two-sided horizon integral `(5.76)` all check out algebraically.
- The non-triviality and finite-dimensionality of $\mathcal{H}_{\mathscr{D}}$ (Sections 4.3, 5.1, 5.2) depend on an un-normal-ordered UV zero-point divergence in `(4.22)`, heuristic cutoff removal beyond finite $\mathcal{L}$ (`(C.15a)–(C.16d)`, Footnote 18), and the unresolved comparison between `(5.2)` and Appendix D.3's $\Theta_{(n)}$ focusing bound `(D.40)`.
- The AdS boundary spectrum deduction `(5.44)–(5.45)` is circular because unconditional net convergence across a disjoint union is equivalent to already assuming $Z_\beta < \infty$.
- The two-boundary factorization identity `(5.73)` assumes single-boundary trace pairing in `(5.71)`.
- In `(6.13)–(6.15)`, Appendix D.2 (p. 71, before `(D.21)`) explicitly subtracts the local vacuum singularity before coincidence for `(6.14)`, but the full tensor backreaction prescription, finite renormalization ambiguities, Ward/Bianchi conservation, and verification that the actual smearing map preserves $\ker E^{(1)}$ and the constraint subspaces remain open.

## A. Points that change or block a result

**A1. The un-normal-ordered shear operator `(4.22)` is conditional on an unproved mode-normalization lower bound, and Appendix C.2 covers only finite mode sets.**

Because `(4.22)` is written as a sum of squares $(\partial_s \hat{z}^1)^\dagger \partial_s \hat{z}^1 + (\partial_s \hat{z}^2)^\dagger e^{2\hat{z}^1} \partial_s \hat{z}^2$ without normal ordering, each radial/angular mode contributes a nonnegative Heisenberg zero-point variance. **Positivity alone ($c_l > 0$) does not establish divergence:** for example, summable positive coefficients $c_l = \frac{2^{-l}}{2l+1} > 0$ yield $\sum_{l=2}^L (2l+1)c_l = \frac{1}{2} - 2^{-L} < \frac{1}{2}$. Divergence $\langle\Omega_{\mathscr{A}}|\widehat{\Xi}_y(v)|\Omega_{\mathscr{A}}\rangle = \infty$ across angular tensor harmonics $l = 2,\dots,L$ ($\sum_{l=2}^L (2l+1) = (L+1)^2 - 4$) follows *conditionally* once the nonlinear shear operator is proved to satisfy a uniform positive per-mode lower bound $c_l \ge c_0 > 0$ (or diverging sum linking `(4.7)`, `(4.32)`, and `(D.41)`), which currently remains an open obligation. Even when that lower bound holds, an infinite expectation in $|\Omega_{\mathscr{A}}\rangle$ removes $|\Omega_{\mathscr{A}}\rangle$ from the form domain without by itself establishing an empty finite-clock sector or absence of a dense domain (for instance, $T e_n = 2^n e_n$ with $|\psi_n|^2 = 2^{-n}$ has infinite expectation yet finite-cutoff spectral probability $1 - 2^{-N}$ and a dense finite-support domain, consistent with `(5.4)–(5.19)`). The sharper gap is that `(C.15a)–(C.16d)` only establish convergence on a finite set $\mathcal{L}$ of canonical pairs, Footnote 18 explicitly flags `(5.16)` as a heuristic for noncommuting operators, and even finite bosonic mode sets admit unbounded occupation numbers without a confining/occupation bound (while finite occupation truncation modifies `[q, p] = i\hbar I`).

*Repair.* Establish a uniform `(L, K)` cutoff-removal bound (beyond Footnote 18's heuristic) together with a confining/occupation bound on the regulated clock/shear operator, and prove the required mode-normalization lower bound for the nonlinear operator.

**A2. The clock cutoff `(5.2)` omits Appendix D.3's transverse focusing bound `Q[h]` (`(D.40)`), and joint cutoffs do not commute.**

In `(4.22)` and `(4.26)`, $\widehat{\Xi}_y(v)$ contains only $\partial_v \hat{z}^\alpha$ and no angular derivatives $\mathring{\nabla}_A$, and `(5.2)` projects solely on $\widehat{\bar{u}}_* \le \ell(\mathscr{D})$ without Appendix D.3's transverse-expansion functional `Q[h]` in `(D.40)` (from $\Theta_{(n)}$ data in `(D.38)–(D.46c)`). Classical amplitude rescaling at large $l$ does not by itself construct mutually orthogonal quantum states under one spectral cutoff, nor does omitting $\mathring{\nabla}_A$ in `(4.22)` settle whether the constrained quantum operator is angular-blind. The decisive test is the spectral Markov bound: for $m$ orthonormal form-domain states with $\langle e_i, T e_i \rangle \le E < \Lambda$, $\mathrm{rank}\,\mathbf{1}_{[0,\Lambda]}(T) \ge m(1 - E/\Lambda)$, alongside deriving the relation between `(5.2)` and `(D.40)`.

*Repair.* Either derive directly how `(5.2)` constrains $\Theta_{(n)}$ and high-$l$ orthogonal states below a spectral cutoff, or combine $\widehat{\bar{u}}_*$ with $\widehat{Q}[h] \le Q_*$ via a declared joint closed subspace, combined positive operator, or sequential protocol (since $[P_{\mathrm{clock}}, P_Q] \neq 0$ in general, raw projector multiplication $P_{\mathrm{clock}} P_Q$ is neither self-adjoint nor a projector).

**A3. The AdS boundary finiteness deduction `(5.44)–(5.45)` is circular.**

On the disjoint union of the AdS thermal cylinder and $\mathscr{D}$, the partial sums `(5.44)` over finite sets $F$ factor as $\sum_{(i,a)\in F} w_i v_a [\mathbf{1}_I(\mathscr{A}_a) - p]$. Paired rows can cancel to $0$ (for $v=(1/2,1/2)$, $p=1/2$, $w_i=1$, each pair sums to $+1/4 - 1/4 = 0$), while a finite subset of negative entries grows as $-N/4$, and $\sum_{i,a}|w_i c_a| = (\sum_i w_i)(\sum_a |c_a|)$. Thus assuming unconditional net convergence as $F \to \infty$ is algebraically equivalent to already assuming $Z_\beta = \sum_i w_i < \infty$, independently of $\dim\mathcal{H}_{\mathscr{D}} < \infty$.

*Repair.* Drop the claim that $\dim\mathcal{H}_{\mathscr{D}} < \infty$ forces $Z_\beta < \infty$ across a disjoint manifold, and treat `(5.45)` as an independent hypothesis on the AdS boundary theory.

**A4. Two-boundary factorization `(5.73)` assumes single-boundary trace pairing in `(5.71)`.**

Equation `(5.71)` sets $\langle \mathscr{M}_1 | \mathscr{M}_2 \rangle = \mathrm{Tr}_{\mathcal{H}_\Sigma}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$. Any model with baby-universe or disconnected-topology cross-correlations [74] contributes an extra positive Schur-complement residual $S = G_{CC} - G_{CP} G_{PP}^+ G_{PC}$ (or $\Delta_{\mathrm{BU}}$) to $\langle\mathscr{M}|\mathscr{M}\rangle$, making the norm defect in `(5.73)` equal to that residual.

*Repair.* Derive `(5.71)` from the 4D path integral without summing only over single-boundary states (e.g., testing $S = 0$ on generated product vs connected boundary data), or state `(5.73)` as conditional on vanishing baby-universe variance.

**A5. One-loop backreaction `(6.13)–(6.15)` leaves full tensor renormalization, Ward/Bianchi conservation, and smearing kernel preservation open.**

Appendix D.2 (p. 71, immediately before `(D.21)`, cross-referencing `(6.14)`) explicitly states that the local vacuum singularity is subtracted before taking coincidence in both affine and transverse coordinates `[33, 63]`. However, three substantive obligations remain for Section 6.2: (i) specifying how that subtraction defines the full tensor backreaction source in `(6.13)`, (ii) controlling finite renormalization ambiguities (whose quadratic-curvature terms depend on model, background, scheme, and perturbative order) together with Ward/Bianchi conservation of the renormalized source, and (iii) verifying whether the actual smearing map $S$ preserves $\ker E^{(1)}$ and the linearized constraint subspaces (`[L, S] = 0` holds for on-shell mode filters in `(6.11)–(6.12)`, whereas generic spacetime filters can fail).

*Repair.* State the full renormalized tensor prescription and finite ambiguity / Ward–Bianchi conditions in `(6.13)` and `(6.16)`, and specify the exact smearing map $S$ and check $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$.

## B. Points that limit scope

**B1. Existence and representation compatibility of the algebraic construction (Section 4.1–4.2, Footnote 20).** Once a nonzero $C^*$-algebra and genuine subalgebra are established, choosing a pure extension $\omega$ via `[60]` is a standard existence step, and Footnote 20 explicitly defers unitary equivalence across choices of $\omega$ without claiming uniqueness. The remaining obligation is constructing a nontrivial unitary representation of the nonlinear shift relation `(4.2d)–(4.2e)` for 4D constrained BF theory and determining which observables depend on the chosen extension $\omega$.

**B2. Cut-gluing commutativity and closed thermal traces (`(4.30)`, `(5.38)`).** The one-cut Cauchy–Schwarz bound `(4.30)` applies to already constructed Hilbert vectors and unitaries and does not establish closed thermal trace finiteness $\mathrm{Tr}(C^\dagger C) < \infty$. In `(5.38)`, the contradiction `Z_P[X] <= 0 < Z[X]` uses the boosted two-point ratio `4 e^eta / (1 + e^eta)^2` in `(5.29)` together with the assumption that `P_D` commutes with cutting/closing at $S$ as `(4.29)` while evaluating `Z[X]` in a one-loop saddle approximation `(5.28a)` (needing a remainder bound below the boost margin).

**B3. Classical saddle selection and pinned ratio $x = \sqrt{257/347}$ in Section 5.3.** Marginality `(5.51)` is imposed on the classical Schwarzschild saddle in `(5.66)`, not on $\mathcal{H}_{\mathscr{D}}$. Furthermore, while p. 47 writes as if $\ell(\mathscr{D})/r_h > 1 - \epsilon$ can be chosen freely, Footnote 23 (`(5.61)`) together with `q = 257/302` (`(5.68)`) pins $x = (1-\epsilon)r_h/\ell(\mathscr{D}) = \sqrt{257/347} \approx 0.8606$ (giving $\alpha = q/(2(1-q)) = 257/90$ and $106/45$ at fixed mass).

**B4. Single-harmonic kinematic origin of `(4.33)`.** The `Li_2(e^{-2i/s})/(2s^2)` amplitude sums one angular harmonic and inserts the shift `1/(s omega_1)` by hand (`Footnote 17`), rather than deriving it from 4D gravitational interactions.

**B5. Circularity in Appendix E.3.** Checking Lorentzian Axiom 5 (`(E.17)–(E.18)`) imports `(5.39c)` and `(5.45)`, making Appendix E.3 conditional on Section 5.2.

## C. Notation and presentation notes

| Where | As printed | Note / Should be |
|---|---|---|
| `(4.34)`, p. 34 | $\frac{G_N^3}{3!}\frac{\partial^3}{\partial G_N^3}[\dots]\big|_{G_N=0} = -\frac{i}{s^3}\sum \frac{1}{k}$ | Standard Taylor notation `g^3 A_N'''(0)/3!` (evaluation applies to the derivative, leaving `g^3` outside); note only the one-harmonic / external `1/(s omega_1)` scope caveat (`B4`). |
| p. 47–48 vs `(5.61)` | `at fixed \ell(\mathscr{D})/r_h` (p. 48) | Clarify that on the one-loop trace saddle `q = 257/302`, Footnote 23 pins `x^2 = 257/347` ($x \approx 0.8606$), so `ell(D)/r_h` is not freely chosen independently of `q`. |
| `(D.46c)` / p. 75 | $Q_* \lesssim_\epsilon 1 + [\ell(\mathscr{D})/\varrho_S - (1-\epsilon)]^{1/3}$ | State how the ambient $\varrho_S$-dependent curvature and non-spherical cut assumptions keep $s Q_*$ bounded as $\varrho_S \to 0$. |
| p. 48 | `(5.59)` $\to$ `(5.62)` $\to$ `(5.65)` | `(5.60)–(5.61)` sit in Footnote 23 and `(5.63)–(5.64)` in Footnote 24; helpful to cross-reference in text. |
| p. 12, Figs. 7–8 | Clipped TikZ labels `(a) (b) (c)` in PDF | Re-export TikZ figures without hidden clipped text layers so standard PDF extractors (`pypdf`) do not emit ghost labels. |

## D. Ordered roadmap to discharge open steps

1. Establish a uniform `(L, K)` cutoff-removal bound and confining/occupation budget on the regulated clock/focusing pair `(u_bar_*, Q[h])` across $\mathcal{K}_{\mathscr{A}}$ beyond Footnote 18's heuristic `(5.16)`, specifying a joint subspace or sequential protocol when `[P_clock, P_Q] != 0`.
2. Construct a nontrivial representation (or existence argument) for `(4.2d)`–`(4.2e)` and determine observable dependence on the pure extension $\omega$ (Footnote 20).
3. Verify cut-gluing commutativity with the combined projector $P_{\mathscr{D}}$ under relative boosts (`(5.38)`) and establish closed thermal trace finiteness $\mathrm{Tr}(C^\dagger C) < \infty$ with a remainder bound below the boost margin.
4. Remove the disjoint-union AdS trace inference `(5.44)–(5.45)` and obtain $Z_\beta < \infty$ directly from AdS dynamics.
5. Separate the Schwarzschild saddle approximation `(5.66)` from operator marginality on $\mathcal{H}_{\mathscr{D}}$ and clarify the pinned $x = \sqrt{257/347}$ constraint.
6. Test connected vs product boundary completeness via the Schur Gram residual `S = G_{CC} - G_{CP} G_{PP}^+ G_{PC}` in `(5.71)–(5.73)`, and extend Appendix D.2's local subtraction to the full tensor prescription, finite ambiguity control, Ward/Bianchi conservation, and smearing kernel check in `(6.13)–(6.16)`.

## How to check this letter

`py -3.12 8_checks.py` replays every derivation, numerical integral, and citation check above; `lean 8_proofs.lean` checks the bounded Lean 4 theorems. The extracted 83-page reading edition is `3_paper.md`.

With respect for a rich and detailed construction that states its equations explicitly enough to check,

[reviewers]
