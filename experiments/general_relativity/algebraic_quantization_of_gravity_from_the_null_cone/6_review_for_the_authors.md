# Comments on "An algebraic quantization of gravity from the null cone"

**Paper.** Venkatesa Chandrasekaran, *An algebraic quantization of gravity from the null cone*, manuscript dated 23 November 2026; arXiv:2611.34924v1 [hep-th] submitted 25 November 2026 (83 pages; SHA-256 `d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af`).  
**Date.** 27 November 2026.  
**From.** [reviewers]

Dear Dr. Chandrasekaran,

We have read your 83-page manuscript and its five appendices line by line and checked its local derivations, algebraic identities, contour integrals, and structural assumptions. While the classical null-cone kinematics and several exact calculations hold as written, the central nonperturbative deductions depend on operator-domain, uniform cutoff-removal, transverse-focusing, and gluing steps that remain open. Most of these obligations can be closed or explicitly scoped, and we outline concrete options below. Where we have misread a passage, we welcome the correction and will update our notes.

## Summary of our reading

The manuscript contains:

1. a classical first-order edge-mode and Raychaudhuri-clock formulation on truncated intersecting null cones (Section 3, Appendices A–B), contrasted with a 2D JT gravity prologue (Section 2);
2. a `C*`/GNS algebraic framework with a fixed-area Fock space and a closed-form $\mathrm{Li}_2$ pair amplitude in one angular channel (Section 4, Appendix C);
3. a cycle-permutation argument for $\dim\mathcal{H}_{\mathscr{D}} < \infty$, an AdS boundary trace argument, a Schwarzschild logarithmic entropy calculation, and a two-boundary pairing argument (Section 5, Appendix D);
4. a coherent-state semiclassical and one-loop backreaction derivation (Section 6) and a Lorentzian-to-Euclidean axiomatic equivalence (Appendix E).

Our main findings are:

- The classical null-cone phase space on its declared invertible-tetrad caustic-free domain (Section 3), JT contrast calculation (Section 2), unimodular metric `(4.21a)–(4.22)`, one-channel `Li_2(e^{-2i/s})/(2s^2)` sum `(4.33)` and its cubic Taylor / `g^3 log(2g)` asymptotics `(4.34)`, Sen `106/45` and `257/302` arithmetic `(5.67c)–(5.69)`, ground-state projector membership $Q_0 \in \mathcal{M}_\partial$ on p. 45 by bounded Borel spectral calculus once a finite-multiplicity ground state exists, and the analytic residue evaluation of `(5.76)` all check out.
- Constructing a closed densely defined limiting clock operator for `(4.22)–(4.26)` and establishing $\dim\mathcal{H}_{\mathscr{D}} < \infty$ (Sections 4.3, 5.1, 5.2) remain open beyond Appendix C.2's finite mode sets $\mathcal{L}$ and Footnote 18's noncommuting heuristic `(5.16)`, as does showing that Appendix D.3's one-loop transverse-focusing occupation bound `(D.40)` controls the full clock-projected space `(5.2)`.
- On the disjoint union $\mathrm{AdS} \sqcup \mathscr{D}$, unconditional arbitrary-subset convergence in `(5.44)` has the exact scalar strength of $Z_\beta < \infty$ in `(5.45)` unless an independent closed-gluing convergence principle is supplied.
- Once `(5.71)` assumes single-boundary trace pairing and product completeness, `(5.73)` follows by Parseval; deriving `(5.71)` from the 4D gravitational path integral is the open step.
- In `(6.13)–(6.15)`, Appendix D.2 (p. 71, before `(D.21)`) subtracts the local vacuum singularity before coincidence, leaving open the full graviton tensor prescription beyond scalar `[63]`, finite curvature ambiguities, Ward/Bianchi conservation, and identification of the specific smearing map $S$ satisfying $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$.

## A. Points that change or block a result

**A1. Constructing the limiting clock operator beyond finite mode sets $\mathcal{L}$ and Footnote 18's heuristic.**

Equation `(4.22)` writes $(\partial_s \hat{z}^1)^\dagger \partial_s \hat{z}^1 + (\partial_s \hat{z}^2)^\dagger e^{2\hat{z}^1} \partial_s \hat{z}^2$ without normal ordering so that $\widehat{\Xi}_y(v) \ge 0$. *If* the nonlinear operator obeys a uniform positive per-mode expectation floor across angular tensor harmonics $l = 2,\dots,L$ (whose multiplicity sums to `(L+1)^2 - 4`), then $\langle\Omega_{\mathscr{A}}|\widehat{\Xi}_y(v)|\Omega_{\mathscr{A}}\rangle = +\infty$, though establishing such a nonlinear per-mode floor linking `(4.7)`, `(4.32)`, and `(D.41)` is not yet done. Conversely, on any closed densely defined nonnegative self-adjoint operator $T$, the spectral theorem gives $\mathbf{1}_{[0,\ell]}(T)\psi \to \psi$ as $\ell \to \infty$ even when $\langle\psi, T\psi\rangle = +\infty$ (for instance, $T e_n = 2^n e_n$ with $|\psi_n|^2 = 2^{-n}$ has infinite mean yet finite-cutoff spectral mass $1 - 2^{-N}$). The substantive gap is constructing that closed densely defined limiting clock operator: `(C.15a)–(C.16d)` prove convergence only for a finite set $\mathcal{L}$ of canonical pairs, Footnote 18 flags `(5.16)` as a heuristic for noncommuting operators, pointwise regulator decay (such as $f_N(L) = N/(L+N) \to 0$ at fixed $N$ while $\sup_N f_N(L) = 1$) is non-uniform, and finite bosonic mode sets admit unbounded occupation numbers without a confining budget.

*Repair.* Construct the closed densely defined limiting clock form (or keep explicit `(L, K)` regulator dependence) and replace Footnote 18's heuristic in `(5.16)` with a uniform operator/resolvent bound.

**A2. Relating Appendix D.3's transverse-focusing occupation bound `(D.40)` to the clock-only projector `(5.2)`.**

Appendix D.3 (`(D.38)–(D.46c)`) analyzes transverse-focusing constraints and one-loop occupation bounds $\sum_i n_i \nu_i \le Q_*$ via `Q[h]` in `(D.40)` (with radial weight $\frac{v}{8} - (1-v)\frac{v}{8} = \frac{v^2}{8}$). However, `(5.2)` on p. 35 defines $\mathcal{H}_{\mathscr{D}}$ using $P_{\mathscr{D}} = \mathbf{1}_{[0,\ell(\mathscr{D})]}(\widehat{\bar{u}}_*)$ alone. What remains open is showing that Appendix D.3's one-loop focusing bound controls the *entire* clock-projected space in `(5.2)` against the spectral Markov bound: for $m$ orthonormal form-domain states satisfying $\langle e_i, T e_i \rangle \le E < \Lambda$, $\mathrm{rank}\,\mathbf{1}_{[0,\Lambda)}(T) \ge m(1 - E/\Lambda)$.

*Repair.* Either prove that the constrained clock operator in `(5.2)` enforces the transverse-focusing bound across the full Hilbert space, or define $\mathcal{H}_{\mathscr{D}}$ via a joint clock-and-focusing quadratic form / closed subspace (since $[P_{\mathrm{clock}}, P_Q] \neq 0$ in general, raw projector multiplication $P_{\mathrm{clock}} P_Q$ is neither self-adjoint nor idempotent).

**A3. Unconditional subset convergence on disjoint $\mathrm{AdS} \sqcup \mathscr{D}$ in `(5.44)–(5.45)` already has trace-class strength.**

On the disjoint union of the AdS thermal cylinder and $\mathscr{D}$, let $c_a = v_a[\mathbf{1}_I(\mathscr{A}_a) - p]$ with $\sum_a v_a = 1$ and $p = \sum_{a\in I} v_a \in (0, 1)$. Exact algebra gives $\sum_a c_a = 0$, $\sum_a |c_a| = 2p(1-p)$, and $\sum_{i,a}|w_i c_a| = 2p(1-p) Z_\beta$ (for $v=(1/2,1/2)$, $p=1/2$, $w_i=1$, paired rows sum to $0$ while negative-only subsets sum to $-N/4$). By the standard scalar equivalence between unconditional convergence over arbitrary finite subsets $F$ and absolute summability, asserting unconditional subset convergence in `(5.44)` presupposes $2p(1-p)Z_\beta < \infty$ unless an independently justified closed-gluing convergence principle supplies it. (Once `(5.45)` provides a finite-multiplicity ground state, $Q_0 \in \mathcal{M}_\partial$ on p. 45 follows directly by spectral calculus.)

*Repair.* Supply an independent closed-gluing convergence principle for `(5.44)`, or state $Z_\beta < \infty$ in `(5.45)` as an explicit AdS boundary hypothesis.

**A4. Two-boundary Parseval identity `(5.73)` rests on assuming single-boundary pairing `(5.71)`.**

Once `(5.71)` posits $\langle \mathscr{M}_1 | \mathscr{M}_2 \rangle = \mathrm{Tr}_{\mathcal{H}_\Sigma}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$, `(5.73)` follows by Parseval. On any finite PSD Gram matrix of boundary preparations, the Schur complement $S = G_{CC} - G_{CP} G_{PP}^+ G_{PC}$ tests `complete_for_supplied_connected_preparations` (note that correlations can exist inside a factorized space without forcing $S > 0$, and $S > 0$ on an incomplete product sample such as $P=\{|00\rangle\}, C=\{|11\rangle\}$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$ vanishes once the full product basis is included).

*Repair.* Derive the norm and product-completeness identification `(5.71)` from the 4D Lorentzian gravitational path integral, or state `(5.73)` as conditional on `(5.71)`.

**A5. Full graviton tensor renormalization, Ward/Bianchi conservation, and the specific smearing map $S$ in `(6.13)–(6.15)`.**

Appendix D.2 (p. 71, immediately before `(D.21)`, citing `(6.14)`) states local vacuum singularity subtraction before coincidence `[33, 63]`, and `(6.6)–(6.12)` construct $\delta_I g$ from tangent variations of exact classical solutions so $E^{(1)}[\delta_I g] = 0$. What remains open is: (i) extending scalar Hollands–Wald citations `[63]` to specify the full graviton tensor prescription in `(6.13)`, (ii) fixing finite local curvature renormalization ambiguities and verifying Ward/Bianchi conservation after subtraction, and (iii) identifying the specific smearing map $S$ in `(6.14)` and verifying kernel preservation $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$ (which is weaker than full commutation $[E^{(1)}, S] = 0$, though generic filters can still leave $\ker E^{(1)}$).

*Repair.* Specify the full renormalized graviton tensor prescription and Ward/Bianchi check in `(6.13)–(6.16)`, and write out the specific smearing map $S$ with a verification of $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$.

## B. Points that limit scope

**B1. Incoming Weyl $C^*$-subalgebra vs weak closure and nonlinear `(4.2d)` representations (Section 4.1–4.2, Footnote 20).** Extending the Gaussian state from the incoming Weyl $C^*$-subalgebra on $\mathcal{K}_{\mathscr{A}}$ (whose weak closure is $\mathcal{B}(\mathcal{K}_{\mathscr{A}})$) to a pure state $\omega$ on $\mathcal{A}$ via `[60]` in `(4.16)` is a standard existence step, with unitary equivalence deferred in Footnote 20. Constructing a nontrivial unitary representation of nonlinear `(4.2d)–(4.2e)` and tracking observable dependence on $\omega$ remain open.

**B2. Bounded-area trace equivalence and boost-cut gluing (`(4.30)`, `(5.21d)`, `(5.23b)`, `(5.38)`).** One-cut Cauchy–Schwarz `(4.30)` does not establish closed thermal trace finiteness, and on $0 \le s \le s_* I$ with $C_{\mathscr{D}}^\dagger C_{\mathscr{D}} = e^{-s}$, $\mathrm{Tr}(e^{-s}) \ge N e^{-s_*}$ makes $\mathrm{Tr}(C_{\mathscr{D}}^\dagger C_{\mathscr{D}}) < \infty$ directly equivalent to $\dim\mathcal{H}_{\mathscr{D}} < \infty$. In `(5.38)`, using the boost ratio `4 e^eta / (1 + e^eta)^2` in `(5.29)` requires boost-cut commutativity of `P_D` at $S$, closed cycle-gluing convergence without presupposing $\mathrm{Tr}(e^{-s}) < \infty$, and saddle remainder bounds in `(5.28a)`.

**B3. Classical saddle marginality and asymptotic consistency relation $x = \sqrt{257/347}$ in Section 5.3.** Marginality `(5.51)` is imposed on the classical Schwarzschild saddle in `(5.66)`. On the asymptotic one-loop saddle, Footnote 23 (`(5.61)`) with `q = 257/302` (`(5.68)`) gives the consistency relation $x^2 = 257/347$ ($x = (1-\epsilon)r_h/\ell(\mathscr{D}) \approx 0.8606$, $\alpha = q/(2(1-q)) = 257/90$, and fixed-mass coefficient `106/45` in `(5.69)`), linking $\ell(\mathscr{D})/r_h$ to $q$ asymptotically.

**B4. One-angular-channel scope and nonanalytic $g^3\log(2g)$ term in `(4.33)–(4.34)`.** Summing all radial modes $k \ge 1$ in one angular channel gives `Li_2(e^{-2i/s})/(2s^2)` with truncation error $\le g^2/(2N)$ ($g = 1/s$), whose small-$g$ expansion contains $i g^3[\log(2g)-1]$, explaining the finite-$N$ cubic Taylor divergence $-i H_N$ while relying on an external `1/(s omega_1)` shift (Footnote 17).

**B5. Inherited Section 5.2 obligations in Appendix E.3.** Checking Lorentzian Axiom 5 (`(E.17)–(E.18)`) and closure `(E.15a)` imports `(5.39c)` and `(5.45)` without independent verification, leaving Appendix E.3 conditional on Sections 5.2 and 5.4.

## C. Notation and presentation notes

| Where | As printed | Note / Should be |
|---|---|---|
| `(4.34)`, p. 34 | $\frac{G_N^3}{3!}\frac{\partial^3}{\partial G_N^3}[\dots]\big|_{G_N=0} = -\frac{i}{s^3}\sum \frac{1}{k}$ | Standard Taylor notation `g^3 A_N'''(0)/3!` (explained as $N\to\infty$ by $i g^3\log(2g)$ in $\frac{g^2}{2}\mathrm{Li}_2(e^{-2ig})$); note the one-angular-channel and external `1/(s omega_1)` scope (`B4`). |
| p. 47–48 vs `(5.61)` | `at fixed \ell(\mathscr{D})/r_h` (p. 48) | Clarify that on the asymptotic one-loop saddle `q = 257/302`, Footnote 23 gives `x^2 = 257/347` ($x \approx 0.8606$), linking `ell(D)/r_h` to `q`. |
| `(D.46c)` / p. 75 | $Q_* \lesssim_\epsilon 1 + [\ell(\mathscr{D})/\varrho_S - (1-\epsilon)]^{1/3}$ | State how ambient curvature and non-spherical cut bounds keep $s Q_*$ controlled as $\varrho_S \to 0$. |
| p. 48 | `(5.59)` $\to$ `(5.62)` $\to$ `(5.65)` | `(5.60)–(5.61)` appear in Footnote 23 and `(5.63)–(5.64)` in Footnote 24; helpful to cross-reference in main text. |
| p. 12, Figs. 7–8 | Clipped TikZ labels `(a) (b) (c)` in PDF | Re-export TikZ figures without hidden clipped text layers so `pypdf`-style extractors do not emit ghost labels. |

## D. Ordered roadmap to discharge open steps

1. Construct the closed densely defined limiting clock/focusing form `(u_bar_*, Q[h])` beyond finite $\mathcal{L}$ and replace Footnote 18's heuristic `(5.16)` with a uniform noncommuting operator bound, proving or imposing Appendix D.3's focusing bound on `(5.2)`.
2. Construct a nontrivial unitary representation for `(4.2d)–(4.2e)` containing the incoming Weyl $C^*$-subalgebra and determine observable dependence on $\omega$ (Footnote 20).
3. Establish boost-cut commutativity with $P_{\mathscr{D}}$ and closed cycle-gluing convergence in `(5.38)` (without presupposing $\mathrm{Tr}(e^{-s}) < \infty$), with saddle remainder control below the boost margin.
4. Supply an independent closed-gluing principle or direct AdS proof for $Z_\beta < \infty$ in `(5.45)`.
5. Separate classical saddle marginality `(5.66)` from operator marginality on $\mathcal{H}_{\mathscr{D}}$ and note the asymptotic saddle relation $x = \sqrt{257/347}$.
6. Derive `(5.71)` from the 4D path integral (with finite samples testable via `complete_for_supplied_connected_preparations`), and specify the full graviton tensor renormalization, Ward/Bianchi conservation, and smearing map $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$ in `(6.13)–(6.16)`.

## How to check this letter

- `py -3.12 8_checks.py` executes 26 scoped Python check suites covering `3_paper.pdf` / `3_paper.md` / `records/source_units.jsonl` custody, SymPy checks of `(2.4c)`, `(3.25f)–(3.27)`, `(4.21a)–(4.21c)`, `(4.33)–(4.34)`, `(5.29)`, `(5.67b)–(5.69)`, and `(5.76)–(5.77b)`, exact `Fraction` counterexamples and `scripts/gram_audit.py` Schur certificates, relational verification of `records/reference_ledger.yaml` against `source_units.jsonl`, receipt-gated `TypedClaim` staleness propagation, and `8_proofs.lean` / Rust DAG checks.
- `py -3.12 7_paper_rewritten_checks.py` runs 32 independent checks for the conditional reconstruction in `7_paper_rewritten.md`.
- `lean 8_proofs.lean` checks 18 bounded finite-carrier theorems under Core Lean 4.33.0 (`#print axioms` standard axioms only).

With respect for a rich and detailed construction that states its equations explicitly enough to check,

[reviewers]
