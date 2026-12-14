# Null-cone notes: author letter and conditional reconstruction

This file joins the equation-anchored letter (`A1`-`A5`, `B1`-`B5`, notation, roadmap) with the clean-room reconstruction (`H1`-`H9`, `P1`-`P8`, `P5a`, `X1`-`X4`, `O1`-`O6`). The critical reading is in [`null_cone_reading.md`](null_cone_reading.md). The original paper is [`3_paper.pdf`](../algebraic_quantization_of_gravity_from_the_null_cone/3_paper.pdf).

Symbolic checks for the reconstruction stay at [`7_paper_rewritten_checks.py`](../algebraic_quantization_of_gravity_from_the_null_cone/7_paper_rewritten_checks.py).

---

# Comments on "An algebraic quantization of gravity from the null cone"

**Paper.** Venkatesa Chandrasekaran, *An algebraic quantization of gravity from the null cone*, manuscript dated 23 November 2026; arXiv:2611.34924v1 [hep-th] submitted 25 November 2026 (83 pages; SHA-256 `d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af`).  
**Revised 29 November 2026.**

**From.** [reviewers]

Dear Dr. Chandrasekaran,

Thank you for making the proposal detailed enough to check individual steps against the equations. Our main question is what justifies convergence of the closed AdS sum in (5.44). We also have a question about the support of the limiting clock you construct in Appendix C.2.

## Summary of our reading

The manuscript contains:

1. a classical first-order edge-mode and Raychaudhuri-clock formulation on truncated intersecting null cones (Section 3, Appendices A–B), contrasted with a 2D JT gravity prologue (Section 2);
2. a `C*`/GNS algebraic framework with a fixed-area Fock space and a closed-form $\mathrm{Li}_2$ pair amplitude in one angular channel (Section 4, Appendix C);
3. a cycle-permutation argument for $\dim\mathcal{H}_{\mathscr{D}} < \infty$, an AdS boundary trace argument, a Schwarzschild logarithmic entropy calculation, and a two-boundary pairing argument (Section 5, Appendix D);
4. a coherent-state semiclassical and one-loop backreaction derivation (Section 6) and a Lorentzian-to-Euclidean axiomatic equivalence (Appendix E).

Our main findings are:

- The classical null-cone phase space on its declared invertible-tetrad caustic-free domain (Section 3), JT contrast calculation (Section 2), unimodular metric `(4.21a)–(4.22)`, one-channel `Li_2(e^{-2i/s})/(2s^2)` sum `(4.33)` and its cubic Taylor / `g^3 log(2g)` asymptotics `(4.34)`, Sen `106/45` and `257/302` arithmetic `(5.67c)–(5.69)`, ground-state projector membership $Q_0 \in \mathcal{M}_\partial$ on p. 45 by bounded Borel spectral calculus once a finite-multiplicity ground state exists, and the analytic residue evaluation of `(5.76)` all check out.
- The monotone form limit in (C.11)–(C.14) defines a clock on its support. Establishing unit overlap of the incoming Gaussian with that support as the field regulators are removed would justify (5.19).
- On the disjoint union $\mathrm{AdS} \sqcup \mathscr{D}$, unconditional arbitrary-subset convergence in `(5.44)` has the exact scalar strength of $Z_\beta < \infty$ in `(5.45)` unless an independent closed-gluing convergence principle is supplied.
- Gluing yields the proposed pairing (5.71). Does insertion on the two boundaries exhaust the full norm of every allowed connected preparation? Given that equality, (5.73) follows by Parseval.
- The covariance in Section 6 pairs on-shell tangent modes. We ask how Appendix D.2’s local subtraction extends to a conserved renormalized coincident tensor.

## A. Points that change or block a result

**A1. Which incoming states lie in the support of the limiting clock?**

For $M=\overline{\operatorname{Dom}Q}$, your monotone form construction extends finite-reading projections by zero on $M^\perp$. Hence $\lim_{\ell\to\infty}\|P_\ell\Omega_{\mathscr A}\|^2=\|P_M\Omega_{\mathscr A}\|^2$. Positive overlap gives a nonzero projection at some finite reading. Unit overlap gives (5.19). Even if a uniform positive mode floor were established, the angular count $(L+1)^2 - 4$ would concern an expectation value and could not settle support by itself.

Can the finite-mode Wigner estimate in (C.15a)–(C.16d) be extended to the noncommuting operators of Footnote 18 with sufficient control as the angular and radial regulators are removed?

**A2. What spectral conclusion follows from Appendix D.3’s independent focusing check?**

Equations (D.38)–(D.46c) give a one-loop occupation bound. Equations (D.50)–(D.55) also bound the integrated classical shear variation and radiative symplectic area on a shrinking patch with fixed corner data. A quantum bound on spectral rank would require a further step. The cycle-gluing proof in Section 5.2 proceeds separately.

Our matrix examples use two chosen projections and say nothing about the actual gravitational commutator. Conversely, to force infinite rank by the spectral Markov inequality one would need arbitrarily large orthonormal families in the actual clock form domain, all below the same expectation bound $E<\Lambda$. We have no such family.

**A3. Unconditional subset convergence on disjoint $\mathrm{AdS} \sqcup \mathscr{D}$ in `(5.44)–(5.45)` already has trace-class strength.**

On the disjoint union of the AdS thermal cylinder and $\mathscr{D}$, let $c_a = v_a[\mathbf{1}_I(\mathscr{A}_a) - p]$ with $\sum_a v_a = 1$ and $p = \sum_{a\in I} v_a \in (0, 1)$. Exact algebra gives $\sum_a c_a = 0$, $\sum_a |c_a| = 2p(1-p)$, and $\sum_{i,a}|w_i c_a| = 2p(1-p) Z_\beta$ (for $v=(1/2,1/2)$, $p=1/2$, $w_i=1$, paired rows sum to $0$ while negative-only subsets sum to $-N/4$). By the standard scalar equivalence between unconditional convergence over arbitrary finite subsets $F$ and absolute summability, asserting unconditional subset convergence in `(5.44)` presupposes $2p(1-p)Z_\beta < \infty$ unless an independently justified closed-gluing convergence principle supplies it. (Once `(5.45)` provides a finite-multiplicity ground state, $Q_0 \in \mathcal{M}_\partial$ on p. 45 follows directly by spectral calculus.)

*Repair.* Supply an independent closed-gluing convergence principle for `(5.44)`, or state $Z_\beta < \infty$ in `(5.45)` as an explicit AdS boundary hypothesis.

**A4. Does the gluing in (5.71) preserve every connected norm?**

Gluing each filling to a reflected filling yields the pairing in (5.71) by summing over the two boundary bases. If the overlap map is an isometry on the whole connected sector, (5.73) follows by Parseval. On a finite sample, a Schur residual measures only what lies outside the chosen product span. An incomplete product sample can give a positive residual even in a factorized Hilbert space.

What ensures that every allowed connected filling has its entire norm accounted for by the product-boundary overlaps?

**A5. How is the coincident graviton tensor renormalized?**

The tangents in (6.6)–(6.12) come from families of solutions and are on shell. Changing their covariance pairs those modes. Appendix D.2, p. 71, explicitly subtracts the local vacuum singularity before taking coincidence.

Could you specify the full prescription for (6.13), including the finite local terms and the Ward/Bianchi identity after subtraction, or give the corresponding construction on the reduced phase space?

## B. Points that limit scope

**B1. Gravitational algebra and GNS representation.** Given the incoming embedding, (4.16)–(4.18) choose a pure extension and construct its irreducible GNS representation. Can the scalar-field construction on fixed Minkowski spacetime be extended to the declared gravitational deformations with a nonzero quotient and a faithful embedding? Which continuity and domain properties hold for the later operators? Footnote 20 separately leaves equivalence across extensions open.

**B2. Bounded-area trace and relative boosts.** For a rank-$N$ projection $P$ on the sector $0\le s\le s_*I$, one has $Ne^{-s_*}\le\operatorname{Tr}(Pe^{-s}P)\le N$. Thus a finite closed trace here is equivalent to finite dimension. Fixed-vector Cauchy–Schwarz holds even for the identity on $\ell^2$, whose trace diverges. In using the boost ratio `4 e^eta / (1 + e^eta)^2` in (5.38), how are the projected boundary data identified across the boosted cut, and how are closed convergence and the saddle remainder controlled?

**B3. Marginal saddle and fixed ratio.** Footnote 23 gives $x^2=257/347$ ($x\approx 0.8606$) for $q=257/302$. Holding the ratio fixed along this scaling family is consistent. The exponent $\alpha=257/90$ gives the fixed-mass coefficient $106/45$. Equation (5.67c) concerns a one-loop logarithmic determinant ratio with smooth bulk and cap terms cancelling. How are boundary terms and configurations outside the marginal saddle controlled in the projected ensemble?

**B4. One-angular-channel scope and nonanalytic $g^3\log(2g)$ term in `(4.33)–(4.34)`.** Summing all radial modes $k \ge 1$ in one angular channel gives `Li_2(e^{-2i/s})/(2s^2)` with truncation error $\le g^2/(2N)$ ($g = 1/s$), whose small-$g$ expansion contains $i g^3[\log(2g)-1]$, explaining the finite-$N$ cubic Taylor divergence $-i H_N$ while relying on an external `1/(s omega_1)` shift (Footnote 17).

**B5. Appendix E.3.** The application of Axiom 5 uses the earlier finite-dimension and AdS trace results together with the closure identification (E.15a). Resolving the earlier gluing questions would clarify the scope of this application.

## C. Notation and presentation notes

| Where | As printed | Note / Should be |
|---|---|---|
| `(4.34)`, p. 34 | $\frac{G_N^3}{3!}\frac{\partial^3}{\partial G_N^3}[\dots]\big|_{G_N=0} = -\frac{i}{s^3}\sum \frac{1}{k}$ | Standard Taylor notation `g^3 A_N'''(0)/3!` (explained as $N\to\infty$ by $i g^3\log(2g)$ in $\frac{g^2}{2}\mathrm{Li}_2(e^{-2ig})$); note the one-angular-channel and external `1/(s omega_1)` scope (`B4`). |
| p. 47–48 vs `(5.61)` | `at fixed \ell(\mathscr{D})/r_h` (p. 48) | Clarify that on the asymptotic one-loop saddle `q = 257/302`, Footnote 23 gives `x^2 = 257/347` ($x \approx 0.8606$), linking `ell(D)/r_h` to `q`. |
| `(D.46c)` / p. 75 | $Q_* \lesssim_\epsilon 1 + [\ell(\mathscr{D})/\varrho_S - (1-\epsilon)]^{1/3}$ | State how ambient curvature and non-spherical cut bounds keep $s Q_*$ controlled as $\varrho_S \to 0$. |
| p. 48 | `(5.59)` $\to$ `(5.62)` $\to$ `(5.65)` | `(5.60)–(5.61)` appear in Footnote 23 and `(5.63)–(5.64)` in Footnote 24; helpful to cross-reference in main text. |
| p. 12, Figs. 7–8 | Clipped TikZ labels `(a) (b) (c)` in PDF | Re-export TikZ figures without hidden clipped text layers so `pypdf`-style extractors do not emit ghost labels. |

## D. Ordered roadmap to discharge open steps

1. Identify an estimate for the Gaussian’s support in Appendix C under removal of the field regulators. State separately what Appendix D.3 implies for quantum occupation.
2. Justify the gravitational algebra, incoming embedding and regularity needed in the chosen GNS representation.
3. Specify the matching of projected boundary data under a relative boost and establish convergence and the saddle margin for (5.38).
4. Supply an independent closed-gluing principle or direct AdS proof for $Z_\beta < \infty$ in `(5.45)`.
5. Separate classical saddle marginality `(5.66)` from operator marginality on $\mathcal{H}_{\mathscr{D}}$ and note the asymptotic saddle relation $x = \sqrt{257/347}$.
6. Check whether the double boundary insertion in (5.71) preserves the full connected norm. Give the renormalized coincident tensor and its conservation identity for (6.13).

## How to check this letter

- `py -3.12 8_checks.py` executes 27 scoped Python check suites covering `3_paper.pdf` / `3_paper.md` / `records/source_units.jsonl` custody, SymPy checks of `(2.4c)`, `(3.25f)–(3.27)`, `(4.21a)–(4.21c)`, `(4.33)–(4.34)`, `(5.29)`, `(5.67b)–(5.69)`, and `(5.76)–(5.77b)`, exact `Fraction` counterexamples and `scripts/gram_audit.py` Schur certificates, relational verification of `records/reference_ledger.yaml` against `source_units.jsonl`, receipt-gated `TypedClaim` staleness propagation, and `8_proofs.lean` / Rust DAG checks.
- `py -3.12 7_paper_rewritten_checks.py` runs 32 independent checks for the conditional reconstruction in `7_paper_rewritten.md`.
- `lean 8_proofs.lean` checks 18 bounded finite-carrier theorems under Core Lean 4.33.0 (`#print axioms` standard axioms only).

With respect for a rich and detailed construction that states its equations explicitly enough to check,

[reviewers]

---

# Null-Cone Classical Kinematics and Conditional Algebraic Subregions: Clean-Room Reconstruction

This document rebuilds the surviving mathematical core of Chandrasekaran (2026) under explicit hypotheses (`H1`–`H9`), separates what follows into numbered propositions (`P1`–`P8`, including the bounded-area trace equivalence `P5a`) and bounded obstruction propositions (`X1`–`X4`), and records the remaining unpaid obligations (`O1`–`O6`). All symbolic, analytic, and rational checks are replayed by `7_paper_rewritten_checks.py`.

---

## Conventions

- Spacetime signature is $(-,+,+,+)$; $G_N$ and $\hbar$ are retained explicitly; $\ell_P = \sqrt{G_N\hbar}$.
- $S$ denotes the smooth two-sphere intersection corner of incoming ($\mathscr{H}_p$) and outgoing ($\mathscr{H}_q$) null cones truncated at spacelike caps $\Sigma_0, \Sigma_1$.
- $v = \varrho/\varrho_S(y) \in [\epsilon, 1]$ is the normalized area-radius coordinate along expanding null generators ($\partial_u\varrho > 0$, $0 < \epsilon < 1$).

---

## Hypotheses

- **H1 (Plebański invertible branch — scope choice):** On a cobordism $\mathscr{M}: \Sigma_0 \to \Sigma_1$, $B^{\mu\nu} = \frac{1}{2}\epsilon^{\mu\nu}{}_{\rho\sigma} e^\rho \curlywedge e^\sigma$ with invertible tetrad $e^\mu{}_a$ and $\epsilon^{\mu\nu\rho\sigma}\Phi_{\mu\nu\rho\sigma} = 4\Lambda$.
- **H2 (Regular caustic-free null cones — scope choice):** $(e, \mathfrak{e}_\Sigma) \in \mathscr{B}_\epsilon$ with $\partial_u\varrho > 0$ on $[\epsilon, 1]$ and smooth conformal metric $\bar{q}_{AB}(v, y)$ ($\det\bar{q} = \det\epsilon_0$).
- **H3 (JT prologue setup):** $\mathrm{AdS}_2$ metric $ds^2 = L_{\mathrm{AdS}}^2 \sec^2\sigma(-d\tau^2 + d\sigma^2)$ with $\lambda_c = \epsilon w/2$ and massless scalar $\varphi$.
- **H4 (Fixed-area Gaussian Fock space):** At fixed $\mathscr{A} > 0$, countable canonical pairs $(q_j, p_j)$ carry Gaussian reference state $|\Omega_{\mathscr{A}}\rangle$ of `(4.7)` on $\mathcal{K}_{\mathscr{A}} \simeq \bigoplus_{m\ge 0} \mathrm{Sym}^m \ell^2(\mathbb{N})$.
- **H5 (Gravitational algebra).** The quotient by the kernel of the supremum seminorm for (4.2d)–(4.2e) is nonzero and faithfully contains the incoming Weyl algebra. Choose a pure extension as in (4.16). State the regularity needed for each subsequent generator in this representation.
- **H6 (Gaussian support).** At positive fixed area, (C.11)–(C.14) construct the limiting clock on $M=\overline{\operatorname{Dom}Q}$. Assume that the Gaussian lies in $M$ after removing the angular and radial regulators for (5.19). For existence of a nonzero projected Gaussian at some finite reading, positive overlap with $M$ suffices.
- **H7 (Closed cycles and boosted cuts).** Under a relative boost, the projected boundary data and corner terms give compatible gluings at $S$. The closed cycle and uncut amplitudes converge and obey (5.36)–(5.38) for the test families used there. The saddle remainder stays below the boost margin (D.36). Finite thermal trace is a conclusion of this route.
- **H8 (Schwarzschild saddle).** The marginal Schwarzschild saddle controls the clock-projected trace to logarithmic order in the specified ensemble. Smooth bulk and cap terms cancel in the one-loop determinant ratio, leaving the corner contribution.
- **H9 (Single-boundary norm & product-completeness identification):** Connected two-boundary preparations lie in the closure of the product-boundary sector and satisfy $\langle\mathscr{M}_1|\mathscr{M}_2\rangle = \mathrm{Tr}_{\mathcal{H}_\Sigma}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$ in `(5.71)`.

---

## Surviving Propositions and Theorems

- **Proposition P1 (JT clock & orthogonal fixed-dilaton states, under H3):** The affine clock $u_*(w)$ of `(2.4c)` is strictly increasing in $w$, vanishes at $\epsilon = 1$, and approaches $L_{\mathrm{AdS}}\sinh(w/(2L_{\mathrm{AdS}}))$ as $\epsilon \to 0$. The homogeneous mode $\Delta\Phi = c\sin\tau/\cos\sigma$ solves `(2.8)` while vanishing at both corners, leaving $p_{u_*}$ unbounded and producing infinitely many orthogonal states $\Psi_n$ `(2.14a)` distinguished by $\mathcal{Q}(u_* p_{u_*})$ in `(2.15)`.
- **Proposition P2 (4D Raychaudhuri clock & unimodular DeWitt metric, under H1–H2):** On $\mathscr{B}_\epsilon$, $\partial_u\varrho = p_{\epsilon,y} e^{-\Xi_y(v)}$ solves `(3.25f)`, the clock $u_*(y) = \varrho_S(y)\int_\epsilon^1 e^{\Xi_y(v)} dv$ is invariant under positive affine rescaling, and `(4.21a)` has $\det\bar{q} = 1$ with DeWitt metric `diag(1, exp(2 z^1))`.
- **Proposition P3 (Incoming $C^*$-subalgebra, weak closure, & GNS irreducibility, under H4–H5):** On $\mathcal{K}_{\mathscr{A}}$, the Weyl $C^*$-subalgebra $\mathcal{A}_{\mathscr{A}}$ has weak/von Neumann closure $\mathcal{A}_{\mathscr{A}}'' = \mathcal{B}(\mathcal{K}_{\mathscr{A}})$, and a pure extension $\omega$ on $\mathcal{A}$ yields an irreducible representation $\pi_\omega(\mathcal{A})'' = \mathcal{B}(\mathcal{H}_\omega)$ with unitary cap evolution `(4.18)` and one-cut Cauchy–Schwarz bound `(4.30)` on constructed vectors/unitaries (which does not by itself establish closed trace finiteness). Moreover, on any boundary von Neumann algebra $\mathcal{M}_\partial$ defined to contain bounded Borel functions of a self-adjoint Hamiltonian $\hat{H}$ (p. 45), once a finite-multiplicity ground state exists, its spectral projection $Q_0 = \mathbf{1}_{\{E_0\}}(\hat{H})$ lies in $\mathcal{M}_\partial$ by spectral calculus without extra assumptions.
- **Proposition P4 (One-angular-channel $\mathrm{Li}_2$ amplitude & nonanalytic $g^3\log g$ term, under H4):** In a single fixed angular harmonic summing all radial modes $k \ge 1$ with $(\Delta q_k)^2 = 1/(2sk)$, $g = 1/s > 0$, and prescribed phase shift $e^{-i k g}$, $A(g) = \frac{g^2}{2}\sum_{k=1}^\infty \frac{e^{-2ikg}}{k^2} = \frac{g^2}{2}\mathrm{Li}_2(e^{-2ig})$ satisfies $|A(g) - A_N(g)| \le \frac{g^2}{2N}$, has finite-$N$ cubic Taylor coefficient $-i H_N$ in `(4.34)`, and obeys the small-$g$ expansion $A(g) = \frac{\pi^2 g^2}{12} - \frac{\pi g^3}{2} + i g^3[\log(2g) - 1] + O(g^4)$ whose nonanalytic $g^3\log g$ term explains why termwise cubic Taylor coefficients diverge logarithmically.
- **Lemma P5a (Bounded-area trace and rank).** On $0\le s\le s_*I$ with $C_{\mathscr D}^\dagger C_{\mathscr D}=e^{-s}$, every projection $P$ of rank $N$ satisfies $Ne^{-s_*}\le\operatorname{Tr}(Pe^{-s}P)\le N$. Taking the supremum over finite-rank compressions shows that the trace is finite exactly when the sector is finite-dimensional.
- **Proposition P5 (Conditional clock-area bound & cycle-permutation finite dimension, under H4–H7):** On any space where $P_{\mathscr{D}}$ satisfies H6, $(1-\epsilon)^2 \widehat{\mathscr{A}} \le 4\pi \widehat{\bar{u}}_*^2 \le 4\pi \ell(\mathscr{D})^2$; if H7 holds (closed cycle-gluing convergence, compatibility of the projected data under relative boosts, and saddle dominance without presupposing $\mathrm{Tr}(e^{-s}) < \infty$), then the cycle-permutation bound `(D.25)` + boost ratio $\frac{4e^\eta}{(1+e^\eta)^2} = 1 - \tanh^2(\eta/2)$ exclude arbitrary-size orthonormal families in $\mathcal{H}_{\mathscr{D}}$, yielding $\dim\mathcal{H}_{\mathscr{D}} < \infty$ (and hence $\mathrm{Tr}(e^{-s}) < \infty$ by Lemma P5a).
- **Theorem T6 (Conditional Schwarzschild entropy log coefficient, under H5–H8):** On the $R_{ab}=0$ Schwarzschild saddle with $\Theta_{(\ell)}|_S = 0$ and $\int_S R[q]\,dA = 8\pi$, `(5.67c)` gives $\frac{106}{45}\log s_b$, the measure `(5.66)` gives $\alpha = \frac{257}{90}$ and $q = \frac{257}{302}$, Footnote 23 yields the asymptotic one-loop consistency relation $x^2 = \frac{257}{347}$, and fixed-mass conversion yields $\frac{q}{2(1-q)} - \frac{1}{2} = \frac{106}{45}$.
- **Proposition P7 (Analytic residue two-sided horizon correlator):** Contour residue summation at $z_n = i n$ ($n \ge 1$) establishes $\int_0^\infty \frac{x\cos(ax)}{\sinh(\pi x)}\,dx = \frac{1}{4\cosh^2(a/2)}$ for all $a \in \mathbb{R}$; substituting $a = \log(u_L/u_R)$ ($u_L, u_R > 0$) under linearized quadrupole pairing `(5.75)` gives $-\frac{c_\perp}{(u_L+u_R)^2}$ in `(5.76)`, and Wick's pairings in the stated Gaussian state give the factor $2$ in $\frac{2c_\perp^2}{(u_L+u_R)^4}$ (`(5.77b)`).
- **Proposition P8 (Conditional Lorentzian–Euclidean equivalence):** Any cobordism amplitude $\zeta_L$ satisfying Axioms 1–5 `(E.1)–(E.5)` (including finite compact-energy traces) intertwines isometrically with the Euclidean axioms of `[36]`.

---

## Obstruction Propositions (Where Unconditional Claims Require Extra Premises)

- **X1 (Gaussian support).** The zero extension of the clock projections gives $\lim_{\ell\to\infty}\|P_\ell\Omega_{\mathscr A}\|^2=\|P_M\Omega_{\mathscr A}\|^2$. A divergent mean is compatible with unit overlap. The remaining issue is the state estimate in Footnote 18 when field cutoffs are removed. Pointwise regulator decay can be nonuniform, as in $f_N(L)=N/(L+N)$.
- **X2 (Independent focusing check).** Appendix D.3 bounds one-loop occupations and controls classical angular concentration for radiative deformations at fixed corner data in (D.50)–(D.55). To force infinite rank for the actual clock $T$ from $\operatorname{rank}\mathbf1_{[0,\Lambda)}(T)\ge m(1-E/\Lambda)$, construct arbitrarily large orthonormal form-domain families with expectations bounded by the same $E<\Lambda$. This construction is open. The two chosen matrix projections illustrate possible noncommutation. The cycle argument P5 has its own hypotheses.
- **Obstruction X3 (Exact $2p(1-p)Z_\beta$ strength of disjoint-union subset convergence):** For $c_a = v_a(\mathbf{1}_I(\mathscr{A}_a) - p)$ with $p = \sum_{a\in I} v_a \in (0, 1)$, $\sum_a c_a = 0$ and $\sum_a |c_a| = 2p(1-p)$, so $\sum_{i,a}|w_i c_a| = 2p(1-p)\sum_i w_i = 2p(1-p)Z_\beta$. Row cancellation ($(+1/4,-1/4) \mapsto 0$ vs negative subset $-N/4$) and one-cut Cauchy–Schwarz do not establish unconditional arbitrary-subset convergence in `(5.44)`, which has exact $Z_\beta < \infty$ strength unless an independent closed-gluing principle is supplied.
- **X4 (Gram residual and coincidence limit).** For supplied finite Gram data the Schur residual $G_{CC}-G_{CP}G_{PP}^+G_{PC}$ measures the part of the connected sample outside the product sample. Equation (5.71) identifies the glued norm with the sum over product overlaps. Parseval applies if that identification holds for every allowed filling. In Section 6, the covariance pairs on-shell modes. The remaining input for (6.13) is a renormalization of the coincident graviton tensor with specified finite terms and Ward/Bianchi conservation.

---

## Open Problems (`O1`–`O6`)

- **O1.** Establish the gravitational quotient, incoming embedding, analytic domains and compatibility across covers. Track any observable dependence on the choice of extension.
- **O2.** Control the Gaussian overlap in H6 under field regulator removal, replacing the heuristic noncommuting estimate in Footnote 18.
- **O3.** Establish compatible gluing of projected boundary data and closed cycle convergence under H7. Independently, determine the spectral consequences of Appendix D.3.
- **O4:** Prove $Z_\beta < \infty$ from AdS boundary/bulk dynamics (or an explicit closed-gluing axiom) rather than from row cancellation on $\mathscr{D} \sqcup \mathrm{AdS}$ (which also discharges the ground-state existence input to `P3` / Section 5.2 p. 45).
- **O5.** Establish that the double boundary insertion in (5.71) is isometric for all allowed connected preparations.
- **O6.** Give the renormalized coincident graviton tensor, or its reduced-phase-space equivalent, and verify the finite local terms against the Ward/Bianchi identity.

---

## Assumption Ledger

| Supplied in paper / setup | Required, repaired, or open |
|---|---|
| Invertible tetrad `(3.4)` and smooth $\mathscr{B}_\epsilon$ `(3.18)` (scope choices) | Compatible refinement/transport maps or cover-independent quantum measure beyond caustic-free covers |
| Incoming Weyl algebra, pure extension and GNS construction | Applicability of the gravitational quotient, faithful incoming embedding and regularity of the later operators |
| Monotone form limit on $M$ in (C.13), finite-mode Wigner calculation | Gaussian overlap with $M$ after angular and radial regulator removal |
| Independent focusing check and nonlinear classical concentration bounds in Appendix D.3 | Spectral consequences for the actual clock |
| Bounded-area relation $C_{\mathscr{D}}^\dagger C_{\mathscr{D}} = e^{-s}$, $0 \le s \le s_* I$ `(5.21d)`, `(5.23b)` | Closed cycle-gluing convergence in `(5.38)` without assuming $\mathrm{Tr}(e^{-s}) < \infty$ (already equivalent to $\dim\mathcal{H}_{\mathscr{D}} < \infty$) |
| Marginal Schwarzschild saddle in (5.66) and consistent limiting ratio in Footnote 23 | Control of the ensemble, boundary terms and other saddles |
| Gluing argument for (5.71) and local subtraction in Appendix D.2 | Full norms for all connected preparations and a conserved renormalized coincident tensor |
