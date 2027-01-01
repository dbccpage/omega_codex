# Algebraic Quantization of Gravity from the Null Cone

### A critical reconstruction of Chandrasekaran (2026), with finite exact checks and a Lean 4 audit

**Omega Codex — ANA-200-SR-GR.** Final paper of the `atlas/ANA-200-SR-GR/docs/` bundle.
This paper replaces, and is built from, the eleven source files formerly in that folder
(`1_README.md`, `2_dag.json`, `3_paper.md`, `4_replies.md`, `5_dissection.md`,
`6_review_for_the_authors.md`, `7_paper_rewritten.md`, `8_proofs.lean`,
`papers_and_derivations.md`, `partial_observables.pdf`, `regge_walk.md`), each read in full
before consolidation. Source pin: commit `f0b5b05444c10b1b1376d420e3891500c037db6f`;
consolidation base: `main` at `fa749ab4d979684bffdb57c242b69ff0c4af66ca`, which differs from
the pin in this folder only by 427 lines appended to `papers_and_derivations.md`
(the bulk of its final Multi-Lens Review, §8 below). Nothing in those 427 lines is lost by
this consolidation: §8 carries their content and fences.

**Subject paper.** Venkatesa Chandrasekaran, *An algebraic quantization of gravity from the
null cone*, manuscript dated 23 November 2026, arXiv:2611.34924v1 [hep-th], 83 pages,
SHA-256 `d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af` [1].

---

## Abstract

Chandrasekaran proposes a background-independent quantization of vacuum general relativity
in four Lorentzian dimensions: solve the gravitational constraints on the intersecting
null cones of a causal diamond in first-order (Plebański) gravity, quantize the reduced
phase space, define the observable algebra from deformations of the reduced action, and
represent it on a Hilbert space built from Gaussian states, in which the algebra generates
a type I factor. The headline consequences are a finite-dimensional Hilbert space
$\mathcal{H}_{\mathscr{D}}$ for a macroscopic diamond of bounded size, a discrete area
spectrum, the Bekenstein–Hawking entropy with Sen's one-loop logarithmic coefficient
$106/45$ for Schwarzschild, and the semiclassical Einstein equations at one loop.

This paper is the final form of a complete review of that manuscript. We dissect the
argument back to front, decompose it into 27 atomic claims with explicit dependencies and
defeaters, replay every checkable calculation exactly (rational arithmetic, symbolic
residues, and a core-only Lean 4 file of 60 theorems, 18 of them headline results with a
printed axiom audit), and rebuild the surviving content as a clean-room conditional
reconstruction under nine explicit hypotheses H1–H9.

The verdict is two-sided. The exact calculations survive: the classical null-cone
kinematics and the Raychaudhuri clock (3.27); the one-angular-channel dilogarithm pair
amplitude $\mathrm{Li}_2(e^{-2i/s})/(2s^2)$ with tail bound $g^2/(2N)$; the entropy chain
$q = 257/302$, $x^2 = 257/347$, $\alpha = 257/90$, and the fixed-mass coefficient $106/45$;
and the analytic horizon correlator $-c_\perp/(u_L+u_R)^2$. The headline nonperturbative
claims do **not** survive as proved. Finite dimensionality rests on the unproved support of
the limiting clock (5.19) and on closed cycle-gluing joints; the closed AdS sum's
unconditional convergence in (5.44) has exactly the strength of the conclusion it is used
to reach, $\sum_{i,a}|w_i c_a| = 2p(1-p)Z_\beta$; marginality is a classical saddle
condition, not an operator projector on $\mathcal{H}_{\mathscr{D}}$; and the two-boundary
identity (5.73) requires an isometry on all connected fillings that a finite Gram sample
cannot supply. Every one of these gaps is stated as a numbered obstruction (X1–X4) and an
open obligation (O1–O6), and the reconstruction proves the headline results exactly to the
extent the hypotheses are granted: finite dimension as Proposition P5 under H4–H7, the
entropy coefficient as Theorem T6 under H5–H8. Eight earlier review claims of our own that
failed audit (W1–W8) are preserved as withdrawn, with the computations that caught them.
All claims of this paper are collected, after the references, in the Claims section at the
bottom of this file.

---

## 1. Introduction

### 1.1 What the source paper attempts

The manuscript [1] is, to our knowledge, the first attempt to quantize vacuum gravity
algebraically starting from characteristic (null) data rather than from a spacelike
Cauchy surface or a Euclidean path integral. Its emblem is the pair amplitude of §4.4 of
[1]: summed over all radial modes before expanding in $G_N$, the amplitude is the finite
closed form $\mathrm{Li}_2(e^{-2i/s})/(2s^2)$; expanded first, its cubic Taylor coefficient
diverges like $-iH_N$. "Sum first, expand later" is the paper's methodological claim, and
its finite-dimensionality claim for $\mathcal{H}_{\mathscr{D}}$ is the physical one: if a
macroscopic causal diamond of bounded size carries only finitely many states, the area
spectrum is discrete and black hole entropy is a state count, not an analogy.

Both claims deserve exact scrutiny, because both are easy to overstate. A finite closed
form in one angular channel is not a finite trace. A cycle argument whose convergence is
assumed at the strength of its conclusion is not a proof of finite dimension. This review
was organized to keep those distinctions mechanical rather than rhetorical.

### 1.2 Method and evidence classes

The review proceeded in six goals (G1–G6 of the source DAG): dissection of the manuscript
back to front; an equation-anchored letter to the author; a clean-room conditional
reconstruction; public summary posts; deterministic replay plus Lean formalization; and
custody of the source, its records, and its claim graph. Throughout, evidence is classed,
never blended:

- **Kernel-checked.** A statement proved in core Lean 4 with a printed axiom audit
  (no `sorryAx`; standard axioms only, itemized where they occur).
- **Exact finite check.** A rational, symbolic, or residue computation replayed exactly
  (Python `Fraction`/SymPy, or the exact Gram/Schur auditor), on the stated finite terms.
- **Source reading.** A judgment about what the manuscript's text does or does not
  establish, anchored to page and equation. Readings are defeasible by the cited text.
- **Supplied / reported.** A value or count taken from a companion artifact (a check suite
  or receipt) and labelled as such; checking arithmetic around a supplied value does not
  promote it.

A compound claim inherits the weakest class of its parts. Support for a claim is minted
only from an execution receipt, never from the shape of a record: an inventory generated
without a receipt emits zero supported reviews (claim C17), and that rule is applied to
this paper's own claims as well.

### 1.3 Verdict map

| Source claim | Status after review | Where |
|---|---|---|
| Classical null-cone phase space, Raychaudhuri clock (3.27) | **Established** on its declared domain (invertible tetrad, caustic-free cones) | §2, P2, C3 |
| JT prologue: bounded diamond, infinitely many orthogonal states, type I$_\infty$ | **Established** — a genuine counter-model to purely geometric clock bounds | §2, P1, C2 |
| Incoming $C^*$-algebra, GNS irreducibility, type I factor | **Conditional** on the gravitational quotient and faithful incoming embedding (H5) | §2, P3, C5 |
| $\mathrm{Li}_2$ pair amplitude, one angular channel | **Established**, with the external $1/(s\omega_1)$ shift (fn. 17) priced in | §2, P4, C6 |
| Nonzero states in the diamond, (5.19) | **Open** — Gaussian support on the limiting clock's domain unproved (X1) | §5, C7b |
| $\dim \mathcal{H}_{\mathscr{D}} < \infty$ | **Conditional** — proved as P5 under H4–H7; unconditional proof absent | §4–§5, C8 |
| Closed AdS trace, $Z_\beta < \infty$ from (5.44) | **Not established** — the inference has exact $2p(1-p)Z_\beta$ strength (X3) | §5, C9 |
| Ground-state projector $Q_0 \in \mathcal{M}_\partial$ | **Established given** a finite-multiplicity ground state (spectral calculus) | P3, C10 |
| Schwarzschild log coefficient $106/45$ | **Established for the corner contribution** (T6 under H5–H8); full-trace extension open | §4, C11, C11a |
| Horizon correlator (5.76)–(5.77b) | **Established** analytically (residue sum; quadrature cross-check) | P7, C12a |
| Two-boundary pairing (5.71) ⇒ (5.73) | **Conditional** on H9 (isometry on all connected fillings); finite Gram tests cannot decide it (X4) | §5, C12 |
| Semiclassical equations + one-loop backreaction | **Established at the level of** the second-variation identity; the renormalized coincident tensor for (6.13) is **open** (X4) | C13, C13a |
| Lorentzian ⇔ Euclidean axioms (App. E.2) | **Established as a conditional theorem**; its E.3 application inherits the open trace/closure inputs | P8, C14 |

---

## 2. The source construction

This section summarizes [1] faithfully, in its own order and notation, before any
criticism. Equation numbers are the manuscript's. The manuscript contains no theorem
environments; every result is a prose claim keyed to a numbered equation, which is one
reason a claim-level audit was necessary.

**JT prologue (§2 of [1]).** In two-dimensional JT gravity with a massless scalar, the
regularized affine clock reading is
$u_*(w) = L_{\mathrm{AdS}}\big(\sinh\frac{w}{2L_{\mathrm{AdS}}} - \sinh\frac{\lambda_c}{L_{\mathrm{AdS}}}\big)/\cosh\frac{\lambda_c}{L_{\mathrm{AdS}}}$
(2.4c), strictly increasing in the geodesic width $w$. The homogeneous dilaton mode
$\Delta\Phi = c\sin\tau/\cos\sigma$ (2.9b) vanishes at both corners and leaves $p_{u_*}$
unbounded, producing infinitely many orthogonal states
$\Psi_n(u_*) = h(u_*)e^{2\pi i n F(u_*)}|\xi\rangle$ (2.14a) with identical clock
probabilities, distinguished only by the Weyl-ordered dilation expectation (2.15). The
trace weight satisfies $\mathrm{Tr}_{\mathcal{H}_{\mathscr{D}}} W \ge N e^{-2\pi(K_L+K_R)/\hbar}$
for arbitrary $N$ (2.17), so $\mathrm{Tr}\,W = \infty$: in 2D the bounded-diamond algebra
is type I$_\infty$ and finiteness fails. The 4D argument must therefore use something 2D
lacks — shear.

**Reduced phase space (§3 of [1]).** The diamond $\mathscr{D}$ is bounded by two
intersecting null cones $\mathscr{H}_p, \mathscr{H}_q$ meeting at a spacelike corner $S$,
with tips truncated by spacelike caps $\Sigma_0, \Sigma_1$. Gravity is taken in
first-order Plebański form,
$I[B,\omega,\Phi] = \frac{1}{16\pi G_N}\int_M \big(B_{\mu\nu}\wedge F^{\mu\nu} - \tfrac12\Phi_{\mu\nu\rho\sigma}B^{\mu\nu}\wedge B^{\rho\sigma}\big) + I_{\partial M}$
(3.2), with simplicity solved on the invertible branch by
$B_{\mu\nu} = \tfrac12\epsilon_{\mu\nu}{}^{\rho\sigma}e_\rho\wedge e_\sigma$ (3.4).
On the declared domain $\mathscr{B}_\epsilon$ of smooth caustic-free truncated cones
(3.18), the null constraints are solved by characteristic data — the conformal metric
$\bar q_{AB}$ on cuts and the area element at the corner — with edge modes (embeddings and
local Lorentz frames) retained as phase-space variables. The Raychaudhuri system
(3.25a–f) integrates to $\partial_u\varrho = p_{\epsilon,y}e^{-\Xi_y(v)}$ with
$\Xi_y(v) = \frac18\int_\epsilon^v s\,(\partial_s\bar q)_{AB}(\partial_s\bar q)^{AB}\,ds \ge 0$,
and the **gravitational clock** is the normalization-independent affine reading

$$u_*(y) = \varrho_S(y)\int_\epsilon^1 e^{\Xi_y(v)}\,dv \qquad (3.27)$$

needed to reach a given corner area element. Shear increases the clock reading at fixed
area: this is the 4D ingredient the JT model lacks. The corner boost charge aspect is
$K(y) = \varrho_S(y)^2/(8\pi G_N)$, with total $K = A/(8\pi G_N)$ (3.43); only the
*relative* boost $\gamma = \Gamma_R - \Gamma_L$ at $S$ is physical, the simultaneous
shift being gauge (3.63)–(3.64).

**Quantization (§4 of [1]).** Reduced Poisson brackets are promoted to commutators
(Weyl ordering), and the observable algebra is defined abstractly, in
Buchholz–Fredenhagen style, from deformations of the reduced action and their relative
$S$-matrices. A Gaussian state on the area-preserving incoming subalgebra is extended
purely to the full algebra (4.16); its GNS representation (4.17)–(4.18) is irreducible
with $\pi_\omega(\mathcal{A})'' = \mathcal{B}(\mathcal{H}_\omega)$, a type I factor.
Composition over intermediate caps yields a Lorentzian path integral whose state sums
converge absolutely — for the states and unitaries actually constructed, by the one-cut
Cauchy–Schwarz bound (4.30). The unimodular parametrization (4.21a) has
$\det\bar q = 1$ identically and induces the DeWitt metric
$\mathrm{diag}(1, e^{2z^1})$ (4.21b–c). In one angular channel, summing all radial modes
$k \ge 1$ with $(\Delta q_k)^2 = 1/(2sk)$ and $g = 1/s$,

$$A(g) = \frac{g^2}{2}\sum_{k=1}^{\infty}\frac{e^{-2ikg}}{k^2} = \frac{g^2}{2}\,\mathrm{Li}_2\!\big(e^{-2ig}\big), \qquad
A(g) = \frac{\pi^2 g^2}{12} - \frac{\pi g^3}{2} + i g^3\big[\log(2g) - 1\big] + O(g^4) \qquad (4.33)\text{–}(4.34)$$

with truncation error $|A(g) - A_N(g)| \le g^2/(2N)$; the nonanalytic $g^3\log g$ term is
exactly why the finite-$N$ cubic Taylor coefficient $-iH_N$ diverges. The affine shift
$1/(s\omega_1)$ entering (4.32) is prescribed externally (footnote 17 of [1]) — a priced
input, not a derived one.

**The diamond Hilbert space (§5 of [1]).** Projecting onto clock readings
$\bar u_* \le \ell(\mathscr{D})$ defines $\mathcal{H}_{\mathscr{D}}$. Section 5.1 argues
nonzero projected states exist; §5.2 argues finite dimensionality by contradiction: a
relative boost at $S$ multiplies a cross-corner graviton two-point function by
$\frac{4e^\eta}{(1+e^\eta)^2} = 1 - \tanh^2(\eta/2)$ (5.29), while on infinitely many
states in a narrow area interval the boost would act by nearly one phase and, after a
cycle-permutation regrouping, could not change the bounded observable's expectation —
contradicting diffeomorphism invariance. On the bounded-area sector
$C_{\mathscr{D}}^\dagger C_{\mathscr{D}} = e^{-s}$, $0 \le s \le s_* I$ (5.21d), the
imaginary-boost trace gives $\rho_{\mathscr{D}} \propto e^{-\hat A/(4G_N\hbar)}$ and
$S = \langle A\rangle/(4G_N\hbar) + \log Z_{\mathscr{D},1}$. The Schwarzschild one-loop
computation (§5.3) gives the opening-angle parameter $q = 257/302$ and measure exponent
$\alpha = 257/90$ (5.66)–(5.68); footnote 23's consistency relation is
$x^2 = 257/347$; at fixed mass, $\frac{q}{2(1-q)} - \frac12 = \frac{106}{45}$ (5.69),
Sen's coefficient [34]. Section 5.4 treats topology change: connected two-boundary
fillings are glued to reflected fillings, yielding the pairing (5.71), from which
(5.73) — the algebraic ER = EPR criterion — would follow by Parseval if the pairing
captured the full connected norm. The horizon correlator is computed analytically:
$\int_0^\infty \frac{x\cos(ax)}{\sinh(\pi x)}dx = \frac{1}{4\cosh^2(a/2)}$, which at
$a = \log(u_L/u_R)$ gives $-\frac{c_\perp}{(u_L+u_R)^2}$ (5.76), with Wick's pairings
supplying the factor 2 in $\frac{2c_\perp^2}{(u_L+u_R)^4}$ (5.77b).

**Semiclassical limit and axioms (§6, App. E of [1]).** Coherent states recover the
classical Einstein equations from shift-invariance of the amplitude, and one-loop
backreaction takes the form $E_{ab}[\bar g] + \langle E^{(2)}_{ab}[h,h]\rangle_G = O(\hbar^2)$
(6.13)–(6.15), with tangent variations $\delta_I g$ of exact solution families (6.6)–(6.12)
remaining on shell. Appendix D.2 prescribes local vacuum singularity subtraction before
coincidence. Appendix E states five Lorentzian axioms for amplitudes (E.1)–(E.5) and
proves their equivalence to the Euclidean axioms of [36] when the cylinder trace is
finite (E.2), then applies them to first-order gravity (E.3).

Two hedges inside the manuscript itself matter for everything that follows. The existence
step of §5.1 is stated only as "strong evidence," with the key estimate for noncommuting
operators admitted to be "a heuristic" (footnote 18 of [1]); and equivalence of the GNS
representation across choices of pure extension is deferred to future work (footnote 20).
The manuscript's abstract asserts finite dimensionality without these qualifications.
The gap between the abstract and §5.1 is the review's main object.

---

## 3. Clocks are partial observables

The bundle included, as its only external text, Rovelli's *Partial observables* [2],
because the clock question — *which incoming states does the limiting clock see?* — is an
instance of a classical confusion that paper isolates.

Rovelli's distinction: a **partial observable** is a physical quantity to which a
measuring procedure can be associated, producing a number; a **complete observable** is a
quantity whose value the theory can predict — classically, a *relation between partial
observables*, equivalently a function on the physical phase space $\Gamma$ with vanishing
Poisson brackets with all first-class constraints. Neither notion implies the other. In
general relativity the pre-GR split into one independent partial observable ($t$) and
dependent ones ($q$) collapses: partial observables stand on the same footing and evolve
with respect to each other — as with satellite and base proper times $\tau_s, \tau_b$,
where GR predicts only a relation $f(\tau_s, \tau_b) = 0$ (Eq. (4) of [2]). Operators
attach to complete observables only; there is no time operator, and a complete observable
such as $T_\tau$ — "the satellite reading when the base clock reads $\tau$" (Eq. (5) of
[2]) — commutes with the constraints yet still describes evolution, relative to another
partial observable.

Applied here: the Raychaudhuri clock reading $u_*(y)$, and its average $\bar u_*$, are
partial observables. They are measurable and they are the quantities the diamond
projection $P_{\mathscr{D}}$ is built from, but no operator represents the clock itself,
and the physical content of the construction lives in constraint-commuting relations
involving clock readings. This framing disciplines two of the review's findings. First,
the support question X1 (§5) is not "does the clock exist" — the monotone form limit
(C.11)–(C.14) of [1] defines the clock on its support $M = \overline{\mathrm{Dom}\,Q}$ —
but whether the *Gaussian state's relation to that support* survives removal of the
field regulators, which is a statement about a complete observable (a projection
probability) and cannot be settled by mode counting on partial observables. Second, any
step that quietly promotes an affine parameter or a boundary time to the role of external
$t$ reintroduces the pre-GR structure [2] shows is absent; the reconstruction of §4 is
careful to state its clock hypotheses (H6, H7) as hypotheses about projections and
gluings, not about a privileged time.

---

## 4. The clean-room reconstruction

The reconstruction rebuilds the surviving core of [1] under explicit hypotheses. Nothing
in this section is asserted of the manuscript; each proposition is a conditional theorem
of the review, with its hypotheses named. Conventions: signature $(-,+,+,+)$; $G_N$ and
$\hbar$ explicit; $\ell_P = \sqrt{G_N\hbar}$; $S$ the corner two-sphere of the incoming
cone $\mathscr{H}_p$ and outgoing cone $\mathscr{H}_q$, truncated at caps
$\Sigma_0, \Sigma_1$; $v = \varrho/\varrho_S(y) \in [\epsilon, 1]$ the normalized
area-radius coordinate along expanding generators ($\partial_u\varrho > 0$).

### Hypotheses

- **H1 (Plebański invertible branch — scope choice).** On a cobordism
  $\mathscr{M} : \Sigma_0 \to \Sigma_1$,
  $B^{\mu\nu} = \tfrac12\epsilon^{\mu\nu}{}_{\rho\sigma}e^\rho\wedge e^\sigma$ with
  invertible tetrad and $\epsilon^{\mu\nu\rho\sigma}\Phi_{\mu\nu\rho\sigma} = 4\Lambda$.
- **H2 (Regular caustic-free cones — scope choice).** $(e, \mathfrak{e}_\Sigma) \in \mathscr{B}_\epsilon$
  with $\partial_u\varrho > 0$ on $[\epsilon, 1]$ and smooth conformal metric
  $\bar q_{AB}(v,y)$, $\det\bar q = \det\epsilon_0$.
- **H3 (JT setup).** $\mathrm{AdS}_2$ metric $ds^2 = L_{\mathrm{AdS}}^2\sec^2\sigma\,(-d\tau^2 + d\sigma^2)$,
  $\lambda_c = \epsilon w/2$, massless scalar $\varphi$.
- **H4 (Fixed-area Gaussian Fock space).** At fixed $\mathscr{A} > 0$, countable canonical
  pairs $(q_j, p_j)$ carry the Gaussian reference state $|\Omega_{\mathscr{A}}\rangle$ of
  (4.7) of [1] on $\mathcal{K}_{\mathscr{A}} \simeq \bigoplus_{m\ge0}\mathrm{Sym}^m\ell^2(\mathbb{N})$.
- **H5 (Gravitational algebra).** The quotient by the kernel of the supremum seminorm for
  (4.2d)–(4.2e) of [1] is nonzero and faithfully contains the incoming Weyl algebra; a
  pure extension is chosen as in (4.16); the regularity needed for each subsequent
  generator in this representation is as stated where used. *(This is review point B1
  promoted to a hypothesis, not discharged.)*
- **H6 (Gaussian support).** At positive fixed area, (C.11)–(C.14) of [1] construct the
  limiting clock on $M = \overline{\mathrm{Dom}\,Q}$; it is **assumed** that the Gaussian
  lies in $M$ after the angular and radial regulators are removed, as (5.19) requires.
  For a nonzero projected Gaussian at some finite reading, positive overlap with $M$
  suffices. *(Review point A1 promoted to a hypothesis.)*
- **H7 (Closed cycles and boosted cuts — non-circular form).** Under a relative boost,
  projected boundary data and corner terms give compatible gluings at $S$; the closed
  cycle and uncut amplitudes converge and obey (5.36)–(5.38) of [1] for the test families
  used there; the saddle remainder stays below the boost margin (D.36). **Finite thermal
  trace is a conclusion of this route, not a premise.** (An earlier draft of H7 that
  assumed $\mathrm{Tr}(e^{-s}) < \infty$ was withdrawn as circular — see W8 — because on
  $0 \le s \le s_* I$ that trace is already equivalent to finite dimension, by Lemma P5a.)
- **H8 (Schwarzschild saddle).** The marginal Schwarzschild saddle controls the
  clock-projected trace to logarithmic order in the specified ensemble; smooth bulk and
  cap terms cancel in the one-loop determinant ratio, leaving the corner contribution.
- **H9 (Two-boundary identification).** Connected two-boundary preparations lie in the
  closure of the product-boundary sector and satisfy
  $\langle\mathscr{M}_1|\mathscr{M}_2\rangle = \mathrm{Tr}_{\mathcal{H}_\Sigma}(N_{\mathscr{M}_1}^\dagger N_{\mathscr{M}_2})$
  in (5.71) of [1]. *(Review point A4 promoted to a hypothesis.)*

### Propositions

- **P1 (JT clock; under H3).** The affine clock $u_*(w)$ of (2.4c) is strictly increasing
  in $w$, vanishes at $\epsilon = 1$, and approaches
  $L_{\mathrm{AdS}}\sinh\frac{w}{2L_{\mathrm{AdS}}}$ as $\epsilon \to 0$. The homogeneous
  mode $\Delta\Phi = c\sin\tau/\cos\sigma$ solves (2.8) while vanishing at both corners,
  leaving $p_{u_*}$ unbounded and producing infinitely many orthogonal states $\Psi_n$
  (2.14a) distinguished by the dilation observable of (2.15). *The JT model is therefore a
  counter-model to any purely geometric clock bound, and it is exact.*
- **P2 (Raychaudhuri clock and unimodular metric; under H1–H2).** On $\mathscr{B}_\epsilon$,
  $\partial_u\varrho = p_{\epsilon,y}e^{-\Xi_y(v)}$ solves (3.25f); the clock
  $u_*(y) = \varrho_S(y)\int_\epsilon^1 e^{\Xi_y(v)}dv$ (3.27) is invariant under positive
  affine rescaling; (4.21a) has $\det\bar q = 1$ with DeWitt metric
  $\mathrm{diag}(1, e^{2z^1})$.
- **P3 (Algebra and GNS; under H4–H5).** On $\mathcal{K}_{\mathscr{A}}$, the incoming Weyl
  $C^*$-subalgebra $\mathcal{A}_{\mathscr{A}}$ has weak closure
  $\mathcal{A}_{\mathscr{A}}'' = \mathcal{B}(\mathcal{K}_{\mathscr{A}})$; a pure extension
  $\omega$ on $\mathcal{A}$ yields an irreducible representation
  $\pi_\omega(\mathcal{A})'' = \mathcal{B}(\mathcal{H}_\omega)$ with unitary cap evolution
  (4.18) and the one-cut Cauchy–Schwarz bound (4.30) on constructed vectors and
  unitaries — which does **not** by itself establish closed trace finiteness. Further,
  on any boundary von Neumann algebra $\mathcal{M}_\partial$ containing bounded Borel
  functions of a self-adjoint Hamiltonian $\hat H$, once a finite-multiplicity ground
  state exists, its spectral projection $Q_0 = \mathbf{1}_{\{E_0\}}(\hat H)$ lies in
  $\mathcal{M}_\partial$ by bounded Borel spectral calculus, without further input.
- **P4 (One-channel $\mathrm{Li}_2$ amplitude; under H4).** In a single fixed angular
  harmonic, summing all radial modes $k \ge 1$ with $(\Delta q_k)^2 = 1/(2sk)$,
  $g = 1/s > 0$, and prescribed phase shift $e^{-ikg}$:
  $A(g) = \frac{g^2}{2}\mathrm{Li}_2(e^{-2ig})$ satisfies $|A(g) - A_N(g)| \le g^2/(2N)$,
  has finite-$N$ cubic Taylor coefficient $-iH_N$ (4.34), and obeys
  $A(g) = \frac{\pi^2g^2}{12} - \frac{\pi g^3}{2} + ig^3[\log(2g) - 1] + O(g^4)$. The
  nonanalytic $g^3\log g$ term explains the logarithmic divergence of termwise cubic
  Taylor coefficients. Scope is one angular channel; the shift $1/(s\omega_1)$ is an
  external input (fn. 17 of [1]).
- **Lemma P5a (Bounded-area trace ⇔ rank).** On $0 \le s \le s_* I$ with
  $C_{\mathscr{D}}^\dagger C_{\mathscr{D}} = e^{-s}$, every rank-$N$ projection $P$
  satisfies $Ne^{-s_*} \le \mathrm{Tr}(Pe^{-s}P) \le N$; taking the supremum over
  finite-rank compressions, the trace on this sector is finite **exactly when** the
  sector is finite-dimensional. *Unconditional. This lemma is the pivot of the whole
  audit: it makes "finite trace" and "finite dimension" the same claim, so any argument
  that assumes one to prove the other is circular, and any convergence principle strong
  enough to give one gives both.*
- **P5 (Conditional finite dimension; under H4–H7).** On any space where
  $P_{\mathscr{D}}$ satisfies H6,
  $(1-\epsilon)^2\widehat{\mathscr{A}} \le 4\pi\widehat{\bar u}_*^2 \le 4\pi\ell(\mathscr{D})^2$.
  If H7 holds — closed cycle-gluing convergence, compatibility of projected data under
  relative boosts, and saddle dominance, **without presupposing
  $\mathrm{Tr}(e^{-s}) < \infty$** — then the cycle-permutation bound (D.25) together with
  the boost ratio $\frac{4e^\eta}{(1+e^\eta)^2} = 1 - \tanh^2(\eta/2)$ excludes
  orthonormal families of arbitrary size in $\mathcal{H}_{\mathscr{D}}$, yielding
  $\dim\mathcal{H}_{\mathscr{D}} < \infty$, and hence $\mathrm{Tr}(e^{-s}) < \infty$ by
  Lemma P5a.
- **Theorem T6 (Conditional Schwarzschild log coefficient; under H5–H8).** On the
  $R_{ab} = 0$ Schwarzschild saddle with $\Theta_{(\ell)}|_S = 0$ and
  $\int_S R[q]\,dA = 8\pi$, (5.67c) gives $\frac{106}{45}\log s_b$; the measure (5.66)
  gives $\alpha = \frac{257}{90}$ and $q = \frac{257}{302}$; footnote 23 yields the
  asymptotic one-loop consistency relation $x^2 = \frac{257}{347}$; and the fixed-mass
  conversion is the exact identity $\frac{q}{2(1-q)} - \frac12 = \frac{106}{45}$. The
  coefficient is thereby established **for the corner contribution on the saddle**;
  H8 is the price of extending it to the full projected trace.
- **P7 (Horizon correlator).** Contour residue summation at $z_n = in$ ($n \ge 1$)
  establishes $\int_0^\infty \frac{x\cos(ax)}{\sinh(\pi x)}dx = \frac{1}{4\cosh^2(a/2)}$
  for all real $a$; substituting $a = \log(u_L/u_R)$ ($u_L, u_R > 0$) under the
  linearized quadrupole pairing (5.75) gives $-\frac{c_\perp}{(u_L+u_R)^2}$ (5.76), and
  Wick's pairings in the stated Gaussian state give the factor 2 in
  $\frac{2c_\perp^2}{(u_L+u_R)^4}$ (5.77b). *Unconditional as stated.*
- **P8 (Conditional axiomatic equivalence).** Any cobordism amplitude $\zeta_L$
  satisfying Axioms 1–5 (E.1)–(E.5) of [1] — including finite compact-energy traces —
  intertwines isometrically with the Euclidean axioms of [36]. *Conditional on the
  axioms; the finite-trace input is among them.*

All symbolic, analytic, and rational content of P1–P8 was replayed by the reconstruction's
check suite (32 checks, reported 32/32; §6).

---

## 5. The obstructions

Each obstruction is a proposition: it states exactly where an unconditional claim of [1]
requires a premise the manuscript does not supply. Obstructions do not refute the
physical claims; they fix their current logical price.

- **X1 (Gaussian support).** The zero extension of the clock projections off
  $M = \overline{\mathrm{Dom}\,Q}$ gives
  $\lim_{\ell\to\infty}\|P_\ell\Omega_{\mathscr{A}}\|^2 = \|P_M\Omega_{\mathscr{A}}\|^2$.
  Positive overlap gives a nonzero projection at some finite reading; (5.19) needs unit
  overlap. A divergent mean is compatible with unit overlap (C7a: spectral mass
  $1 - 2^{-N}$ with infinite mean), and an angular count such as $(L+1)^2 - 4$ concerns an
  expectation value, not support. Pointwise regulator decay can be nonuniform
  ($f_N(L) = N/(L+N)$). The missing step is a regulator-controlled estimate for the
  actual noncommuting operators of footnote 18 of [1], as the angular and radial cutoffs
  are removed. (Review point A1.)
- **X2 (Focusing does not bound the clock's spectrum).** Appendix D.3 of [1] bounds
  one-loop occupations (D.38)–(D.46c) and controls classical angular concentration at
  fixed corner data (D.50)–(D.55). To force infinite rank for the actual clock $T$ from
  the spectral Markov bound
  $\mathrm{rank}\,\mathbf{1}_{[0,\Lambda)}(T) \ge m(1 - E/\Lambda)$ (kernel-checked,
  C7c), one must construct arbitrarily large orthonormal form-domain families with
  expectations bounded by the same $E < \Lambda$. No such family is exhibited, and the
  two chosen matrix projections in the review illustrate possible noncommutation only —
  they say nothing about the actual gravitational commutator. Conversely D.3 supplies
  no upper spectral bound either. The cycle argument P5 has its own hypotheses (H7) and
  proceeds separately. (Review point A2.)
- **X3 (Exact strength of (5.44)).** For $c_a = v_a\big(\mathbf{1}_I(\mathscr{A}_a) - p\big)$
  with $\sum_a v_a = 1$ and $p = \sum_{a\in I}v_a \in (0,1)$: $\sum_a c_a = 0$,
  $\sum_a |c_a| = 2p(1-p)$, and $\sum_{i,a}|w_i c_a| = 2p(1-p)Z_\beta$ — all exact, the
  factorization kernel-checked (C9a). Completed rows cancel (e.g. $(+\tfrac14, -\tfrac14) \mapsto 0$)
  while negative-only finite subsets sum to $-N/4$. By the standard scalar equivalence of
  unconditional convergence over arbitrary finite subsets with absolute summability,
  asserting unconditional subset convergence in (5.44) of [1] presupposes
  $2p(1-p)Z_\beta < \infty$, unless an independently justified closed-gluing convergence
  principle supplies it. Row cancellation and the one-cut Cauchy–Schwarz bound (4.30) do
  not. **Repair:** supply the independent principle, or state $Z_\beta < \infty$ in
  (5.45) as an explicit AdS boundary hypothesis. (Review point A3.)
- **X4 (Sampled Gram residuals, and the coincident tensor).** For supplied finite Gram
  data, the Schur residual $S = G_{CC} - G_{CP}G_{PP}^{+}G_{PC}$ measures exactly the part
  of the connected sample outside the span of the product sample (kernel-checked,
  C12b) — nothing more. On $\mathbb{C}^2 \otimes \mathbb{C}^2$ with
  $P = \{|00\rangle\}$ and $C = \{|11\rangle\}$, $S = [[1]]$ although the full space
  factorizes; enlarging $P$ to the full product basis gives $S = [[0]]$. A positive
  sampled residual therefore does not refute (5.71), and a zero sampled residual does not
  prove it: Parseval applies to (5.73) only if the identification holds for **every**
  allowed filling. Separately, in §6 of [1] the covariance pairs on-shell modes; the
  remaining input for (6.13) is a renormalization of the coincident graviton tensor with
  specified finite local terms and a Ward/Bianchi conservation check — Appendix D.2's
  subtraction of the local vacuum singularity is necessary but not sufficient.
  (Review points A4, A5.)

**Scope limits recorded alongside (review points B1–B5).** B1 is H5. B2 is Lemma P5a plus
the boost-identification question inside H7. B3: footnote 23's fixed ratio is consistent
($x^2 = 257/347$ at $q = 257/302$), but boundary terms and configurations off the
marginal saddle are uncontrolled in the projected ensemble — that is H8's price. B4 is
P4's one-channel scope. B5: the Appendix E.3 application of Axiom 5 uses the finite
dimension and AdS trace results together with the closure identification (E.15a), so it
inherits the status of X1–X3 (claim C14).

**Notation notes (for the author's revision).** (4.34) should read as standard Taylor
notation $g^3 A_N'''(0)/3!$; the asymptotic saddle relation $x = \sqrt{257/347}$ should
be cross-referenced where $\ell(\mathscr{D})/r_h$ is held fixed (pp. 47–48 vs (5.61));
the bound $Q_* \lesssim_\epsilon 1 + [\ell(\mathscr{D})/\varrho_S - (1-\epsilon)]^{1/3}$
(D.46c) needs its $sQ_*$ control stated as $\varrho_S \to 0$ for non-spherical cuts;
equations (5.60)–(5.61) live in footnote 23 and (5.63)–(5.64) in footnote 24 and should
be cross-referenced from the main sequence (5.59) → (5.62) → (5.65); Figures 7–8
(p. 12) carry clipped TikZ labels that some extractors emit as ghost text.

---

## 6. Finite exact verification

### 6.1 The Lean audit

The bundle's formal core is a single core-only Lean 4 file (`8_proofs.lean`,
namespace `NullConeAudit`): **60 theorems, 0 lemmas, 19 definitions**, all on finite or
elementary algebraic carriers — discrete weighted Cauchy–Schwarz over lists, the Sen
$106/45$ and footnote-23 integer identities, cycle variance and sign, the angular
multiplicity sum $\sum_{l=2}^L(2l+1) = (L+1)^2 - 4$, the spectral Markov rank bound over
$\mathbb{Z}$-valued finite vectors, rank-one projector algebra, the disjoint-cut $\ell^1$
factorization, and the Gram/Schur residual criterion. The file's own `#print axioms`
block covers the **18 headline theorems**; the remaining 42 are infrastructure. (Source
material that says "18 bounded/verified theorems" is referring to that headline subset;
the correct statement is 18 headline theorems among 60 declarations.)

For this consolidation the file was re-checked independently: copied unchanged and run
under **Lean v4.35.0** (the file was written against 4.33.0). Result: **exit 0**, no
errors, only deprecation warnings (`if_pos`/`if_neg`, lines 760–763). The axiom printout
shows **no `sorryAx` in any of the 18 headline theorems**. The axioms actually used are
`propext` and `Quot.sound`, and — contrary to the file header's claim of "no
Classical.choice" — **`Classical.choice` in exactly three theorems**:
`spectral_markov_rank_bound`, `spectral_markov_rank_bound_le`, and
`gram_orthogonal_residual_iff_in_span`. The header overstates the file's discipline;
the audit corrects it, and claim N1 below records the corrected statement. Plain
`decide` occurs twice (lines 151, 1034); `sorry`, `admit`, and `native_decide` occur
only in the header's disclaimer; there are no `axiom` declarations.

The Lean theorems discharge, wholly or partly, the finite content of claims C7a, C7c,
C8 (the cycle inequality), C9a, C10, C11, C12b, and catch withdrawn claims W1, W5, W6
(see the mapping in the Claims section). Two headline theorems —
`weighted_cauchy_schwarz` and `cauchy_schwarz_area_clock_bound` — are cited by no
atomic claim; they stand as general finite lemmas. The remaining 19 atomic claims rest
on the Python check suites, on source readings, or on records, not on Lean.

### 6.2 The Python check suites (as reported by the bundle's receipts)

These counts are **reported** by the bundle's own receipts and review documents; they
were not re-run for this consolidation, and are labelled accordingly wherever used.

- `8_checks.py`: 27 scoped check suites covering source custody
  (`3_paper.pdf` / reading edition / source units), SymPy checks of (2.4c), (3.25f)–(3.27),
  (4.21a)–(4.21c), (4.33)–(4.34), (5.29), (5.67b)–(5.69), (5.76)–(5.77b), exact `Fraction`
  counterexamples, the Gram/Schur auditor, the 84-reference relational join, receipt-gated
  typing and staleness propagation, and a 12-trap self-test. (The compendium's final
  review reports the same suite as "26/26 claims, 6/6 goals, 12/12 selftest traps" —
  a suite-counting difference between the letter (27 suites) and the review (26 claims);
  both numbers are the bundle's own, recorded here without reconciliation.)
- `7_paper_rewritten_checks.py`: 32 independent checks for §4's reconstruction,
  reported 32/32.
- Citation support: the full relational join between the reference ledger and the
  extracted source units confirms all **84 bibliography entries [1]–[84] and all 141
  in-text citation occurrences** resolve with matching printed text and page numbers
  (claim C16). **Primary-source claim support remains unverified** — resolution of a
  citation is not verification that the cited work supports the citing sentence.
- Claim typing: inventory generation without an execution receipt emits zero supported
  reviews; receipt-bound evaluation validates all 24 `TypedClaim`/`ClaimReview` records;
  mutating an upstream assumption on an $A \to B \to C$ chain flips $A$ to STALE and
  withholds grounding from $B$ and $C$ while an unrelated $D$ stays supported (claim C17).
- Source custody: the pinned manuscript is 83 pages, 1,979,526 bytes, SHA-256 as on the
  title page of this paper; the reading edition reproduces deterministically from the
  extracted source units (6,614 units, 552 detected equation tags) (claim C1).

### 6.3 What the verification does not do

The executable checks verify selected identities and finite-model diagnostics. They do
not verify the analytic arguments of [1] — no Lean theorem here touches the limiting
clock, the cycle-gluing limit, or the trace — and completeness judgments about the
manuscript's arguments remain source-based mathematical judgments, anchored in §5.
Any presentation of this bundle that lets the check counts imply otherwise is
stronger than the bundle's own reconstruction, and is not endorsed here.

---

## 7. Finite Regge models and the two-cutoff clock

The bundle's second strand is a finite, exact exploration of the same questions in
Regge form: a five-rung walk from a single distinction to a Regge hinge, and a family of
finite diagnostics around it. Every result in this strand holds **on its supplied
terms** (the walk's own fence, `AuthorityEffect: None`, is retained): formal distinction,
structural obstruction, operational specification, and performed witnessing are kept
separate throughout.

**The walk.** Rung 0: an unpointed pair with a fixed-point-free swap. Rung 1: a chosen
end, integer readings $\pm1$, directed difference $\mp2$ at $\ell^1$ cost 2. Rung 2: three
oriented edges — tree gauge erases two labels, the third records the signed sum
$a+b+c$ (integers) or the product (signs); the gauge minimum of the $\ell^1$ norm is
exactly $|a+b+c|$, attained. On the negative sign loop, a deterministic machine reading
the endpoint sign after complete traversals must distinguish the empty history from the
one-traversal history: **exactly one bit of memory is necessary and sufficient**; on the
positive loop one state suffices (all eight edge assignments enumerated under all eight
vertex frame changes). Filling the hollow triangle drops $H^1$ over $\mathbb{F}_2$ from
1 to 0. Rung 3: five regular tetrahedra about an edge leave deficit
$2\pi - 5\arccos(1/3)$. Rung 4: five regular four-simplices about a triangle leave the
signed deficit $2\pi - 5\arccos(1/4)$, whose product with the hinge area $\sqrt3/4$ is
its local Regge action contribution. In the six-sector normal-plane return, the metric
with all link squared-lengths 2 gives total angle $3\pi$, a half-turn
$\mathrm{diag}(1,1,-1,-1)$ in a hinge-adapted frame, and signed deficit $-\pi$; a
complementary $3/5$–$4/5$ metric gives the identity. Both are realizations of the rung-2
sign readout in finite Regge geometry, requiring the supplied metric, link, gluing
convention, and vector. The full 4D Regge complex with edge-derived hinge transport and
spin-frame dressing (`TFQ-1137`, `DFM-REGGE-GRAVITY-FENCE`) remains **OPEN**.

**The null-cone clock at two cutoffs.** With mode cost $\epsilon(n,\ell) = n + \ell(\ell+1)$
and the constraint $c_{(1,0,0)} - c_{(2,1,0)} = 0$: at $E = 4$ the confining count is
**10** at every $N \ge 4$, $L \ge 1$, while the unconstrained count grows from 16 to 200;
the rational orthonormal family inside the sublevel has size 8 and supplies the Markov
bound $8/3$ at $\Lambda = 6$; the exact constrained rank on $\epsilon \le 6$ is **17**.
A state allowed before truncation fails after an $\ell > 0$ mode is dropped. These are
finite diagnostics in the sense of X2: they specify the terms of a rank test. They do
**not** establish the limiting clock form, and obligation O2 (roadmap D1) stays open.

**The $\alpha$ note, in its own final status.** The appended Regge-wall note proposed
that the fine-structure constant is an infrared total of ultraviolet Regge deficits on
a Planck-tiled wall. The note itself retires its flat-wall boundary mechanism and its
numerical closeness ($4\pi/D \approx 142.622$ for $D = 1 - 9/\pi^2$, vs
$\alpha_{\mathrm{QED}}^{-1} \approx 137.036$) as derivation evidence — the boundary term
was an interior-angle convention artifact, and flat uncurved equilateral interiors have
exactly zero deficit, so no unweighted extensive sum can yield $\alpha$. What survives
is a conditional modelling question — whether a declared defect dynamics with an
independently specified electromagnetic response determines an effective coupling —
held at status **[CONJECTURE, MOTIF]** until its falsifiable tests F2–F4 (no free IR
length; an EM holonomy bridge; finite-wall numerics approaching $1/137.035999$ within
declared error) are green. It is recorded here because the folder contained it, at
exactly the strength its own author left it: none.

---

## 8. Corpus status (the compendium's final review)

The compendium file (`papers_and_derivations.md`) concatenated roughly thirty documents:
the null-cone bundle itself (its opening), an $\ell^1$ constraint-closure toy model and a
scaling-limit paper (both self-fenced as non-derivations of GR/QM), GTOC/PO-035 material
(all rows marked `REQUIRES_CORRECTION`), the Two Ships specification (EXP-01–16), the
Projection Obstruction Physics Core ledger (A-01–A-30, with A-30 recording that Einstein
dynamics / joint backreaction is **NOT DERIVED**), OP-01–OP-10, RN-025–029, the TS-V
decisive flat-model negative and TS-C series, four-dimensional reciprocity reports (4D
necessity **REFUTED**; a conditional form survives), TFQM reconstructions, an Arf-diamond
document whose central claim is refuted inside the same file, master_v001/v002, and an
embedded YAML reference ledger (`ref_001`–`ref_084`, `cit_0001`–`cit_0141`,
`all_claim_support_verified: false`). Those documents belong to their own papers and
programs; this consolidation carries from them only what bears on the null-cone subject,
and their claims are **not** claims of this paper.

The compendium's final section is a Multi-Lens Review of `experiments/general_relativity/`,
whose last ~427 lines postdate the source pin. Its claim-hygiene summary reports, for the
reviewed tree and at `AuthorityEffect: None`: a Lean axiom audit of 420 declarations with
0 `sorryAx`; the null-cone Lean file's 18 audited headline theorems (of 60) with 0
`sorryAx`; the check suites of §6.2; unit tests 390/390 — **and**, with equal prominence
in the source, an unfiltered end-to-end run of **78/137 (59 failed)** at its baseline,
five findings (`OMC-GR-2026-11-27-16..20`) still **OPEN**, and an opponent-dispatch round
that returned **48/48 API_FAILED, 0 SETTLED**. It also records $Z_\beta < \infty$ as
"assumed as an unproved term in disjoint-cut (5.44)" — agreeing with X3 — and obligations
O1–O6 as still owed. Both halves of that summary are carried here; neither half is a
claim of this paper beyond its status as a reported corpus state (claim N2).

---

## 9. Open obligations and roadmap

The reconstruction's unpaid obligations, with the review's ordered roadmap (D1–D6) folded
in:

- **O1** (= B1, D2). Establish the gravitational quotient, incoming embedding, analytic
  domains, and compatibility across covers; track any observable dependence on the choice
  of pure extension.
- **O2** (= A1, D1). Control the Gaussian overlap in H6 under field-regulator removal,
  replacing footnote 18's heuristic noncommuting estimate; state separately what
  Appendix D.3 implies for quantum occupation.
- **O3** (= A2, B2, D3). Establish compatible gluing of projected boundary data and
  closed-cycle convergence under H7 — including the matching of projected data under a
  relative boost and the saddle margin for (5.38) — and, independently, determine the
  spectral consequences of Appendix D.3.
- **O4** (= A3, D4). Prove $Z_\beta < \infty$ from AdS boundary/bulk dynamics, or adopt an
  explicit closed-gluing axiom, rather than inferring it from row cancellation on
  $\mathscr{D} \sqcup \mathrm{AdS}$. This also discharges the ground-state existence input
  to P3.
- **O5** (= A4, D6 first half). Establish that the double boundary insertion in (5.71) is
  isometric for all allowed connected preparations.
- **O6** (= A5, D6 second half). Give the renormalized coincident graviton tensor, or its
  reduced-phase-space equivalent, and verify the finite local terms against the
  Ward/Bianchi identity.
- (D5, a writing obligation.) Separate classical saddle marginality (5.66) from operator
  marginality on $\mathcal{H}_{\mathscr{D}}$ in the text of any revision, and note the
  asymptotic saddle relation $x = \sqrt{257/347}$.

A passage establishing closed-cut convergence for arbitrary finite subsets would answer
the main criticism directly. The exact calculations and the clock construction on its
support stand independently of that question.

---

## 10. Conclusion

Chandrasekaran's null-cone quantization contains a real and checkable core: a classical
characteristic-data phase space with an explicit shear-sensitive clock; a conditional
$C^*$/GNS framework; an exact dilogarithm amplitude whose nonanalyticity explains a
perturbative divergence; an exact Schwarzschild logarithmic coefficient on its saddle;
and an exact horizon correlator. It also contains a headline — finite dimensionality of
the diamond Hilbert space, with its consequences for the area spectrum and the AdS trace —
that the manuscript's own hedges (footnote 18's "heuristic," §5.1's "strong evidence")
already qualify, and that this review shows to depend on two identifiable missing
principles: a regulator-controlled support estimate for the limiting clock, and an
independent closed-gluing convergence principle of exactly $Z_\beta < \infty$ strength.
Stated conditionally, the headline is a theorem (P5). Stated unconditionally, it is a
research programme with its obligations itemized (O1–O6). The finite machinery assembled
here — 27 atomic claims with defeaters, 8 withdrawn claims kept in the open, 60 Lean
theorems with an axiom audit — exists so that the next step on either side can be
checked against terms, not against impressions.

---

## References

[1] V. Chandrasekaran, *An algebraic quantization of gravity from the null cone*,
arXiv:2611.34924v1 [hep-th] (25 Nov 2026). Manuscript dated 23 Nov 2026; 83 pages;
SHA-256 `d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af`.
(The subject of this review; all equation numbers refer to it.)

[2] C. Rovelli, *Partial observables*, Phys. Rev. D 65 (2002) 124013
[arXiv:gr-qc/0110035]. (The bundle's copy was the v3 preprint, 21 Jan 2002.)

[11] G. Penington and E. Witten, *Algebras and states in JT gravity*, arXiv:2301.07257.

[15] T. Regge and C. Teitelboim, *Role of surface integrals in the Hamiltonian
formulation of general relativity*, Ann. Phys. 88 (1974) 286.

[16] V. Iyer and R. M. Wald, *Some properties of Noether charge and a proposal for
dynamical black hole entropy*, Phys. Rev. D 50 (1994) 846 [gr-qc/9403028].

[18] V. Chandrasekaran, G. Penington and E. Witten, *Large N algebras and generalized
entropy*, JHEP 04 (2023) 009 [2209.10454].

[19] V. Chandrasekaran, R. Longo, G. Penington and E. Witten, *An algebra of observables
for de Sitter space*, JHEP 02 (2023) 082 [2206.10780].

[30] J. F. Plebański, *On the separation of Einsteinian substructures*, J. Math. Phys.
18 (1977) 2511.

[33] R. M. Wald, *Quantum Field Theory in Curved Spacetime and Black Hole
Thermodynamics*, University of Chicago Press, Chicago (1994).

[34] A. Sen, *Logarithmic Corrections to Schwarzschild and Other Non-extremal Black
Hole Entropy in Different Dimensions*, JHEP 04 (2013) 156 [1205.0971].

[35] J. McNamara and Z. Wang, *Wormholes as red herrings: reflection positivity and the
reconstruction of unitary quantum field theories*, arXiv:2607.01322. (Cited by [1] for
the algebraic ER = EPR criterion discussed in §5.4 of [1].)

[36] E. Colafranceschi, X. Dong, D. Marolf and Z. Wang, *Algebras and Hilbert spaces
from gravitational path integrals: Understanding Ryu–Takayanagi/HRT as entropy without
AdS/CFT*, JHEP 10 (2024) 063 [2310.02189]. (Source of the Euclidean axioms in App. E
of [1].)

[58] S. Hollands and R. M. Wald, *Conservation of the stress tensor in perturbative
interacting quantum field theory in curved spacetimes*, Rev. Math. Phys. 17 (2005) 227
[gr-qc/0404074].

[63] S. Hollands and R. M. Wald, *Local Wick Polynomials and Time Ordered Products of
Quantum Fields in Curved Spacetime*, Commun. Math. Phys. 223 (2001) 289
[gr-qc/0103074].

[66] R. Bousso, *A Covariant Entropy Conjecture*, JHEP 07 (1999) 004 [hep-th/9905177].

Reference numbers [11]–[66] are the bibliography numbers of [1], retained so that
citations in the text resolve against the source's own ledger; the full 84-entry
bibliography of [1] was verified as a relational join (claim C16) but is not reprinted —
it is part of [1], not of this paper. Works cited only inside [1] and not discussed here
are omitted for the same reason.

---

## Claims

All claims of this paper are collected here, after the references, as instructed for this
consolidation. Claims **C1–C18** (with sub-variants) are the bundle's atomic claim DAG,
carried over with their statements, evidence fields, terms (`holds_on`), checks, and
defeaters preserved; their `basis` in the source DAG is `witnessed` throughout, and
status is carried by the layer/role/kind fields, which are reproduced. Claims **W1–W8**
are withdrawn review claims, kept in the open with the computations that caught them;
they are **not** asserted. Claims **N1–N3** are new to this consolidation and are marked
as such. A claim's evidence class is stated in its Evidence field; a compound claim takes
the weakest class of its parts (§1.2).

### C1 — Source custody
- **Statement.** The pinned source [1] (manuscript date 2026-11-23; arXiv submission
  2026-11-25) has 83 pages, 1,979,526 bytes, SHA-256
  `d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af`, 6,614 extracted
  source units, 552 detected equation tags, and 84 references; the reading edition
  reproduces deterministically from the extracted source units; p. 12 documents
  pypdf clipped-subgraph ghosting absent in PyMuPDF; p. 48 interleaves footnote
  equations (5.60)–(5.61) and (5.63)–(5.64).
- **Evidence.** Layer `source_statement`, kind `number`. **Check:** `source_custody_and_quotes`.
- **Holds on.** The pinned PDF is the primary source artifact; PyMuPDF extraction with
  ligature and line-break hyphenation normalization.
- **Defeated by.** Any byte or line discrepancy between the pinned PDF, the source
  units, the source manifest, and the reading edition.

### C2 — JT prologue clock and Weyl expectation
- **Statement.** In JT gravity (§2 of [1]), the regularized affine clock $u_*(w)$ in
  (2.4c) vanishes at $\epsilon = 1$, approaches $L_{\mathrm{AdS}}\sinh\frac{w}{2L_{\mathrm{AdS}}}$
  at $\epsilon = 0$; $\Delta\Phi = c\sin\tau/\cos\sigma$ vanishes at both corners (2.9b);
  and (2.15) yields $2\pi n\hbar\int u_*|h(u_*)|^4 du_*$ on the orthonormal family
  $\Psi_n$ at fixed corner dilatons.
- **Evidence.** Layer `local_checked_result`, kind `derived`. **Check:** `jt_prologue_clock_and_weyl`.
  Depends on C1.
- **Holds on.** 2D AdS$_2$ metric (2.3) with massless scalar matter and cap parameter
  $\lambda_c = \epsilon w/2$.
- **Defeated by.** Algebraic failure of (2.4c), (2.9b), or the Weyl dilation expectation (2.15).

### C3 — Plebański branch and the Raychaudhuri clock
- **Statement.** On a declared invertible-tetrad Plebański branch (3.4) and the
  caustic-free expanding null cone $\mathscr{B}_\epsilon$ (§3.2 of [1]), $\varrho(v)$ with
  $\partial_u\varrho = p_{\epsilon,y}e^{-\Xi_y(v)}$ solves the Raychaudhuri equation
  (3.25f)–(3.26d), and $u_*(y) = \varrho_S(y)\int_\epsilon^1 e^{\Xi_y(v)}dv$ (3.27) is
  invariant under positive affine rescalings; extending beyond fixed covers requires
  compatible refinement/transport maps or a cover-independent quantum construction.
- **Evidence.** Layer `local_checked_result`, kind `derived`. **Check:** `plebanski_and_raychaudhuri_clock`.
  Depends on C1.
- **Holds on.** Invertible tetrad branch (3.4) and smooth caustic-free truncated null
  cone $\mathscr{B}_\epsilon$ (3.18).
- **Defeated by.** Failure of the Raychaudhuri ODE (3.25f) or of rescaling invariance of (3.27).

### C4 — Unimodular conformal metric
- **Statement.** The unimodular parametrization $\bar q_{AB}(z^1, z^2)$ in (4.21a) has
  $\det\bar q = 1$ identically and induces the DeWitt metric
  $\mathrm{diag}(1, e^{2z^1})$ in (4.21b)–(4.21c), making the ordered integrand in (4.22)
  formally nonnegative.
- **Evidence.** Layer `local_checked_result`, kind `derived`. **Check:** `unimodular_conformal_metric`.
  Depends on C1.
- **Holds on.** Smooth $2\times2$ unimodular symmetric matrix coordinates $(z^1, z^2)$ in (4.21a).
- **Defeated by.** Symbolic failure of $\det\bar q = 1$ or of the induced quadratic form.

### C5 — Algebra extension and unitarity (application condition)
- **Statement.** Given a nonzero gravitational $C^*$ quotient and faithful incoming
  embedding, the chosen pure extension in (4.16) gives the irreducible GNS representation
  in (4.17)–(4.18). Footnote 20 of [1] leaves extension equivalence open. The cited
  scalar-field construction on fixed Minkowski space leaves gravitational applicability
  and the regularity needed later to justify. (Role: `assumes` — this claim records a
  condition, it does not discharge it; it is hypothesis H5 in §4.)
- **Evidence.** Layer `application_condition`, kind `reading`. **Check:** `algebra_extension_and_unitarity`.
  Depends on C1, C4.
- **Holds on.** A nonzero quotient by the seminorm kernel and faithful embedding of the
  incoming Weyl algebra.
- **Defeated by.** A gravitational construction establishing these embedding, regularity,
  continuity, and domain properties for the declared deformations.

### C6 — The $\mathrm{Li}_2$ pair amplitude
- **Statement.** In one angular channel summing all radial modes $k \ge 1$ with
  $(\Delta q_k)^2 = 1/(2sk)$ and $g = 1/s > 0$ in (4.32)–(4.33) of [1],
  $A(g) = \frac{g^2}{2}\mathrm{Li}_2(e^{-2ig})$ satisfies $|A(g) - A_N(g)| \le g^2/(2N)$,
  has finite-$N$ cubic Taylor coefficient $-iH_N$ in (4.34), and obeys the exact small-$g$
  expansion $\frac{\pi^2g^2}{12} - \frac{\pi g^3}{2} + ig^3[\log(2g) - 1] + O(g^4)$, whose
  nonanalytic $g^3\log g$ term explains the $-iH_N$ divergence; the affine shift
  $1/(s\omega_1)$ is inserted externally (fn. 17).
- **Evidence.** Layer `local_checked_result`, kind `derived`. **Check:** `li2_pair_amplitude_and_gn_limit`.
  Depends on C1.
- **Holds on.** Single fixed angular harmonic $(l, m, p)$, radial variances $1/(2sk)$,
  and the prescribed shift $1/(s\omega_1)$ in (4.32).
- **Defeated by.** Failure of the $\mathrm{Li}_2$ series bound, the cubic coefficient
  $-iH_N$, or the small-$g$ expansion.

### C7a — Angular multiplicity and spectral mass
- **Statement.** Angular tensor-harmonic multiplicity satisfies
  $\sum_{l=2}^L(2l+1) = (L+1)^2 - 4$ exactly, so any sum with a uniform positive per-mode
  floor $c > 0$ diverges as $L \to \infty$ (`zero_point_angular_sum_diverges`);
  independently, on any closed densely defined nonnegative self-adjoint $T$,
  $\mathbf{1}_{[0,\ell]}(T)\psi \to \psi$ holds even when $\langle\psi, T\psi\rangle = +\infty$,
  as illustrated by $Te_n = 2^ne_n$ with $|\psi_n|^2 = 2^{-n}$ having spectral mass
  $1 - 2^{-N}$ (`infinite_mean_finite_cutoff_mass`).
- **Evidence.** Layer `local_checked_result`, kind `derived`; **kernel-checked** in Lean
  for the two named theorems. **Check:** `uv_angular_multiplicity_and_spectral_mass`.
  Depends on C4.
- **Holds on.** Uniform positive per-mode floor $c > 0$ for the divergence implication;
  the diagonal self-adjoint model for the spectral-mass witness.
- **Defeated by.** Arithmetic failure of $\sum_{l=2}^L(2l+1) = (L+1)^2 - 4$ or of the
  $1 - 2^{-N}$ spectral-mass identity.
- **Does not establish.** Anything about the actual clock's support; it is the exact
  content behind obstruction X1's warning that a divergent mean is compatible with unit overlap.

### C7b — The limiting clock and the Gaussian (application condition)
- **Statement.** At positive fixed area, (C.11)–(C.14) of [1] give the monotone clock
  form limit on $M = \overline{\mathrm{Dom}\,Q}$, with projections extended by zero on its
  orthogonal complement. The limiting finite-reading probability of the normalized
  Gaussian is $\|P_M\Omega_{\mathscr{A}}\|^2$. Positive overlap suffices for some nonzero
  finite projection, while (5.19) needs unit overlap. (C.15a)–(C.16d) treat a finite set
  of modes, and footnote 18 calls the noncommuting estimate heuristic. (Role: `claims`
  in the source DAG, layer `application_condition` — recorded here at that strength; it
  is hypothesis H6 in §4 and obstruction X1 in §5.)
- **Evidence.** Layer `application_condition`, kind `reading`. **Check:** `uv_cutoff_heuristic_and_nonuniform_limit`.
  Depends on C1, C7a.
- **Holds on.** Monotone convergence in the focusing cutoff at fixed area and spectral
  calculus on $M$. Field-regulator removal is a separate limit.
- **Defeated by.** A regulator-controlled Gaussian support estimate for the actual
  noncommuting clock establishing (5.19).

### C7c — Spectral Markov and projector lemmas
- **Statement.** For $m$ orthonormal form-domain vectors satisfying
  $\langle e_i, Te_i\rangle \le E < \Lambda$ on a nonnegative spectrum, Bessel's
  inequality yields $\mathrm{rank}\,\mathbf{1}_{[0,\Lambda)}(T) \ge m(1 - E/\Lambda)$
  (`spectral_markov_rank_bound`); in the two-cutoff model, $k + l(l+1)/k \le B$ bounds
  both $k \le B$ and $l(l+1) \le B^2$ (`two_cutoff_mode_cost_bounds`); (D.40) satisfies
  $v/8 - (1-v)v/8 = v^2/8$; and noncommuting projectors $[P, Q] \ne 0$ have
  non-projector product $PQ$, distinguishing range intersection from product or
  sequential projection.
- **Evidence.** Layer `general_theorem`, kind `derived`; **kernel-checked** in Lean for
  the named theorems (with `Classical.choice` in the axiom set of
  `spectral_markov_rank_bound` — see N1). **Check:** `spectral_markov_and_projector_lemmas`.
  Depends on C1.
- **Holds on.** Orthonormality, common form-domain membership, and
  $\langle e_i, Te_i\rangle \le E < \Lambda$ on the finite spectral carrier.
- **Defeated by.** A counterexample violating $m\Lambda \le \Lambda R + mE$ under the
  stated hypotheses.

### C7 — Appendix D.3 bounds occupations, not spectral rank (target audit claim)
- **Statement.** Appendix D.3 of [1] independently bounds one-loop occupations and
  nonlinear classical angular concentration at fixed corner data in (D.50)–(D.55).
  Quantum spectral rank requires a further argument. Applying the Markov lower bound to
  the clock would require arbitrarily large orthonormal form-domain families with one
  $E < \Lambda$. Neither such families nor the actual gravitational projection
  commutator are exhibited in [1] or in this review. (Obstruction X2.)
- **Evidence.** Layer `target_audit_claim`, kind `reading`. **Check:** `uv_zero_point_and_angular_blindness`.
  Depends on C1, C7c.
- **Holds on.** Definition (5.2), the independent focusing check (D.40), and the nonlinear
  classical decline of local radiative symplectic area (D.55) of [1]. C7c is a finite diagnostic.
- **Defeated by.** A spectral estimate for the actual clock, or explicit orthonormal
  families meeting that uniform bound.

### C8a — Bounded-area trace ⇔ finite dimension
- **Statement.** For $0 \le s \le s_* I$, a rank-$N$ projection $P$ satisfies
  $Ne^{-s_*} \le \mathrm{Tr}(Pe^{-s}P) \le N$. Taking the supremum over all finite-rank
  compressions shows that finite trace on this sector is equivalent to finite dimension.
  Independent closed gluing could establish either conclusion. (Lemma P5a in §4.)
- **Evidence.** Layer `general_theorem`, kind `derived`. **Check:** `bounded_area_trace_iff_finite_dim`.
  Depends on C1.
- **Holds on.** Bounded nonnegative operator $0 \le s \le s_* I$ and
  $C_{\mathscr{D}}^\dagger C_{\mathscr{D}} = e^{-s}$ on $\mathcal{H}_{\mathscr{D}}$.
- **Defeated by.** An infinite orthonormal family on which $\mathrm{Tr}(e^{-s}) < \infty$
  while $0 \le s \le s_* I$.

### C8 — Boost ratio, cycle bound, and the conditional deduction (target audit claim)
- **Statement.** The relative boost ratio in (5.29) of [1] equals
  $\frac{4e^\eta}{(1+e^\eta)^2} = 1 - \tanh^2(\eta/2)$ exactly, and the finite
  cycle-averaging inequality holds (`cycle_variance_bound_and_sign_obstruction`,
  kernel-checked), while one-cut Cauchy–Schwarz (4.30) does not supply closed-gluing
  convergence; without assuming $\mathrm{Tr}(C_{\mathscr{D}}^\dagger C_{\mathscr{D}}) < \infty$
  (already equivalent to $\dim\mathcal{H}_{\mathscr{D}} < \infty$ by C8a), the
  cycle-permutation deduction (5.30)–(5.38) remains conditional on
  $\mathcal{H}_{\mathscr{D}}$ non-triviality, compatibility of projected boundary data
  under relative-boost gluing at $S$, closed cycle-gluing convergence, and saddle
  remainder bounds. (Proposition P5 in §4 is this deduction with those conditions named
  as H6–H7.)
- **Evidence.** Layer `target_audit_claim`, kind `reading`, with the finite inequality
  kernel-checked. **Check:** `boosted_correlator_and_cycle_bound`. Depends on C7b, C8a.
- **Holds on.** Equations (4.30), (5.21)–(5.39), and (D.22)–(D.36) of [1].
- **Defeated by.** A nonperturbative proof of closed cycle-gluing convergence,
  compatibility of projected boundary data under relative-boost gluing at $S$, and saddle
  remainder control without presupposing $\mathrm{Tr}(e^{-s}) < \infty$.

### C9a — Disjoint factorization and the $2p(1-p)$ identity
- **Statement.** For $c_a = v_a\big(\mathbf{1}_I(\mathscr{A}_a) - p\big)$ with
  $\sum_a v_a = 1$ and $p = \sum_{a\in I}v_a \in (0,1)$, exact algebra gives
  $\sum_a c_a = 0$, $\sum_a|c_a| = 2p(1-p)$, and the finite $\ell^1$ factorization
  $\sum_{i,a}|w_ic_a| = 2p(1-p)\sum_i w_i$ (`disjoint_product_l1_sum_factorizes`); for
  $(+\tfrac14, -\tfrac14)$ rows, completed rows sum to 0 while negative-only finite subsets
  sum to $-N/4$ (`disjoint_cut_paired_zero_vs_neg_subset`); and unbounded $\mathbb{N}$
  prefix sums are equivalent to negative-multiplied unboundedness below
  (`nat_prefix_sum_unbounded_iff_neg_mul_unbounded_below`).
- **Evidence.** Layer `local_checked_result`, kind `derived`; **kernel-checked** in Lean.
  **Check:** `disjoint_factorization_and_2p_identity`. Depends on C1.
- **Holds on.** Nonnegative weights $w_i \ge 0$, normalized weights $\sum_a v_a = 1$, and
  $0 < p < 1$ on finite index sets.
- **Defeated by.** Algebraic failure of $\sum_a|c_a| = 2p(1-p)$ or of the finite product
  $\ell^1$ factorization.

### C9 — (5.44) has exact $Z_\beta$ strength (target audit claim)
- **Statement.** Combining C9a's exact coefficient $\sum_{i,a}|w_ic_a| = 2p(1-p)Z_\beta$
  with the standard scalar theorem equating unconditional arbitrary-finite-subset
  convergence with absolute summability, unconditional subset convergence in (5.44) of
  [1] on $\mathrm{AdS} \sqcup \mathscr{D}$ has the exact trace-class strength
  $Z_\beta < \infty$; row cancellation and one-cut Cauchy–Schwarz alone do not establish
  it, though an independently justified closed-gluing axiom could supply that stronger
  premise. (Obstruction X3.)
- **Evidence.** Layer `target_audit_claim`, kind `reading` resting on kernel-checked C9a.
  **Check:** `ads_disjoint_cut_convergence`. Depends on C8, C9a.
- **Holds on.** The standard real/complex analysis equivalence between unconditional
  finite-subset net convergence and absolute summability, applied to C9a.
- **Defeated by.** An independently justified closed-gluing convergence principle proving
  unconditional arbitrary-subset convergence in (5.44) without assuming $Z_\beta < \infty$.

### C10 — Ground-state projector and the rank-one sandwich
- **Statement.** Because p. 45 of [1] defines the boundary von Neumann algebra
  $\mathcal{M}_\partial$ to include bounded functions of the Hamiltonian, once a
  finite-multiplicity ground state exists (inheriting C9's trace-class/spectral
  obligation), its spectral projection belongs to $\mathcal{M}_\partial$ by spectral
  calculus without needing a separate extrapolation of [17] of [1]; on the stated cyclic
  sector, minimal projection rank-one structure yields the checked algebraic sandwich
  $O_iP_0O_j^\dagger = |v_i\rangle\langle v_j|$ in (5.47)–(5.48)
  (`given_rank_one_projector_sandwich`, kernel-checked).
- **Evidence.** Layer `local_checked_result`, kind `derived`. **Check:** `minimal_projection_sector`.
  Depends on C9.
- **Holds on.** Existence of a finite-multiplicity ground state of $\hat H$ (from C9) and
  the cyclic-sector minimal-projection rank-one hypothesis.
- **Defeated by.** Failure of spectral-calculus membership for bounded Borel functions of
  $\hat H$, or failure of the rank-one sandwich identity.

### C11 — Schwarzschild / Sen logarithmic coefficient
- **Statement.** Given the corner contribution in (5.67c) of [1], the logarithmic
  coefficient is $106/45$. The measure shift gives $\alpha = 257/90$ and the fixed-mass
  conversion gives $106/45$. For the example CDF $t^\alpha$ on $[0,1]$,
  $E[t] = x^2 = 257/347$ and $E[\sqrt t] = q = 257/302$, consistent with footnote 23.
  (Theorem T6 in §4 states this under H5–H8.)
- **Evidence.** Layer `local_checked_result`, kind `derived`; the integer/rational
  identities kernel-checked (`sen_log_coefficient_and_fn23_consistency`).
  **Check:** `schwarzschild_sen_log_coefficient`. Depends on C1.
- **Holds on.** The corner term $\frac{53}{45(4\pi)^2}$ times $8\pi$ times the integrated
  cut curvature $8\pi$, multiplying $\log(s_b^{1/2})$; the area measure and fixed-mass
  change of variables of (5.66)–(5.69); the stated CDF for the moment example. All inputs
  are supplied terms of [1]; the check verifies the arithmetic on them.
- **Defeated by.** A failed coefficient, conversion, or moment identity on the stated inputs.
- **Does not establish.** That the corner contribution is the whole projected trace —
  that extension is C11a.

### C11a — The saddle controls the corner term, not yet the full trace (application condition)
- **Statement.** [1] compares cyclic and separate closures of the same Schwarzschild
  interiors at fixed area, argues that the smooth bulk and cap terms cancel, and applies
  marginality at the cut. Extending the saddle coefficient to the full clock-projected
  trace requires control of the ensemble and of the contributions away from that saddle.
  (Role: `assumes`; hypothesis H8 in §4.)
- **Evidence.** Layer `application_condition`, kind `reading`. **Check:** `schwarzschild_saddle_source_passages`.
  Depends on C1, C8, C11.
- **Holds on.** The one-loop expansion about the marginal Schwarzschild background and
  the stated fixed-area comparison in §5.3 of [1].
- **Defeated by.** A different prescription in the cited text, or an argument that
  controls the other contributions to the full projected trace.

### C12a — Horizon residue integral and Wick factor
- **Statement.** Contour residue summation at poles $z_n = in$ establishes
  $\int_0^\infty \frac{x\cos(ax)}{\sinh(\pi x)}dx = \frac{1}{4\cosh^2(a/2)}$ analytically
  for real $a$, which at $a = \log(u_L/u_R)$ for $u_L, u_R > 0$ yields
  $-\frac{c_\perp}{(u_L+u_R)^2}$ in (5.76) identically (cross-checked by quadrature to
  $10^{-15}$ in the dissection), and Gaussian Wick pairings under the stated
  free-falling state model give the factor 2 in (5.77b).
- **Evidence.** Layer `local_checked_result`, kind `derived`. **Check:** `horizon_residue_integral_and_wick`.
  Depends on C1.
- **Holds on.** Positive affine parameters $u_L, u_R > 0$ in the linearized regime
  $\ell_P \ll u_L, u_R \ll r_h$ and the Gaussian Hartle–Hawking quadrupole state (5.75).
- **Defeated by.** Residue or symbolic failure of the stated integral identity.

### C12b — The Gram/Schur finite completeness lemma
- **Statement.** For any supplied PSD rational Gram matrix,
  $S = G_{CC} - G_{CP}G_{PP}^{+}G_{PC}$ certifies completeness for the supplied connected
  preparations: $S = 0$ iff the supplied $C$ states lie in the span of the supplied $P$
  states (`gram_orthogonal_residual_iff_in_span`, kernel-checked, with
  `Classical.choice` in its axiom set — see N1); on $\mathbb{C}^2 \otimes \mathbb{C}^2$,
  $P = \{|00\rangle\}$ and $C = \{|11\rangle\}$ give sampled residual $S = [[1]]$ even
  though the full space factorizes (enlarging $P$ to the 4-state product basis gives
  $S = [[0]]$), showing $S > 0$ on an incomplete sample does not refute global
  factorization. (Obstruction X4.)
- **Evidence.** Layer `general_theorem`, kind `derived`. **Check:** `gram_schur_finite_completeness_lemma`.
  Depends on C1.
- **Holds on.** A finite symmetric PSD rational Gram matrix with designated
  product-preparation prefix.
- **Defeated by.** A discrepancy between exact Schur complement rank and
  orthogonal-projection residual rank on a PSD rational Gram matrix.

### C12 — Two-boundary factorization (target audit claim)
- **Statement.** Section 5.4 of [1] argues for (5.71) by gluing a connected filling to a
  time reflection and inserting both boundary bases. If this accounts for full norms on
  all allowed connected fillings, (5.73) follows by Parseval. C12b tests completeness
  only relative to the sampled product preparations. (Hypothesis H9 in §4.)
- **Evidence.** Layer `target_audit_claim`, kind `reading`. **Check:** `two_boundary_factorization_and_correlator`.
  Depends on C12b.
- **Holds on.** Equations (5.71)–(5.73) on p. 50 of [1].
- **Defeated by.** An isometry proof for the full space of allowed connected fillings,
  or a gravitational filling with an omitted orthogonal component.

### C13a — Second variation, on-shell tangents, and kernel vs commutator
- **Statement.** Expanding exact classical solution families in (6.6)–(6.12) of [1]
  satisfies the second-variation identity and keeps finite linear combinations of tangent
  modes on shell ($E^{(1)}[\delta_I g] = 0$); Appendix D.2 (p. 71) explicitly states
  local vacuum singularity subtraction before coincidence; and exact matrix witnesses
  confirm that preserving $\ker L$ ($S(\ker L) \subseteq \ker L$) is strictly weaker than
  full commutation $[L, S] = 0$.
- **Evidence.** Layer `local_checked_result`, kind `derived`. **Check:** `second_variation_and_kernel_vs_commutator`.
  Depends on C1.
- **Holds on.** Smooth second-order expansion around classical solutions and
  finite-dimensional linear test operators.
- **Defeated by.** Algebraic failure of the second-variation expansion or of the
  non-commuting kernel-preserving operator witness.

### C13 — Semiclassical backreaction: the remaining prescription (target audit claim)
- **Statement.** In §6 of [1] the covariance pairs tangent variations of solutions, which
  are already on shell. Appendix D.2 prescribes local vacuum subtraction before
  coincidence. The remaining question is the full renormalized graviton tensor or an
  equivalent reduced-phase-space prescription, the finite local terms, and their
  Ward/Bianchi identity. Generic matrix filters do not test conservation in gravity.
  (Obstruction X4, second half; obligation O6.)
- **Evidence.** Layer `target_audit_claim`, kind `reading`. **Check:** `semiclassical_and_backreaction`.
  Depends on C5, C13a.
- **Holds on.** Equations (6.1)–(6.16) and Appendix D.2 (p. 71) of [1].
- **Defeated by.** A prescription fixing or characterizing the finite ambiguities in
  (6.13) with a Ward/Bianchi check for the renormalized coincident tensor.

### C14 — Appendix E: conditional theorem, inherited application (target audit claim)
- **Statement.** Appendix E.2 of [1] gives the conditional Lorentzian-to-Euclidean
  implication (Proposition P8 in §4). Applying it to gravity in E.3 uses (5.39c), (5.45),
  and trace closure (E.15a). The application inherits the earlier gluing questions
  (C8, C9, C12). (Role: `assumes` for the application.)
- **Evidence.** Layer `target_audit_claim`, kind `reading`. **Check:** `lorentzian_axioms_and_d40_weight`.
  Depends on C8, C9, C12.
- **Holds on.** The text of Appendix E.2–E.3 (pp. 76–80) of [1].
- **Defeated by.** A resolution of the earlier trace and closure questions, or an
  independent derivation of those inputs.

### C15 — Audit self-consistency of the review documents
- **Statement.** All named audited symbolic/rational expressions appear in the review
  letter (§5–§6 sources) with arithmetically consistent explicit rational equalities;
  zero retired Lean theorem names appear across the bundle; and every cited equation tag
  and ≥4-word verbatim quotation in the dissection, the review letter, and the public
  posts matches the reading edition of [1] as a normalized substring.
- **Evidence.** Layer `source_statement`, kind `reading`. **Check:** `author_review_numbers_and_quotes`.
  Depends on C1, C6, C7a, C8, C11.
- **Holds on.** Substring quotation normalization and explicit rational-equality parsing
  over the audited constants.
- **Defeated by.** Any missing equation tag, unmatched ≥4-word quotation, retired Lean
  symbol, or false explicit equality involving an audited constant.

### C16 — Reference ledger join
- **Statement.** Recomputing the full relational join between the reference ledger and
  the extracted source units confirms that all 84 bibliography entries [1]–[84] and all
  141 in-text citation occurrences of [1] resolve to existing source units with matching
  printed text, page numbers, valid target numbers 1–84, and exact reconstructed reverse
  citation IDs; **primary-source claim support remains unverified**.
- **Evidence.** Layer `source_statement`, kind `number`. **Check:** `reference_ledger_bidirectional`.
  Depends on C1.
- **Holds on.** The captured bibliography [1]–[84] and numeric bracket citation
  occurrences in the extracted source units.
- **Defeated by.** Any dangling source-unit ID, out-of-range target reference,
  mismatched printed bracket text, or discrepant reverse citation-ID list.
- **Does not establish.** That any cited work supports the sentence citing it.

### C17 — Receipt-gated claim typing
- **Statement.** Inventory generation without an execution receipt emits zero supported
  reviews (all unreviewed); receipt-bound evaluation validates all 24
  `TypedClaim`/`ClaimReview` records with non-empty `depends_on` edges; and mutating an
  upstream assumption on an $A \to B \to C$ chain with unrelated $D$ flips $A$ to STALE
  and withholds grounding from $B$ and $C$ while keeping $D$ supported and grounded.
- **Evidence.** Layer `local_checked_result`, kind `number`. **Check:** `pydantic_typing_and_staleness`.
  Depends on C1.
- **Holds on.** Content-addressed SHA-256 claim hashing and topological grounding in the
  bundle's `paper_typing` model.
- **Defeated by.** A generator minting SUPPORTED status without a matching execution
  receipt, or failure of assumption-change invalidation along $A \to B \to C$.

### C18 — Lean kernel and claim-DAG validation (as stated by the bundle)
- **Statement (bundle's own, superseded in part by N1).** The Lean file compiles under
  core Lean 4.33.0 with zero `sorry` and standard axioms only across all 18 bounded
  theorems (with finite hypotheses carried explicitly), and the claim-DAG record passes
  the Rust `validate_claim_dag` with all 3 structural negative controls.
- **Evidence.** Layer `local_checked_result`, kind `lean`. **Check:** `lean_kernel_and_rust_dag`.
  Depends on C1.
- **Holds on.** The local Lean 4.33.0 kernel and the `engine_wdp` `validate_claim_dag`
  structural validator, as run by the bundle.
- **Defeated by.** A non-zero Lean exit, `sorryAx` or custom axiom usage, or a
  structural/hash mismatch in `validate_claim_dag`.
- **Qualification (this consolidation).** The "18 theorems" are the headline subset of
  60 declarations, and "standard axioms only" conceals that three headline theorems use
  `Classical.choice`, against the file header's disclaimer. See N1 for the corrected,
  re-run statement. The Rust DAG validation was **not** re-run for this consolidation.

### Withdrawn claims (not asserted; preserved with their defeaters)

- **W1.** *Said:* footnote 23's relation $q = 2x^2/(1+x^2)$ in (5.61) depends continuously
  on the free ratio $x$ and therefore contradicts the constant $q = 257/302$ in (5.68).
  *Why withdrawn:* exact rational calculation shows that on the asymptotic one-loop
  thermal ensemble at fixed Schwarzschild area expectation, $\alpha = q/(2(1-q)) = 257/90$
  gives the limiting consistency relation $x^2 = \alpha/(\alpha+1) = 257/347$, at which
  $2x^2/(1+x^2) = 257/302$ identically (and $q^2 < x^2 < q$ respects (5.54b)–(5.54c)).
  The genuine issue is p. 47 of [1] treating $\ell(\mathscr{D})/r_h$ as independent of
  $q$, plus imposing marginality classically on the saddle in (5.66). *Caught by:*
  self-audit and exact rational verification (`sen_log_coefficient_and_fn23_consistency`).
- **W2.** *Said:* (4.34) writes $|_{G_N=0}$ while retaining $G_N^3/s^3$, which
  annihilates the $G_N^3$ Taylor term. *Why withdrawn:* with $s = A/(4G_N\hbar)$, (4.34)
  uses standard Taylor notation $\frac{g^3}{3!}A_N'''(0)$, evaluation at zero applying to
  the derivative; exact rational computation recovers $-iH_N$, explained analytically by
  the nonanalytic $ig^3\log(2g)$ term. *Caught by:* the exact rational Taylor check and
  small-$g$ $\mathrm{Li}_2$ expansion.
- **W3.** *Said:* keeping smearing fixed in (6.14) universally invalidates the linearized
  vacuum equation $E^{(1)}[h] = 0$ used in (6.15), or requires full commutation
  $[E^{(1)}, S] = 0$. *Why withdrawn:* §6.2 of [1] constructs $\delta_I g$ from tangent
  variations of exact classical solutions (6.6)–(6.12), so finite linear combinations
  remain in $\ker E^{(1)}$; and preserving $\ker E^{(1)}$ is strictly weaker than full
  commutation. The actual obligation is identifying the paper's specific smearing map
  $S$ and verifying $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$. *Caught by:* an exact
  `Fraction` kernel-preserving non-commuting matrix witness.
- **W4.** *Said:* §6.2 omits local singularity subtraction at coincidence in (6.14).
  *Why withdrawn:* Appendix D.2 (p. 71, immediately before (D.21), citing (6.14))
  explicitly states local vacuum singularity subtraction before coincidence in both
  affine and transverse coordinates. What remains open is the full (6.13) prescription,
  its finite ambiguities, and Ward/Bianchi conservation (claim C13). *Caught by:*
  primary-source audit of p. 71 of [1].
- **W5.** *Said:* divergent Gaussian expectation of (4.22) is unconditionally proved by
  mode counting alone, or shows the finite-clock sector is empty. *Why withdrawn:* mode
  counting $\sum_{l=2}^L(2l+1) = (L+1)^2 - 4$ establishes divergence only conditionally
  on a uniform positive per-mode lower bound for the nonlinear operator (4.22); and by
  the spectral theorem, $\mathbf{1}_{[0,\ell]}(T)\psi \to \psi$ holds even when
  $\langle\psi, T\psi\rangle = +\infty$ (witness $Te_n = 2^ne_n$, $|\psi_n|^2 = 2^{-n}$).
  The actual debt is the closed limiting form/operator beyond finite $L$ and footnote
  18's heuristic (claim C7b). *Caught by:* review audit and the exact counterexample
  (`infinite_mean_finite_cutoff_mass`).
- **W6.** *Said:* classical amplitude rescaling proves $P_{\mathscr{D}}$ admits
  infinitely many orthogonal quantum states under one cutoff; Appendix D.3 omits
  occupation bounds; and (4.16) raises a Kadison–Singer uniqueness obstruction. *Why
  withdrawn:* Appendix D.3 explicitly discusses occupation bounds
  $\sum_i n_i\nu_i \le Q_*$; the sharper question is what proves the one-loop
  transverse-focusing sector controls the full clock-projected space in (5.2) against
  the spectral Markov bound (claims C7, C7c). Choosing a pure extension $\omega$ is an
  existence step with equivalence deferred in footnote 20 (claim C5). *Caught by:*
  primary-source check of Appendix D.3 and the spectral Markov bound.
- **W7.** *Said:* §5.2's minimal-projection argument on p. 45 requires an unproved
  nonperturbative extrapolation of [17] of [1] to place the ground-state projector
  $Q_0$ inside $\mathcal{M}_\partial$. *Why withdrawn:* p. 45 defines
  $\mathcal{M}_\partial$ to contain bounded functions of the Hamiltonian; once a
  finite-multiplicity ground state exists, $Q_0 = \mathbf{1}_{\{E_0\}}(\hat H)$ belongs
  to $\mathcal{M}_\partial$ automatically by bounded Borel spectral calculus. The real
  inherited obligation is C9's earlier trace-class step. *Caught by:* forward source
  reconstruction of the p. 45 definition (claim C10).
- **W8.** *Said:* any baby-universe or disconnected-topology cross-correlation
  necessarily produces a positive Schur Gram residual $S > 0$, or $S > 0$ on a finite
  sample refutes global Hilbert-space factorization. *Why withdrawn:* correlations can
  exist inside a fully factorized Hilbert space, and $S$ measures span deficiency
  relative to the supplied product preparations only (the
  $\mathbb{C}^2\otimes\mathbb{C}^2$ sample of C12b). Moreover, adding
  $\mathrm{Tr}(e^{-s}) < \infty$ to H7 in the clean-room rewrite was circular, because
  $0 \le s \le s_* I$ already makes it equivalent to $\dim\mathcal{H}_{\mathscr{D}} < \infty$
  (claim C8a). *Caught by:* the exact Gram sample counterexample and the bounded-area
  trace equivalence.

### New claims of this consolidation

- **N1 (Lean re-audit under Lean 4.35.0; kernel-checked by the consolidator).** The
  bundle's Lean file (`8_proofs.lean`, 1,055 lines; 60 theorems, 0 lemmas, 19 definitions,
  namespace `NullConeAudit`), copied byte-identically, compiles under **Lean v4.35.0**
  with exit code 0 and no errors (deprecation warnings only, at lines 760–763). Its
  `#print axioms` output for the 18 headline theorems contains **no `sorryAx`**; the
  axioms used are `propext`, `Quot.sound`, and `Classical.choice` in exactly three
  theorems (`spectral_markov_rank_bound`, `spectral_markov_rank_bound_le`,
  `gram_orthogonal_residual_iff_in_span`). This corrects the file header's "no
  Classical.choice" disclaimer and refines C18 (which was stated for Lean 4.33.0 and
  counts only the 18 headline theorems). *Does not establish:* anything about the 42
  infrastructure theorems' individual axiom sets beyond the absence of `sorry`/`admit`
  in the text (grep-verified; `decide` occurs twice), the Rust DAG validation in C18
  (not re-run), or any analytic claim of [1].
- **N2 (Consolidation custody).** This paper was built from all eleven source files of
  `atlas/ANA-200-SR-GR/docs/` read in full at base `main` `fa749ab4`, which differs from
  the commissioned pin `f0b5b054` in that folder only by 427 lines appended to
  `papers_and_derivations.md` (the bulk of its final Multi-Lens Review, carried in §8
  with its fences, including its 78/137 end-to-end baseline and its five open findings).
  The compendium's remaining documents belong to other papers and programs; their claims
  are not carried as claims here (§8). The source files' companion artifacts named in
  the bundle's own inventory (`8_checks.py`, `7_paper_rewritten_checks.py`, `scripts/`,
  `records/`, the Rust replay package) were **not** in this folder, were not read for
  this consolidation, and are cited only as the bundle's reported receipts (§6.2);
  nothing in this paper asserts their current state.
- **N3 (Supersession).** Within `atlas/ANA-200-SR-GR/docs/`, this file supersedes the
  eleven source files it consolidates, which are deleted in the same change. Supersession
  is organizational, not evidentiary: no claim above gains strength from the deletion,
  the withdrawn claims W1–W8 remain withdrawn, and the git history of the source files
  remains the recovery path for their exact wording.
