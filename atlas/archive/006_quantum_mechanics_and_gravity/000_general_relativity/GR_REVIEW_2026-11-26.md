# GR in the Chalmers Program: current and historical prose review

## Judgment

There is a coherent GR research programme here. Its strongest thread is the construction and comparison of local presentations: what transport preserves, what a return detects, what a boundary report omits, and what extra structure makes an extension or a repair possible. `REGGE_WALK.md` is the clearest present entry point. It builds a genuine finite metric realization of a return obstruction and states the supplied terms. The quotient/certificate machinery is useful mathematics; the null-cone work adds a concrete comparison problem about boundary completeness, gluing and finite capacity.

Preserve those objects and the ambition to connect them. Remove the specific invalid implications identified below. An absent bridge is an open construction problem; an explicit counterexample defeats the claim it actually addresses. Neither is a license to discard every neighbouring idea.

The Chalmers Program is treated here as the proposed reconstruction of relations among GR, SR, QM and participation/mind, without adopting an external container or universal observer as a primitive. The supplied null-cone paper begins with classical Lorentzian GR. It can be a target and a source of constructions for that programme, but its starting assumptions do not constitute a derivation of geometry from primitive difference.

### Evidence and scope

All 15 attachments were assigned to the review, with independent adversarial passes over the Regge, scaling/spectral and null-cone strands. Six executable Python suites have been replayed successfully. Most checks are exact integer, rational, F₂ or symbolic-radical calculations; the Wigner-6j asymptotic comparisons are explicitly numerical illustrations. The full original implementations referenced by the prose were not supplied. The one attached Lean file was read for theorem scope, but no Lean executable was available, so it was not compiled.

Original uploads were left unchanged. `input_manifest.json` records their hashes. Detailed mathematical reports and code accompany this integrated review.

| Source group | Treatment |
|---|---|
| `REGGE_WALK.md` | Preserve as the main constructive spine; add generic transport and spin-lift controls. |
| `constraint_closure_and_the_l1structure_of_physical_law.md` and its ledger | Preserve quotient, duality, blind-spot and geometry examples; repair several remaining theorem and convention errors. |
| `constraint_closure_l1_toy_model_claim_ledger.md` | Retain as historical evidence; do not inherit status labels without checking the current statement and implementation. |
| `big_bang_and_the_gtoc_universe.md` and its ledger | Preserve the corrected probe/repair distinction; remove residual orientation and dimensional-forcing language where it conflicts with that distinction. |
| `spectral_sequences_growth_filtration.md` | Rebuild the mathematical interface. Keep filtrations and relative cohomology; its present identification of attachment with repair is false. |
| `scaling_limits_on_l1_causal_lattice.md` | Preserve finite propagation, coarse-map loss and conditional scaling; fix the graded tensor sign and make anisotropy tests explicit. |
| `regge_wall_alpha_conjecture.md` | Preserve a sharply stated defect/response question; retire the flat-wall boundary mechanism and numerical closeness as evidence. |
| `salvage_assessment_20260802.md` | Preserve the failed-attempt record; correct its purported exact phase-balance implication. |
| `3_paper.md` | External comparison source: Chandrasekaran's null-cone quantization proposal. |
| `5_dissection.md`, `6_review_for_the_authors.md`, `7_paper_rewritten.md` | Preserve substantive domain, gluing and cutoff questions; correct the review's own false objections. |
| `8_proofs.lean` | Keep elementary lemmas at their actual typed scope; strengthen or rename declarations whose names claim substantially more. |

## 1. The threads worth developing

### 1.1 Transport, return and irreducible comparison

The triangle examples, sign gauges, metric returns and null-cone boundary comparisons all ask a common question: after a permitted change of presentation, which distinctions remain detectable?

For integer labels on a directed triangle,

\[
\Phi(a,b,c)=\min_f\|(a,b,c)-d_0f\|_1=|a+b+c|.
\]

Tree gauge attains the lower bound. For sign transport, the cycle product survives vertex sign changes. In the metric walk, a supplied Regge metric realizes a normal-plane return. These are successive constructions with additional terms, not repetitions of the same assertion.

Keep the distinction between additive holonomy, sign holonomy, and a matrix holonomy. A scalar deficit is not a complete report of a rotation: the rotation plane, orientation, base frame and, in some contexts, winding information matter.

### 1.2 Diagnosis, update, extension and forgetting

The newer Big Bang manuscript correctly separates a successor diagnostic from a predecessor repair. A face may reveal that an old cochain is not closed without making it exact. A change of datum can repair it. A lossy report can conceal it. These operations need different receipts.

This distinction connects the historical material to the current programme more effectively than the old claim that each obstruction forces a new physical dimension. Higher cochain degree, a family index and a scale parameter are useful structures. They do not, solely by being introduced, determine spacetime dimension.

### 1.3 Boundary completeness and gluing

The Regge and null-cone strands meet naturally at boundaries. Which boundary data determine a filling, which observable descends to those data, and what survives when apparently equivalent fillings are composed?

This is stronger than a numerical-curvature analogy. Hartle–Sorkin derive Regge boundary terms partly from the composition requirement for adjacent regions [S2]. The null-cone paper asks whether connected preparations are exhausted by product-boundary descriptions [S1, equations (5.71)–(5.73)]. Both invite explicit tests of a gluing map and its missing information.

### 1.4 ℓ¹ is useful, but its role must be named

The finite quotient

\[
\Phi_D(\omega)=\min_\alpha\|\omega-D\alpha\|_1
=\max_{D^Tw=0,\ \|w\|_\infty\le1}w^T\omega
\]

is a sound mathematical core. It gives transferable lower bounds and exact optimality certificates. For weighted cost \(\sum_i a_i|r_i|\), the dual bound is \(|w_i|\le a_i\). The executable checker includes that case.

The geometric action, absolute curvature mass and equation residual are different quantities:

\[
S_R=\sum_h A_h\varepsilon_h+\text{boundary terms},\qquad
M_R=\sum_h A_h|\varepsilon_h|,\qquad
E_e=\frac{\partial S_R}{\partial l_e}.
\]

Reducing \(M_R\) is not generally the vacuum Einstein problem. Keep ℓ¹ as a chosen aggregation or residual measure; identify the physical equation whose failure it measures before interpreting minimization as gravity.

### 1.5 Finite computations and limits

The local propagation theorem, spectral-sequence convergence, one-mode amplitude and finite Gram constructions each have a meaningful scope. Their difficult extensions concern preservation under transport and uniformity over families. A result for every fixed finite regulator does not supply a bound uniform in the regulator. A finite list of modes does not bound bosonic occupation numbers. A finite graph-speed bound does not fix physical units or Lorentz symmetry.

These are useful research questions with concrete tests, rather than reasons to abandon finite mathematics.

## 2. Claims that survive the adversary

1. **Finite quotient invariance and dual certificates.** The independent suite verified 125 integer triangle examples with exact primal/dual witnesses, plus a weighted certificate and rejected forged witnesses. The triangle formula is also proved directly by the circulation invariant and an attaining gauge.
2. **The Hamiltonian blind spot.** \(\Phi_{d_0}(p+d_0H)=\Phi_{d_0}(p)\) is exact. The direct sum \(D_{\rm joint}=(d_0,0)^T\) preserves \(H\) as a separate diagnostic, giving \(\Phi_{\rm joint}(p,H)=\Phi_{d_0}(p)+\|H\|_1\). This corrects an encoding failure; it does not establish the ADM constraint algebra.
3. **The metric-return construction.** The rational normal-plane matrices reproduce identity for the complementary-angle six-sector example and a half-turn for six right-angle sectors. This is real finite geometry with explicit supplied metric and gluing terms.
4. **The one-bit memory claim.** Under the stated fixed initial sign and exact endpoint-readout task, the negative loop needs two distinguishable internal states and a toggle suffices. Retain the task qualification.
5. **The fixed-ray homogeneity result.** \(\Phi_D(t\omega)=|t|\Phi_D(\omega)\) excludes isolated nonzero double-well minima for that fixed linear model. Correct the convexity wording below; retain the theorem.
6. **The five-triangle descent failure.** The simultaneous uncoupled update increases closure mass from \(5\) to \(20/3\). The independent calculation reproduces it exactly. A step reduced to \(\omega-d_1^Td_1\omega/7\) removes the curl in this specific fixture; that does not prove universal descent.
7. **Finite Hodge–Dirac algebra.** \(D=d+d^*\), \(D^2=\Delta\), parity pairing and the finite index are useful algebraic structures. Their validity does not depend on a claimed particle-physics mass scale.
8. **Null-cone finite calculations.** Retain the conditional classical setup, finite Gaussian calculations, one-mode dilogarithm amplitude and the checked rational identities involving \(q=257/302\) and \(106/45\). Separate their algebra from the stronger operator and physical conclusions.

## 3. Decisive corrections to the older mathematics

### 3.1 Scalar Bianchi closure fails even after linearization

GR-002 §3.2 withdraws the generic scalar identity but retains it in Theorem 3.2(3) for linearized Regge calculus. That remaining claim is false. Removing commutators still leaves rotation generators and the transports needed to compare them [S3].

The new counterexample uses an actual metric. Start with the flat periodic Freudenthal triangulation of \(\mathbb R^4/(3\mathbb Z)^4\), with simplex counts

\[
(81,1215,4050,4860,1944).
\]

Change the squared length of one edge by \(t\). On a specified tetrahedron, the four face deficits vanish at \(t=0\), while their derivatives in boundary order are

\[
(0,-\sqrt3/2,1,0).
\]

Consequently,

\[
\left.\frac{d}{dt}(d_2\varepsilon)(\tau)\right|_{t=0}
=1+\frac{\sqrt3}{2}\ne0.
\]

The calculation uses rational Gram matrices and exact radicals. Positive-definite Gram matrices are verified throughout \([-1/1000,1/1000]\) using exact endpoint principal minors and convexity. This is not an arbitrary assignment of deficits.

**Replace the scalar claim with the correctly typed matrix/bivector identity.** In four dimensions the elementary relation is associated with an appropriate dual-cell boundary, involving hinges meeting on an edge. Ordered transport to a common frame is part of the data. A schematic form is

\[
\prod_h T_hU_h^{\sigma_h}T_h^{-1}=I.
\]

It is not generally the product of naked hinge rotations over the faces of a primal tetrahedron. The regular scalar cancellation example and the abelian \(d^2=0\) model remain valid within their stated conventions.

### 3.2 The spectral-sequence note cannot retain its present repair interpretation

Several claims in this note are directly wrong:

- Its opening calls \(\omega=d_0s\) non-exact with positive quotient distance. That equality makes it exact, with distance zero.
- Pullback along \(i:K\hookrightarrow K'\) goes from cochains on \(K'\) to cochains on \(K\). It does not transport an old cochain forward without a chosen extension.
- Filling a triangle changes \(H^1\) from one-dimensional to zero, but an old odd-parity edge datum still has quotient distance one. It has become nonclosed, not repaired.
- A local stopping condition for \(\Phi\) is not an algorithm for computing \(E_\infty\).
- Survival to \(E_\infty\) for a particular terminal complex says nothing unconditional about every later extension.
- The nonzero two-cochain \(d_1\omega\) is exact. It does not automatically become a permanent absolute \(H^2\) class.

Keep the bounded-filtration theorem and the long exact sequence of a pair [S5]. The ordinary skeletal cohomology spectral sequence has its first page supported on \(q=0\) and collapses at \(E_2\); a richer higher-page repair story needs a different specified filtration. Over integers, \(E_\infty\) gives associated graded data and can leave extension problems: the supplied exact example has identical \(\mathbb Z/2,\mathbb Z/2\) graded pieces but final groups \(\mathbb Z/4\) and \(\mathbb Z/2\oplus\mathbb Z/2\).

The identification of a quantum normal residual, a skill, or a meta-skill with an \(E_\infty\) class is presently a proposal. To keep it as mathematics, construct the complex, filtration, cycle and task-preserving comparison map.

### 3.3 The α-wall boundary mechanism is an artifact

At an interior vertex, use \(2\pi-\sum\theta\). At a boundary vertex, use turning \(\pi-\sum\theta\). A straight boundary of an equilateral half-plane has three triangles and zero turning. Using the interior expression there adds a spurious \(\pi\) per boundary vertex.

Independent rhombus-wall tests give:

| Mesh parameter | Interior deficit | Correct total including turning | Incorrect total using 2π everywhere |
|---:|---:|---:|---:|
| 1 | 0 | 2π | 6π |
| 10 | 0 | 2π | 42π |
| 20 | 0 | 2π | 82π |

The later GR-002 text already diagnoses this problem. Apply that correction back to the older wall conjecture. Neither reducing the edge unit to a Planck length nor increasing wall size changes these angle identities.

For an equilateral interior, every nonzero deficit is an integer multiple of \(\pi/3\). An exhaustion-independent, absolutely convergent unweighted sum therefore has only finitely many nonzero terms; it cannot accumulate arbitrarily small independent angle contributions from infinitely many such defects. Shellwise cancellation or additional weights changes the summation rule and must be stated.

**Keep the broader question:** can a specified defect dynamics and independently specified electromagnetic response produce an effective coupling? **Retire the asserted derivation:** an arbitrarily weighted sum, a fitted density, or a post-selected formula near 137 does not determine that response. The old text's claims that this is automatically the right category of answer or more plausible because it is numerically close add no evidence.

### 3.4 Smaller errors with definite repairs

| Location | Correction |
|---|---|
| GR-002 §8.6 and ledger | \(c|t|\) is convex, not strictly convex. Its minimum is unique at zero only for \(c>0\); for \(c=0\), every point minimizes. |
| GR-002 §8.6 | The fixed-ray theorem does not prove that every possible effective Higgs potential must have been inserted as a polynomial. Nonlinear families and extra interactions are different problems. |
| GR-002 §8.3 | Each vertex of \(\partial\Delta^4\) has four incident edges. Under the written formula the total is \(20(2\pi-3\arccos(1/3))\approx51.8061411\), half the reported value. If the implementation uses another curvature normalization, write it explicitly. |
| GR-002 §6.2 | The quoted Roberts asymptotic phase uses exterior angles. The manuscript supplies interior angles with the same \(+\pi/4\), producing the wrong oscillatory phase [S4]. |
| GR-002 Theorem 6.1(2) | The proof for a general path needs \(\int\|\dot J\|_1dt\), not endpoint distance. The endpoint bound follows from the supplied argument for an admissible straight or coordinate-monotone path. This is a proof-gap diagnosis, not a refutation of every possible stronger theorem. |
| GR-002 §9 | A floating solver gap can expose an implementation or certification failure; it does not itself refute exact LP duality. |
| Scaling note §7 | Use \(d(x\otimes y)=d_1x\otimes y+(-1)^{\deg x}x\otimes d_2y\), or explicitly declare graded tensor conventions. The unsigned formula has a nonzero cross term over characteristic zero. |
| Big Bang orientation paragraph | Undirected incidence already supports paths. Causal precedence and chain-orientation bookkeeping are additional, distinct structures. An acyclic precedence relation should not silently become the directed causal cycle used in a later example. |
| Salvage assessment, “Keep” §3 | At one fixed \(\theta\), phase closure implies \(\theta\sum q_i\in2\pi\mathbb Z\), not \(\sum q_i=0\). Three charges equal to 1 at \(\theta=2\pi/3\) are a counterexample. Closure for every \(\theta\) in an interval supplies a valid repair. |

The radical \(6j\) example \(\{1\,1\,1;1\,2\,2\}=-1/\sqrt{20}\) is correct and should stay. The numerical asymptotic control at \(j=80\) gives normalized errors approximately 0.993 for the mismatched interior convention and \(1.46\times10^{-5}\) for the exterior convention; these are illustrations rather than certified asymptotic remainders.

## 4. The null-cone critique needs its own corrections

The detailed audit is in `null_cone/report.md`, with original equation and page references. The following changes should precede any use of the letter as an author-facing review.

### Retire or narrow these objections

**Taylor notation.** Letter §C misreads equation (4.34). The expression \(g^3A'''(0)/3!\) is standard; the evaluation at zero applies to the derivative, not to the exterior \(g^3\). Exact coefficients reproduce the stated \(-iH_N\) cubic term.

**Smearing necessarily breaks the linearized equation.** This assertion in A5 and X4 is false in general. The original constructs modes by varying exact solutions. Finite combinations of those modes remain linearized solutions. The real test is whether the particular filter preserves the solution and constraint subspace. A generic filter need not; a filter in an on-shell mode basis can.

**No local singularity subtraction is supplied.** Appendix D.2, immediately before (D.21), explicitly states a local vacuum subtraction before coincidence and references (6.14). Ask how the complete tensor prescription, finite ambiguities and Ward/Bianchi identity are controlled. Do not say the passage is absent [S1].

**An infinite vacuum mean proves the finite-clock sector is empty.** It does not. For \(Te_n=2^ne_n\) and \(|\psi_n|^2=2^{-n}\), the mean diverges, while the probability below \(2^N\) is \(1-2^{-N}\). The operator has a dense domain and meaningful finite spectral projections. A stronger no-domain argument would need a stronger premise.

**Shrinking classical amplitudes proves infinitely many orthogonal quantum states under one cutoff.** It does not. The angular-coercivity question is valuable, but normalization, constraints and orthogonality must be constructed. The absence of an explicit angular derivative in one formula does not prove that the full constrained projector is angular-blind.

### Preserve the real questions

- Footnote 18 explicitly identifies a noncommuting-operator estimate as heuristic. A uniform cutoff-removal theorem remains a substantive obligation.
- The one-cut Cauchy–Schwarz sum is valid for already constructed Hilbert vectors and unitaries. It does not alone prove finite closed thermal traces.
- Finite diamond dimension does not imply summability of the independent AdS thermal weights. In the exact counterexample, paired rows sum to zero while a finite subset of only negative terms sums to \(-N/4\). Unconditional convergence can serve as a condition or detector; it is not free.
- The factorization inference depends on the completeness of the trace pairing. That is the part to test, rather than proving an identity after defining the missing variance.
- The full clock-only projector must be compared with the transverse-focusing conditions actually used later. Simply multiplying two noncommuting spectral projectors does not generally produce a projector.
- A finite set of bosonic modes is still infinite-dimensional without a suitable occupation or confining budget. Finite occupation truncation also changes canonical commutators at the truncation boundary.

### Lean status

The supplied file contains useful elementary checks, but some theorem names exceed their types. `disjoint_cut_net_convergence_iff_summable` proves a one-way implication about unbounded natural-number prefix sums times a negative integer. It does not contain an iff, a topological net, real summability or a trace. `wormhole_defect_vanishes_iff_gram_factorizes` proves \((s+d)-s=0\iff d=0\); it contains no Gram matrix. The angular-blindness lemma assumes the blindness premise. The rank-one composition lemma assumes the rank-one formula.

Keep these lemmas with accurate names, or strengthen their statements and supply the maps into their hypotheses. A theorem name is not a certificate for the physical claim suggested by that name.

## 5. Extensions with real mathematical and computational content

### 5.1 Put an actual Regge equation residual into the certificate engine

The most direct dynamical extension is to choose a nondegenerate Regge family and boundary conditions, define its actual equation residual \(F(l)\), and linearize permitted metric updates:

\[
F(l_0+Bz)=F_0+Jz+r(z).
\]

The matrix \(B\) specifies allowed variations; it should not be called a gauge transformation merely because it reduces an error. A genuine physical gauge preserves the constraint surface. A linear correction search can use the existing ℓ¹ machinery on \(F_0+Jz\), subject to an admissibility budget, then re-evaluate the nonlinear geometry.

There is also a useful local impossibility certificate. Suppose a separately verified bound gives

\[
\|r(z)\|_1\le\frac M2\|z\|_1^2,
\qquad \|y\|_\infty\le1,
\qquad \|J^Ty\|_\infty\le\eta.
\]

For every \(\|z\|_1\le\rho\),

\[
\|F(l_0+Bz)\|_1
\ge y^TF_0-\eta\rho-\frac M2\rho^2.
\]

The proof is duality followed by the linear and remainder bounds. A positive right-hand side excludes a zero within that declared update ball. It does not exclude a nonlinear solution outside it. `nonlinear_certificate.py` implements the finite algebra and labels the analytic remainder premise as externally owed. Its exact \(F(x)=1-x^2\) fixture has a first-order obstruction at zero, a lower bound \(3/4\) on \(|x|\le1/2\), and a root at \(x=1\).

This extends the existing mathematics into a meaningful nonlinear GR experiment without confusing local solver failure with nonexistence.

### 5.2 A finite Gram completeness certificate — implemented

Let \(P\) be product-boundary preparations and \(C\) connected fillings. Given their joint positive-semidefinite Gram matrix, define

\[
S=G_{CC}-G_{CP}G_{PP}^{+}G_{PC}.
\]

After quotienting null vectors, \(S=0\) exactly when every supplied connected preparation lies in the product span. Its rank counts additional independent directions, and

\[
\operatorname{rank}G=\operatorname{rank}G_{PP}+\operatorname{rank}S.
\]

The implementation checks PSD by exact rational elimination and handles a singular product block through independent columns, avoiding a floating pseudoinverse. The example uses \(P=(e_1,e_2,e_1+e_2)\), with null relation \(P_3-P_1-P_2=0\). Connected vectors \((2,1,0),(2,1,1),(0,0,2)\) give

\[
S=\begin{pmatrix}0&0&0\\0&1&2\\0&2&4\end{pmatrix},\qquad\operatorname{rank}S=1.
\]

This is a concrete connection between projection obstruction and the null-cone trace-pairing problem. A finite zero certifies only the supplied family; it is not completeness for all unexamined fillings.

### 5.3 Replace attachment-as-repair with extension and loss theorems

For an inclusion \(i:K\hookrightarrow K'\), restriction commutes with coboundary. With unchanged positive weights on the old cells, it is contractive. Therefore

\[
\Phi_K(i^*\omega')\le\Phi_{K'}(\omega').
\]

For any extended repair, restricting it produces an old repair with no greater cost; take the infimum. Thus an extension that faithfully retains old data cannot lower its old residual merely by adding cells. A decrease must name the changed datum, weights, repair grammar or information loss.

The pair sequence

\[
H^k(K')\xrightarrow{i^*}H^k(K)
\xrightarrow{\partial}H^{k+1}(K',K)
\]

provides the complementary criterion: an old closed class extends as a closed class precisely when its connecting class vanishes. This is an appropriate replacement foundation for the spectral note.

For a contractive cochain map \(F\), define \(L_F(\omega)=\Phi(\omega)-\Phi'(F\omega)\). Then

\[
L_{G\circ F}(\omega)=L_F(\omega)+L_G(F\omega).
\]

This gives exact compositional loss accounting. A norm change on the same finite vector does not itself lose data; the actual map and its kernel do.

### 5.4 Strengthen the metric-return and memory experiments

The current identity and half-turn returns satisfy \(U=U^{-1}\). They cannot detect a reversed loop convention. Add a metric with an exact rational return satisfying \(U\ne U^{-1}\), then verify reversal, local-frame conjugation and the relation between summed sector angles and signed deficit.

Keep classical and spin returns distinct. A normal-plane half-turn has order two in \(SO(2)\), while either \(\mathrm{Spin}(2)\) lift has order four. The supplied exact check takes lift \(i\), whose square is \(-1\). This is a productive extension toward the QM interface; it is not a spin-statistics theorem.

Generalize the memory result to a declared readout and continuation family. Two histories need different internal states only when some allowed continuation distinguishes their outputs. With exact full-vector readout, a finite-order rotation gives a finite orbit, while an irrational rotation can require infinitely many distinguishable exact states. Tolerance, finite horizon and readout choice change that task. This supplies a precise connection between transport and retained information without claiming to have derived experience.

### 5.5 Frame dependence becomes a theorem-level design choice

Entrywise matrix ℓ¹ is not rotationally invariant. An exact rational frame change alters a unit antisymmetric generator's entrywise cost from \(2\) to \(14/5\). In the Euclidean branch, one can aggregate per-hinge invariant magnitudes with ℓ¹, or retain the frame as part of the presentation.

The Lorentzian branch has a stronger obstruction. In a null basis, let

\[
\eta=\begin{pmatrix}0&0&1\\0&1&0\\1&0&0\end{pmatrix},\quad
N=\begin{pmatrix}0&-1&0\\0&0&1\\0&0&0\end{pmatrix},\quad
B=\operatorname{diag}(2,1,1/2).
\]

Exact checks give \(N^T\eta+\eta N=0\), \(B^T\eta B=\eta\), and \(BNB^{-1}=2N\). Add one positive spatial direction for a four-dimensional Lorentz witness. Hence no finite-valued, positively homogeneous, zero-separating scalar magnitude on this Lie algebra can be invariant under all Lorentz frame conjugations: invariance and homogeneity would give \(f(N)=2f(N)\) for \(N\ne0\).

This is a scope-specific no-go, not a prohibition on GR or ℓ¹ witness accounting. It leaves declared-frame magnitudes, a jointly transformed observer/frame datum \(f(F,u)\), and invariant orbit information with nontrivial zero fibres. It should be recorded before promoting a Euclidean matrix norm to a Lorentz-invariant physical residual.

### 5.6 A curved vacuum and an honest continuum benchmark

The bundle computes the metric jet of the Kasner solution with exponents \((2/3,2/3,-1/3)\) at \(t=1\), using only rational arithmetic. It finds

\[
R_{ab}=0,\qquad R_{abcd}R^{abcd}=64/27.
\]

This is an admitted target-theory fixture: nonzero curvature can be the correct vacuum result. It tests a dangerous prospective identification of “all curvature removed” with “gravity solved.”

Kasner also has existing Regge convergence benchmarks [S8–S9]. Compare actual solutions and geometric observables under refinement, with stated error norms. Brewin–Gentle specifically show why continuum solutions sampled into discrete residuals and convergence of discrete solutions can behave differently [S8]. A single decreasing residual is insufficient as a universal convergence criterion.

The square-grid ℓ¹ test also survives every refinement: gradients \((1,0)\) and \((3/5,4/5)\) have equal Euclidean length but costs \(1\) and \(7/5\). Refining a fixed anisotropic stencil does not make it isotropic. The scaling note already states the right obligation; keep it executable [S7].

## 6. Priority experiments for the incoming implementation

| Priority | Experiment | A result that would matter |
|---|---|---|
| 1 | Reconcile the prose and claim ledgers with the counterexamples above | Every retained theorem has its actual hypotheses; invalid implications are retired by named receipts. |
| 2 | Replay generic metric holonomy and dual-cell Bianchi words from shared metric data | Correct orientation, inverse, frame transport and first-order bivector identity; no scalar substitution. |
| 3 | Run the exact primal/dual checker on the actual solver's outputs | Independently checked bounds, weights and equality; rejected malformed or unsupported certificates. |
| 4 | Connect an actual Regge action derivative to the correction engine | Verified nonlinear improvement or a bounded local obstruction certificate, with nondegeneracy preserved. |
| 5 | Run Gram completeness on boundary/filling data produced by a concrete finite model | An independently positive Gram form, explicit null relations, and a witnessed zero or nonzero Schur residual. |
| 6 | Implement relative attachment with explicit restriction/extension maps | H¹, quotient residual and closure defect reported separately; every change in information is visible. |
| 7 | Audit the null-cone clock and transverse sector at two independent cutoffs | Orthonormal state counts and spectral/coercivity bounds derived from the actual constrained form. |
| 8 | Compare curved vacuum solutions under declared mesh refinement | Convergence of named observables and equations without forcing all curvature to zero. |

For the angular-mode challenge, a useful rigorous target is available. If \(T\ge0\) has \(m\) orthonormal form-domain states with expectation at most \(E<\Lambda\), then

\[
\operatorname{rank}\mathbf1_{[0,\Lambda]}(T)
\ge m(1-E/\Lambda).
\]

Constructing such families for arbitrarily large \(m\) would refute finite rank. An amplitude-rescaling story would not. Conversely, deriving a confining lower bound that rules them out would be a positive result.

The first code pass should use the repository's existing implementations and instructions, reconcile Python/Rust outputs, inspect exact Lean types, and compile the relevant modules at the supplied revision. The current bundle is an independent adversarial fixture set for that pass.

## 7. What should be retired, what should remain open

Retire the claimed derivation of a gauge group from simplex dimensions, a Higgs scale supplied as input, the energy-times-360 “SUSY threshold,” raw isolated-edge norm as dark matter, and the false flat-wall boundary mechanism. Retire direct attachment-as-repair, the scalar linearized Bianchi claim, and the false objections in the null-cone letter.

Keep defect-supported geometry, local holonomy, metric reconstruction, boundary completeness, graded cochain algebra, transport-sensitive memory, conditional effective-coupling models, and the search for a dynamical bridge. None of the executed counterexamples refutes those research questions.

Editorially, use the metric walk as the opening construction, the finite quotient as the reusable mathematics, relative extension and loss as the growth theory, and the null-cone paper as a separate boundary/gluing comparison. Put old failed implications in a short historical appendix with their receipts. The resulting programme can remain ambitious while giving each construction a precise job.

## Sources and detailed reports

The uploaded manuscripts are the direct sources for the claims reviewed; exact filenames, sizes and hashes appear in `input_manifest.json`. New computations are documented in the accompanying scripts and receipts.

- **S1.** V. Chandrasekaran, *An algebraic quantization of gravity from the null cone*, arXiv:2611.34924v1, submitted 25 November 2026; manuscript date 23 November. <https://arxiv.org/html/2611.34924v1>
- **S2.** J. B. Hartle and R. Sorkin, *Boundary Terms in the Action for the Regge Calculus*, General Relativity and Gravitation 13 (1981). <https://web.physics.ucsb.edu/~quniverse/papers/boundary_terms_regge84-wSorkin.pdf>
- **S3.** H. W. Hamber and G. Kagel, *Exact Bianchi identity in Regge gravity*, Classical and Quantum Gravity 21 (2004), 5915–5947. <https://aeneas.ps.uci.edu/hamber/bianchi_iop.pdf> The GR-002 journal/year entry should be corrected.
- **S4.** J. Roberts, *Classical 6j-symbols and the tetrahedron*, Geometry & Topology 3 (1999), 21–66. <https://msp.org/gt/1999/3-1/gt-v3-n1-p02-p.pdf>
- **S5.** The Stacks Project, *Spectral sequences: filtered complexes*. <https://stacks.math.columbia.edu/tag/012K>
- **S6.** B. Bahr and B. Dittrich, *(Broken) Gauge Symmetries and Constraints in Regge Calculus*, Classical and Quantum Gravity 26 (2009), 225011. <https://arxiv.org/abs/0905.1670> The title/journal attached to this arXiv identifier in GR-002 should be corrected.
- **S7.** A. Chambolle, A. Giacomini and L. Lussardi, *Continuous limits of discrete perimeters*. <https://arxiv.org/html/0902.2313v1>
- **S8.** L. C. Brewin and A. P. Gentle, *On the convergence of Regge calculus to general relativity*, Classical and Quantum Gravity 18 (2001), 517–526. <https://arxiv.org/abs/gr-qc/0006017>
- **S9.** A. P. Gentle, *A cosmological solution of Regge calculus*. <https://arxiv.org/abs/1208.1502>

Detailed reviews: `regge_l1/report.md`, `scaling_spectral/report.md`, `scaling_spectral/lorentz_norm_addendum.md`, and `null_cone/report.md`.
