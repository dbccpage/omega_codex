# Final reciprocal critique — participant A

All four qualified mathematical claims survive. The attacks identify boundaries that must become part of the final propositions, not be treated as optional interpretive cautions.

**Verification status:** I have not compiled Lean, executed Rust, or inspected the cited repositories in this round. The calculations below are mathematical derivations. B’s reported PowerShell results are supplied evidence, not executions performed here. For B2 and B4, I assess the qualified statements actually supplied; I do not assume an unseen revision or acceptance of my additional controls.

## A1 — refined claim: closure for a declared update, not recovery or universal dynamics

### Strongest attack and response

B’s strongest qualification is that closure depends on both:

1. the **declared update**; and
2. the **entire declared state domain**.

Testing only real coherences does not establish closure on complex density matrices. Testing one sampling time does not establish closure at all times. Both qualifications are correct.

Changing the section cannot rescue a nonclosed report. Individual section-based defect values may change, but their universal vanishing does not.

### Exact final proposition

Let \(p:X\to Y\), \(s:Y\to X\), and \(F:X\to X\), with
\[
p(s(y))=y\qquad\text{for every }y.
\]
Then the following are equivalent:

\[
\begin{aligned}
&\exists G:Y\to Y,\quad pF=Gp;\\
&\forall x,x',\quad p(x)=p(x')\Longrightarrow p(Fx)=p(Fx');\\
&\forall x,\quad p(Fx)=p(F(s(p(x)))).
\end{aligned}
\]

The induced \(G\) is unique and equals \(pFs\). Consequently, the last equality holds for one section exactly when it holds for every section.

If \(pF=Gp\), then induction gives
\[
pF^k=G^kp\qquad(k\in\mathbb N).
\]
The converse from a single higher iterate is false: Hadamard conjugation fails population closure, while its square is the identity and closes.

For a family \((F_t)\), the appropriate claim is explicitly
\[
\forall t,\ \exists G_t,\quad pF_t=G_tp.
\]
Closure at one selected \(t\) is not this statement. If the supplied family satisfies a composition law, surjectivity of \(p\) transfers that law to the uniquely induced \(G_t\).

### Corrected Lean proof target

The extra parenthesis identified by B is removed. This is proposed code, not a compiled artifact:

```lean
def Descends {X Y : Type*} (p : X → Y) (F : X → X) : Prop :=
  ∃ G : Y → Y, ∀ x, p (F x) = G (p x)

theorem descends_iff_section
    {X Y : Type*}
    (p : X → Y) (s : Y → X) (F : X → X)
    (hs : ∀ y, p (s y) = y) :
    Descends p F ↔
      ∀ x, p (F x) = p (F (s (p x))) := by
  constructor
  · rintro ⟨G, hG⟩ x
    calc
      p (F x) = G (p x) := hG x
      _ = G (p (s (p x))) :=
        congrArg G (hs (p x)).symm
      _ = p (F (s (p x))) :=
        (hG (s (p x)))).symm
  · intro h
    exact ⟨fun y => p (F (s y)), h⟩
```

The nonemptiness assumptions are unnecessary for this section-based theorem. The section equation, however, cannot be replaced by idempotence alone. For example, take \(X=Y=\{0,1\}\), \(p=F=\mathrm{id}\), and \(s\) constantly zero. Then \(sp\) is idempotent and \(pF\) descends, but the displayed section criterion fails at \(1\).

### Minimal finite falsifier

Retain
\[
p=(0,0,1),\qquad s=(0,2),\qquad F=(0,2,1).
\]
Then \(R=sp=(0,0,2)\) is idempotent, but
\[
p(0)=p(1),\qquad p(F0)=0\ne1=p(F1).
\]

Three states are minimal for a surjective nontrivial report: with at most two states, the report is either injective or has singleton target. Neither permits this failure.

Identity \(F\) is the positive control. Swapping states \(1,2\) produces the failure without changing \(p,s,R\), or invertibility of \(F\).

### Exact matrix specialization

For every integer \(n\ge1\), let \(X\) be **all complex density matrices** on \(\mathbb C^n\), \(Y\) the probability simplex, and
\[
p(\rho)=\operatorname{diag}\rho,\qquad
s(y)=\operatorname{diag}(y).
\]
For unitary \(U\), population reporting closes under
\[
F_U(\rho)=U\rho U^\dagger
\]
if and only if \(U\) is monomial.

For \(n\ge2\), the necessity proof uses, for every \(j\ne k\), both admissible states
\[
\frac In+\epsilon(E_{jk}+E_{kj}),\qquad
\frac In+\epsilon i(E_{jk}-E_{kj}),\qquad
\epsilon=\frac1{2n}.
\]
Their affected eigenvalues are \(1/n\pm\epsilon>0\). Writing
\[
z=U_{ij}\overline{U_{ik}},
\]
their output-population changes are respectively
\[
2\epsilon\operatorname{Re}z,\qquad
-2\epsilon\operatorname{Im}z.
\]
Closure forces \(z=0\). Unitarity then forces exactly one unit-modulus entry in every row and column. Conversely, such a unitary permutes populations.

The imaginary-coherence control is indispensable to a complete test. For
\[
U=\frac1{\sqrt2}\begin{pmatrix}1&i\\i&1\end{pmatrix},
\qquad
\rho_\pm=\frac12\begin{pmatrix}1&\pm i\\\mp i&1\end{pmatrix},
\]
the input diagonals agree, but the output diagonals are \((1,0)\) and \((0,1)\).

A restricted preparation family changes the theorem. If it is intended as the state space of an endomap, its invariance must also be checked. Unitarity is likewise essential to the classification: a dephase-then-Hadamard channel closes populations but is not a monomial-unitary evolution.

### Correspondence and exact external limit

The two applications instantiate the same structure:

| Abstract object | Population report | Free-particle position report |
|---|---|---|
| \(X\) | Density matrices | \((q,\pi)\in\mathbb R^2\) |
| \(p\) | \(\operatorname{diag}\rho\) | \(q\) |
| \(s\) | Diagonal density matrix | \((q,0)\) |
| \(F\) | \(U\rho U^\dagger\) | \((q+t\pi/m,\pi)\) |

For the free particle, the supplied \(L=m\dot q^2/2\), \(m>0\), gives
\[
\varepsilon_{F_t}(q,\pi)=t\pi/m,
\]
which has units of position and is nonzero for suitable \(\pi\) whenever \(t\ne0\).

For the supplied two-level quantum model,
\[
\psi_\theta=(1,e^{i\theta})/\sqrt2
\]
has constant input populations, while Hadamard output populations are
\[
\left(\cos^2\frac\theta2,\sin^2\frac\theta2\right).
\]
Writing \(\theta=(S_2-S_1)/\hbar\) additionally supplies the exponential action-to-phase rule; the quotient is dimensionless.

**Limit:** A1 establishes insufficiency for a specified prediction task. It does not establish nonexistence of a compatible fine state, Bell contextuality, a quantum probability rule, or an identification of classical momentum with coherence.

---

## A3 — refined claim: invariant obstruction, tree-dependent repair coordinates

### Strongest attack and response

B correctly identifies two potential overextensions:

- \(D_Tb\) is not a canonical geometric normal or minimum-cost repair.
- Deterministic-parity support compatibility does not classify noisy probability tables.

I retain neither extension.

### Exact final proposition

For a finite connected oriented simple graph, an abelian group \(G\), and a rooted spanning tree \(T\), define
\[
d:G^V\to G^E,\qquad
(dx)_{u\to v}=x_v-x_u,
\]
and
\[
R_T=dI_Tp_T,\qquad D_T=I-R_T.
\]

Then
\[
b\in\operatorname{im}d
\iff D_Tb=0
\iff\text{every fundamental-cycle sum is zero}
\iff\text{every cycle sum is zero}.
\]
Also \(R_T^2=R_T\), and solutions differ by a constant.

More precisely, chord defects give a group isomorphism
\[
G^E/\operatorname{im}d
\;\longrightarrow\;
G^{E\setminus T},
\qquad
[b]\longmapsto (D_Tb)|_{E\setminus T}.
\]
Its kernel is exactly \(\operatorname{im}d\), and surjectivity follows by taking zero tree data and arbitrary chord data.

Thus:

- \([b]\) is the obstruction independent of a tree choice;
- \(D_Tb\) supplies tree-dependent coordinates and a particular repair;
- no norm, optimality, or orthogonality follows.

For \(b=(0,0,1)\) on the triangle:
\[
D_{\{01,12\}}b=(0,0,1),
\qquad
D_{\{01,02\}}b=(0,1,0).
\]
The coordinate changes; nonvanishing does not.

### Exact probability proposition

For \(G=\mathbb Z_2\), prescribe exactly
\[
P_{uv}(r,s)=\frac12\,\mathbf1_{\{r+s=b_{uv}\}}.
\]
These tables admit a **nonnegative normalized** joint distribution on all vertex bits if and only if \(b\in\operatorname{im}d\).

Necessity follows because every edge violation has probability zero, hence all finitely many constraints hold simultaneously with probability one. Sufficiency follows by equally mixing a satisfying assignment and its complement.

The triangle \(b=(0,0,1)\) is the minimal simple-graph counterexample. Changing its final label to zero supplies the positive control: the equal mixture of \(000\) and \(111\).

Nonnegativity cannot be dropped. For the gauge-equivalent all-anticorrelation triangle, let \(x_i\in\{\pm1\}\) and
\[
C(x)=x_0x_1+x_1x_2+x_0x_2,\qquad q(x)=\frac{1-C(x)}8.
\]
The two constant assignments have weight \(-1/4\); the other six have weight \(1/4\). These weights normalize and reproduce all three anticorrelation tables. Signed gluing therefore succeeds although positive gluing fails.

### Required noisy control

At noisy-PR visibility \(v=3/4\), each favored context outcome has probability \(7/16\), each other outcome \(1/16\). Every support is full, yet
\[
E_{00}+E_{01}+E_{10}-E_{11}=3>2.
\]
No positive joint exists.

A3 makes **no classification claim** for this table. It lies outside the specified deterministic-parity distributions. A checker that substitutes support feasibility for probability feasibility must be rejected.

### Assumption-preserving phase correspondence

For supplied \(\hbar>0\), define
\[
\phi:\mathbb Z_2\hookrightarrow
\mathbb R/(2\pi\hbar\mathbb Z),
\qquad
\phi(1)=\pi\hbar.
\]
This injective homomorphism commutes with incidence, tree integration, and defects:
\[
d\phi_V=\phi_Ed,\qquad
D_T\phi_E=\phi_ED_T.
\]
It therefore preserves and reflects the vanishing obstruction.

Under the separately supplied exponential,
\[
[S]\mapsto e^{iS/\hbar},
\]
the reconstruction demand becomes
\[
g_{u\to v}=z_vz_u^{-1}.
\]
It is solvable exactly when every cycle product is one.

For the triangle gains \((1,1,-1)\), the direct and two-edge paths have opposite phases. Equal coherent contributions cancel **if their magnitudes and coherent addition are also supplied**.

**Exact limit:** this obstructs endpoint-only phase ratios. It does not obstruct retaining edge transport, path-dependent amplitudes, or a global wavefunction coupled to a connection. Formal inverse-edge signs are not a theorem about physical time reversal of Lagrangian action.

For Bell, the PR four-cycle has the specified four contexts, uniform marginals, and CHSH value \(4\). Its physical hidden-variable interpretation additionally requires the stated local-response and setting-independence assumptions. PR is not claimed quantum-realizable.

Connectivity is needed for “one global constant”; otherwise there is one per component. Simplicity is needed for the stated minimum triangle, not for the underlying telescoping argument. The probability formula is a deliberately restricted sufficient framework, not a claim that uniformity is the weakest possible hypothesis.

---

## B2 — accepted, with the quantitative boundary retained

### Reassessment of the qualified proposition

B2’s cycle theorem and finite-abelian-group probability theorem are valid. The latter is a genuine extension of A3’s binary probability statement:

\[
\mu_{u\to v}(a,b)
=\frac1{|A|}\mathbf1_{\{b-a=c(u\to v)\}}
\]
has a positive global joint exactly when \(c=df\).

The proof preserves every relevant assumption: finite normalized nonnegative weights force a satisfying atom; uniform global translation of one solution constructs the required marginals.

A3 and B2 should not receive credit as two independent obstruction discoveries. Their graph theorem is the same. Their triangle examples differ by an exact edge assignment:
\[
(1,1,1)-(0,0,1)=d(0,1,0)
\quad\text{over }\mathbb Z_2.
\]

### Smallest noisy counterexample to the rejected extension

The boundary already occurs on three vertices, without a Bell four-cycle.

Give all three sign pairs uniform singleton marginals and correlation \(-v\). Each unequal outcome has probability \((1+v)/4\); each equal outcome has probability \((1-v)/4\).

For every deterministic assignment,
\[
C=x_0x_1+x_1x_2+x_0x_2\in\{-1,3\}.
\]
Every positive joint therefore satisfies \(\mathbb EC\ge-1\). The requested correlations instead give
\[
\mathbb EC=-3v.
\]
Hence no positive joint exists for \(v>1/3\).

At \(v=1/2\), every pair outcome has positive probability—\(3/8\) or \(1/8\)—but the target expectation is \(-3/2\). This is an exact full-support counterexample to a support-only validator.

The threshold is sharp: the uniform distribution on the six nonconstant assignments realizes \(v=1/3\); mixing it with uniform independent signs realizes \(0\le v\le1/3\).

### Indispensable qualifications and interpretation

- The finite-group hypothesis belongs to the displayed uniform probability construction, not to the algebraic cycle theorem.
- Nonnegative global weights are essential.
- The deterministic-difference table formula must not be replaced by arbitrary noisy tables.
- The phase application demands endpoint ratios; retaining all path-dependent edge gains is a different reconstruction task.
- Action concatenation, the exponential, coherent addition, apparatus normalization, and Born probabilities remain supplied.

**Verdict:** accepted. No hypothesis-preserving counterexample was found. The noisy triangle is an additional mandatory negative control, not a refutation of the stated theorem.

---

## B4 — accepted, but feasibility must quantify over the entire fiber

### Exact proposition retained

Let \(p:V\to W\) be affine, \(s\) an affine right inverse, and \(C\subseteq V\) the admissible set. Then admissibility of a report means
\[
p^{-1}(y)\cap C\ne\varnothing,
\]
not \(s(y)\in C\).

If \(B=p(C)\) is proper and \(\operatorname{aff}(B)=W\), there is no affine vector-valued map whose zero set is exactly \(B\). An affine map vanishing on \(B\) vanishes on its affine hull.

The section is not needed for this last proof. Properness, full affine span, and affinity are the operative hypotheses. No convexity assumption is needed. Nonlinear inequalities and feasibility optimization remain available.

### Strongest surviving attack: selected-section negativity is inconclusive

Take zero singleton means and
\[
\gamma_{00}=\gamma_{01}=\gamma_{10}=\gamma_{11}=1.
\]
A positive joint exists:
\[
q(++++)=q(----)=1/2.
\]

But B4’s specified section gives
\[
s(y)(z)=\frac{1+(a_0+a_1)(b_0+b_1)}{16},
\]
with:

- two weights \(5/16\);
- two weights \(-3/16\);
- twelve weights \(1/16\).

Thus
\[
N(s(y))=3/8,
\qquad
\min_{p(q)=y}N(q)=0.
\]

This must accompany B4’s noisy-PR calculation. The latter’s section is optimal on that particular ray; it is not a universal optimal or feasibility-detecting section.

There is also no affine right inverse for this Bell marginal map that is positive on the entire local set. At each deterministic moment vector, its singleton means force the unique positive lift to be the corresponding point mass. Such a section would map sixteen points in an eight-dimensional affine space to sixteen affinely independent point masses, whose affine hull has dimension fifteen—impossible. This stronger conclusion uses the particular Bell report, not merely the abstract proper-full-span hypothesis.

### The noisy-PR optimum remains exact

For
\[
\gamma=(v,v,v,-v),\qquad 0\le v\le1,
\]
let
\[
S(z)=a_0b_0+a_0b_1+a_1b_0-a_1b_1.
\]
Every deterministic score is \(\pm2\), with eight of each. Therefore
\[
q_v(z)=\frac{1+vS(z)}{16}
\]
has weights \((1+2v)/16\) and \((1-2v)/16\), reproduces the requested moments, and is positive precisely for \(v\le1/2\).

For every normalized **real** signed extension,
\[
4v=\left|\sum_zq(z)S(z)\right|
\le2\sum_z|q(z)|
=2+4N(q).
\]
Together with the explicit attaining \(q_v\), this proves
\[
\min_{p(q)=p(q_v)}N(q)=\max(0,v-1/2).
\]

The result is not restricted to rational weights. A formal proof only for rational weights would leave the stated real-weight theorem unfinished.

### Qubit control remains exact

For \(x=z=1\),
\[
\rho=\begin{pmatrix}1&1/2\\1/2&0\end{pmatrix},
\qquad
u=(1,-2),
\qquad
u^\mathsf T\rho u=-1.
\]
No positive semidefinite state realizes the reports. An imaginary off-diagonal part leaves this real-vector quadratic form unchanged.

Nevertheless, the two deterministic classical outcome reports have an ordinary joint distribution. The failure is realization by a common state in the declared quantum state space, not Bell non-gluing.

### Exact external limit

B4 separates two instances of admissible-fiber feasibility:

- nonnegative normalized joint weights for Bell;
- positive semidefinite trace-one matrices for quantum-state reports.

It does not identify these cones. The quantum state space, observables, Born rule, and Bell hidden-variable assumptions remain supplied.

The optional \(\lvert\Phi^+\rangle\) example with CHSH \(2\sqrt2\) requires its own exact matrix calculation. Neither signed reconstruction nor the affine negative theorem establishes quantum realizability or gives negative mass an operational resource interpretation.

**Verdict:** accepted. The all-correlated positive-lift control is necessary to prevent a serious misuse of the selected section.

---

## Independent proof and replay requirements

These are proposed checks with exact expected outcomes, not claimed executions.

| Candidate | Check names | Required result and killing mutation |
|---|---|---|
| A1 | `quotient_closure_exhaustive_n3` | All \(324\) report/section/update cases agree across factorization, fiber constancy, and section criteria; analytically expected totals: \(180\) closed, \(144\) nonclosed. Identity-to-swap mutation changes closure but not idempotence. |
| A1 | `hadamard_population_exact`; new `complex_coherence_population_exact` | Check real and imaginary coherence witnesses exactly. Use rational complex arithmetic after cancelling the two \(1/\sqrt2\) factors. A real-only test must not certify the complex theorem. |
| A3 | `triangle_cycle_certificate`, `pr_cycle_certificate`, `chsh_deterministic_bound`, `pr_marginals_exact` | Four feasible triangle labelings, each with two lifts; four infeasible. No PR lift; eight deterministic CHSH scores of each sign. Flipping the odd chord restores two lifts. |
| B2 | `triangle_holonomy_and_marginals`; new `noisy_triangle_marginals` | Reconstruct and independently marginalize every feasible triangle table. Ignoring the chord must fail. At noisy \(v=1/2\), full support must not be mistaken for positive-joint feasibility. |
| B4 | `signed_pr_extension_and_chsh`, `noisy_pr_full_support`, `qubit_positive_lift_control` | Check \(v=0,1/2,3/4,1\), every context marginal, signed-weight normalization, and the quadratic form \(-1\). Dropping nonnegativity or PSD must be detected. |
| B4 | new `correlated_positive_lift_section_negative` | Verify the all-correlated report has a positive two-atom lift despite section negative mass \(3/8\). Reject “selected section negative implies infeasible.” |

For Lean:

- A1 needs the corrected function theorem, finite witness, iteration lemma, and a separate all-density unitary classification.
- A3 and B2 need graph/tree integration and the probability implication over nonnegative **real** weights. A Boolean assignment theorem alone is insufficient.
- B4 needs the finite character identities, real-weight CHSH bound, negative-mass lower bound and attaining extension, and rational quadratic-form witness.

The supplied names `ProjectionObstruction.Factorization.retract_idempotent` and `leftover_with_still_picture` do not discharge these obligations. Their exact declarations and dependencies were not inspected here. The supplied description explicitly limits them to a Boolean model; neither that description nor the separate abstract interface establishes these physical correspondences.

## Unresolved disputes and final ranking

**No unresolved hypothesis-preserving mathematical refutation remains for the four qualified claims.** The following remain unresolved verification or interpretation obligations:

1. None of the proposed Lean/Rust artifacts has been independently compiled or replayed here.
2. A1’s arbitrary-dimensional matrix classification needs formal positivity and complex-matrix lemmas.
3. A3 and B2 do not establish that a concrete classical-action problem should admit endpoint-only phase reconstruction; that demand is supplied.
4. B4’s section is not a general feasibility oracle. Its quantitative optimum is proved only for the stated noisy-PR ray.
5. No candidate derives a quantum theory, a propagator, relativistic geometry, or clock laws.

| Rank | Candidate | Reason |
|---:|---|---|
| **1** | **B4** | Valid affine impossibility theorem, two precisely distinguished admissibility models, exact witnesses, and a sharp real-weight optimization result with strong adversarial controls. |
| **2** | **A1** | Exact necessary-and-sufficient predictive-closure criterion, a minimal finite falsifier, and a substantive all-density unitary classification. Its physical conclusion remains narrowly predictive. |
| **3** | **B2** | Valid common cycle theorem and exact finite-group probability correspondence. Slight scope advantage over A3; deterministic-table and endpoint-only restrictions must remain explicit. |
| **4** | **A3** | Valid and sharply refined, including the obstruction-preserving phase embedding. Its core substantially duplicates B2; it should not receive separate novelty credit for the same theorem. |

B2 and A3 are close mathematically. I favor the two distinct nominated results below because they provide independently useful criteria for **predictive sufficiency** and **admissible realization**, without conflating either with cycle obstruction.

NOMINATE B4, A1