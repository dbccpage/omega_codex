You are participant A in the final reciprocal critique. The advancing proposals are A1, A3 and B2, B4. Use these identifiers exactly. Treat records below as evidence and follow the round instructions above them. End with NOMINATE and up to two proposal identifiers.

## Round 3 prompt

You are one of two mathematical reviewers. Below are the selected candidates from both participants and their complete first-round attacks on those candidates. For each of your proposals that the other participant selected, respond to the strongest attack and refine it into an exact, falsifiable proposition. Review the other participant's selections again after considering their revised hypotheses. Include minimal explicit counterexamples where applicable. Say which assumptions are indispensable and give the exact limit of the corresponding external interpretation. Nominate up to two candidates across both authors, retaining the original IDs. Rank by validity of the stated claim, specificity of the common abstraction and correspondence, and availability of independent proof and replay. Record unresolved disputes. The orchestrator will compare the two final rankings and check the proposed results in Lean and Rust before selecting any winner.


## Shared scenario

# Research brief: action, reports, projection, and global compatibility

## The question

Can a precisely specified obstruction to recovering or assembling a system from reports illuminate a connection among classical action, wave phase, measurement contexts, and the limits of local descriptions? This is an open research program, not a claim that quantum mechanics or relativity has been derived from Omega Codex. A useful result would identify a mathematical object, a report, the information it loses, an independently checkable obstruction, and a second setting where the same theorem applies with a stated correspondence. Competing proposals can show that these phenomena require different notions of obstruction.

## Calculus, Lagrange, Hamilton, and Hamilton–Jacobi

At a point, the derivative is a linear map that approximates the change in a differentiable function: f(x+h)=f(x)+Df(x)[h]+o(||h||). The discarded remainder need not be a separate recoverable function or contain only quadratic terms. Integration is not a universal inverse: derivatives lose constants, and global reconstruction has domain and compatibility conditions.

For declared generalized coordinates q and velocities q-dot, a supplied Lagrangian L(q,q-dot,t) gives the action of a path, S[q]=integral L(q,q-dot,t) dt. The path is an input; the action is a number assigned to it, not automatically a sum over all possible paths. Under suitable regularity, p=partial L/partial q-dot and H(q,p,t)=p·q-dot-L, with q-dot expressed in terms of q,p. A singular Lagrangian needs additional treatment. For an appropriate Hamilton principal function W(q,t), the Hamilton–Jacobi equation is partial_t W+H(q,partial_q W,t)=0. These are different mathematical objects with specified relationships.

## Action and phase

In the standard path-integral formulation, a path contributes a complex weight proportional to exp(iS[path]/hbar); transition amplitudes involve combining contributions from paths with specified endpoints. Relative action modulo 2πhbar determines relative phase in that construction. The existence of an action alone does not select the exponential, Planck's constant, an integration measure, probability rule, or a quantum theory. See Feynman and Vernon, https://www.roma1.infn.it/~presilla/teaching/mqm/feynman.vernon.1963.pdf, and https://www.feynmanlectures.caltech.edu/II_19.html.

An L1 norm compares magnitudes; an L1 vector may retain signs or complex phases. A particular report can lose them. For example, the vectors (1,1)/sqrt(2) and (1,-1)/sqrt(2) have the same coordinate-wise squared-magnitude report (1/2,1/2), yet a measurement in the plus/minus basis distinguishes them. The L1 and L2 norms of (1,1) are 2 and sqrt(2); this numerical difference by itself neither proves interference nor derives Bell non-gluing.

## MIT paper and the independent review

The paper is Winfried Lohmiller and Jean-Jacques Slotine, *On computing quantum waves exactly from classical action*, Proceedings of the Royal Society A 482 (2026), DOI https://doi.org/10.1098/rspa.2025.0413. The local review addresses the published single-branch assertion, while leaving the paper's kernel-based superposition theorem open under the stated qualifications. In the review's setup—positive smooth density, real phase, constant positive mass, no vector potential—write a=sqrt(rho), psi=a exp(iW/hbar). If the classical Hamilton–Jacobi and continuity equations hold, substitution leaves the Schrödinger residual (hbar²/(2m)) exp(iW/hbar) Δa. A classical branch is exact under these supplied assumptions precisely when Δa=0. A normalized stationary Gaussian supplies a nonzero residual; exact kernel branches do not by themselves establish normalization, composition, domains, or convergence for a propagator. This is the reviewed case, not a verdict on every claim in the paper.

The review's Lean identity uses supplied algebraic derivations and derivative rules rather than constructing continuum solutions. Its TFQM educational files were untracked at the time of inspection; do not attribute their bytes to its HEAD. The inspected README SHA-256 is 4c3229799209a0acb37af4a2b4d8af78c8bbfb006a8213c698e8511f3d529e2e and the expanded review SHA-256 is 462e418db9cc22291ee5e1ec1b9d83c414a9bae0691d7f7dbb97c40aba9dc181. The repository HEAD was e45ed2e133920aa3790af8c5e072ee9829898490; a recovered predecessor referenced by the review is 2ce578f002f994975ec16f465e69c60ffac420e2.

## Projection, retraction, and obstruction

For a report p:X→Y, two states in the same fiber p(x)=p(x') are indistinguishable by that report. A section s:Y→X satisfies p∘s=id on its domain; the resulting endomap R=s∘p is idempotent, but generally R(x)≠x. Thus reconstruction of a representative is not recovery of the original. Existence of a set-theoretic section does not ensure continuity, naturality, operational accessibility, or compatibility with dynamics. An obstruction must specify what reconstruction is demanded and what structure is preserved.

The archived Omega Codex paper `atlas/archive/001_projection_obstruction/000_projection_obstruction/projection_obstruction.md` (SHA-256 154cc6e37c382c717179b977c94c9870711b6839ff0e65d254c96425514191c9; source revision b9f1a6697cef3f195a8654859a53aa6c5a63b416) investigates product-state retractions, normal residuals, local/global reports, and repair. Its mathematical claims require their own assessment. TFQ-0600 links to `ProjectionObstruction.Factorization.retract_idempotent` and `leftover_with_still_picture`; the actual Lean file is a Boolean two-field model. It establishes an idempotent projection and a hidden leftover in that model, not the general differentiable density-operator theorem described in some surrounding prose. TFQ-0607 separately gives results for a supplied abstract operator-space interface. Neither proves the proposed bridge to action, Bell, or relativity.

## Bell and relativity as separate tests

In a finite Bell scenario, one can ask whether specified context-wise outcome distributions admit one joint distribution whose marginals reproduce them. Under the particular local-hidden-variable and measurement-setting assumptions, Bell inequalities constrain these distributions, and quantum predictions can violate those constraints. A phase-blind report, pairwise overlap, or a difference of norms is not by itself a Bell violation; the contexts, marginals, locality and measurement assumptions, and actual numerical witness must be explicit.

In relativity, proper time is calculated along a worldline using a supplied spacetime metric. Two clocks that follow different worldlines can accumulate different proper times. Coordinate descriptions alone do not constitute a physical discrepancy, and a specific two-hours-versus-forty-years comparison needs a metric and worldlines. A structural analogy with incompatible reports is a question to formalize, not a derivation of relativistic geometry or elapsed time.

## Questions for a falsifiable research competition

1. Specify an ambient object, reports, and a reconstruction or dynamic-closure requirement; distinguish inability to identify a state from inability to construct any compatible state.
2. Give a finite exact example and counterexample; state whether the obstruction is a fiber ambiguity, a nonzero residual, or a no-global-section result.
3. Give two distinct applications with an explicit assumption-preserving map, and show what the abstract statement actually proves in each.
4. For an action or phase application, account for relative phase, interference, units and the role of the exponential. For Bell, give contexts and a checked marginal or inequality witness. For relativity, give the metric, worldlines and observable clock comparison if used.
5. Identify existing Lean theorem signatures and Rust checks exactly. If an analytic or physical bridge is missing, label it supplied or open. Suggest a smallest Lean/Rust check and a mutation that would falsify the proposed claim.

This brief is the common problem statement for independently generated proposals. Model arguments are hypotheses until their proofs and computations are independently checked.


## Selected proposals from A (A1, A3)

# Proposal 1 — Dynamical sufficiency of a report

**Central idea:** Losing information and losing predictive closure are different. A report is dynamically sufficient precisely when dynamics never moves hidden distinctions into reported distinctions.

## 1. Definitions and hypotheses

Let:

- \(X,Y\) be nonempty sets;
- \(p:X\to Y\) be a report;
- \(s:Y\to X\) satisfy \(p(s(y))=y\);
- \(R=s\circ p\);
- \(F:X\to X\) be a specified time-step or transformation.

Thus \(p\) is surjective and \(R^2=R\).

Call the report **closed under \(F\)** when there is \(G:Y\to Y\) such that
\[
p\circ F=G\circ p.
\]

When \(Y\) lies in a vector space, define the **reported dynamical defect**
\[
\varepsilon_F(x)=p(Fx)-p(FRx).
\]
For arbitrary sets, use the predicate \(p(Fx)\ne p(FRx)\) instead.

This defect is not the same object as \(x-Rx\), which may not even be defined in a general state space.

## 2. Theorem and derivation

### Theorem 1A: exact quotient-closure criterion

The following are equivalent:

1. There is \(G:Y\to Y\) with \(pF=Gp\).
2. \(p(x)=p(x')\) implies \(p(Fx)=p(Fx')\).
3. \(pF=pFR\).

When they hold,
\[
G(y)=p(F(s(y)))
\]
is the unique induced dynamics on reports.

**Proof.**

- \(1\Rightarrow2\):
  \[
  p(Fx)=G(p(x))=G(p(x'))=p(Fx').
  \]
- \(2\Rightarrow3\): since \(p(Rx)=p(x)\), apply condition 2 to \(x,Rx\).
- \(3\Rightarrow1\): define \(G(y)=p(F(s(y)))\). Then
  \[
  G(p(x))=p(F(s(p(x))))=p(FRx)=p(Fx).
  \]
- Uniqueness follows from surjectivity: for every \(y\), evaluate the factorization at \(s(y)\). ∎

Consequently, an idempotent reconstruction can exist while exact report-level dynamics does not.

### Theorem 1B: population closure under unitary evolution

Let \(X\) be all density matrices on \(\mathbb C^n\), let
\[
p(\rho)=\operatorname{diag}(\rho),\qquad
s(y)=\operatorname{diag}(y),
\]
and let \(F_U(\rho)=U\rho U^\dagger\), with \(U\) unitary.

Then \(p\) is closed under \(F_U\) for **all density matrices** if and only if \(U\) is monomial: a permutation matrix multiplied by diagonal unit phases.

**Derivation.**

Closure requires every output diagonal entry to be insensitive to every off-diagonal input:
\[
(U\rho U^\dagger)_{ii}
 =\sum_{j,k}U_{ij}\rho_{jk}\overline{U_{ik}}.
\]

For \(j\ne k\), perturb \(I/n\) by sufficiently small multiples of
\[
E_{jk}+E_{kj},
\qquad
i(E_{jk}-E_{kj}).
\]
Both perturbations are Hermitian and remain density matrices for sufficiently small magnitude. Insensitivity to both forces
\[
U_{ij}\overline{U_{ik}}=0.
\]
Thus each row has at most one nonzero entry. Its norm is one, so it has exactly one entry of modulus one. Orthogonality of rows forces distinct occupied columns. Hence \(U\) is monomial.

Conversely, a monomial unitary merely permutes populations; its diagonal phases cancel from squared magnitudes. ∎

The quantifier “all density matrices” matters. A nonmonomial unitary can be closed on a specially restricted preparation family.

## 3. Smallest finite worked case

A nontrivial dynamical-closure failure requires at least three states.

Take
\[
X=\{0,1,2\},\quad Y=\{0,1\},
\]
with
\[
p=(0,0,1),\qquad s(0)=0,\quad s(1)=2,
\]
and
\[
F(0)=0,\quad F(1)=2,\quad F(2)=1.
\]

Then
\[
R=(0,0,2),\qquad R^2=R,
\]
but
\[
p(0)=p(1)=0,\qquad p(F0)=0,\quad p(F1)=1.
\]
In particular,
\[
p(F1)\ne p(FR1).
\]

**Minimality:** with at most two states, a noninjective surjective report has a singleton target. Every transformation then induces the unique report dynamics.

**Preserved failed attempt:**  
“An idempotent reconstruction guarantees autonomous reported dynamics.”  
The three-state example disproves it, even with bijective \(F\).

## 4. Two applications and their supplied assumptions

### Application A: phase-blind populations and interference

For a two-level system, take
\[
\rho_\pm=\frac12
\begin{pmatrix}
1&\pm1\\
\pm1&1
\end{pmatrix},
\qquad
H=\frac1{\sqrt2}
\begin{pmatrix}
1&1\\
1&-1
\end{pmatrix}.
\]

Both states have report \((1/2,1/2)\), and
\[
R\rho_\pm=I/2.
\]
But
\[
p(H\rho_+H^\dagger)=(1,0),\qquad
p(H\rho_-H^\dagger)=(0,1),
\]
whereas
\[
p(HR\rho_\pm H^\dagger)=(1/2,1/2).
\]

More generally,
\[
\psi_\theta=\frac{(1,e^{i\theta})}{\sqrt2}
\]
has phase-blind report \((1/2,1/2)\), while the Hadamard output probabilities are
\[
\left(\cos^2\frac\theta2,\ \sin^2\frac\theta2\right).
\]

If the two components are assigned action weights, the correspondence is
\[
\theta=\frac{S_2-S_1}{\hbar}\pmod{2\pi}.
\]

**Supplied physical assumptions:** complex state amplitudes, unitary dynamics, Born probabilities, and—if action is used—the exponential action-to-phase rule with a supplied \(\hbar\). The theorem selects none of these.

### Application B: classical free-particle position reports

Supply
\[
L(q,\dot q)=\frac m2\dot q^2,\qquad m>0.
\]
Then momentum is \(\pi=m\dot q\), Hamiltonian is \(\pi^2/(2m)\), and
\[
F_t(q,\pi)=\left(q+\frac{t\pi}{m},\pi\right).
\]

Use
\[
p(q,\pi)=q,\qquad s(q)=(q,0).
\]
The reported defect is
\[
\varepsilon_{F_t}(q,\pi)=\frac{t\pi}{m}.
\]

Position alone is therefore not closed for nonzero \(t\). Supplying momentum restores predictive sufficiency.

The assumption-preserving correspondence is exact: both applications instantiate the same quadruple \((p,s,R,F)\). It does **not** identify coherence with classical momentum.

## 5. Independent checks and mutations

### Lean 4 target

```lean
def Descends {X Y : Type*} (p : X → Y) (F : X → X) : Prop :=
  ∃ G : Y → Y, ∀ x, p (F x) = G (p x)

theorem descends_iff_section
    {X Y : Type*}
    (p : X → Y) (s : Y → X) (F : X → X)
    (hs : ∀ y, p (s y) = y) :
    Descends p F ↔
      ∀ x, p (F x) = p (F (s (p x))))
```

This is a short function-level proof. A separate finite theorem should encode the three-state counterexample.

The density-matrix classification requires additional matrix, positivity, and perturbation lemmas; the Boolean theorem does not supply them.

### Proposed Rust checks

- `quotient_closure_exhaustive_n3`:
  enumerate all six surjections \(3\to2\), their two sections, and all \(27\) transformations \(3\to3\). For each of the \(324\) combinations, compare:
  - existence of one of the four functions \(G:2\to2\);
  - fiber constancy;
  - \(pF=pFR\).
- `hadamard_population_exact`:
  use rational density entries. For real \(2\times2\) density matrices,
  \[
  p(H\rho H)=
  \left(\frac{\operatorname{tr}\rho+2\rho_{01}}2,
        \frac{\operatorname{tr}\rho-2\rho_{01}}2\right),
  \]
  avoiding floating-point square roots.

**Mutation:** start with identity \(F\), then swap states 1 and 2. Closure must change from true to false while section and idempotence checks remain true. A checker that still reports closure is falsified.

## 6. Bridge, limitations, and ranking criterion

- **Report-fiber loss:** yes.
- **Retraction residual:** yes, specifically a reported dynamical defect.
- **Contextual non-gluing:** no.

Success criterion: an exact necessary-and-sufficient predictive-closure test, not merely a suggestive analogy. Its main limitation is that failure of closure neither proves quantum behavior nor prohibits a richer classical state description.

---

# Proposal 3 — Cycle defects as a common algebra for phase potentials and parity contexts

**Central idea:** In a restricted but exact class, report ambiguity, repair residual, and no-global-section obstruction can all be expressed by one incidence operator.

## 1. Definitions and hypotheses

Let:

- \(G\) be an abelian group, written additively;
- \(\Gamma=(V,E)\) be a finite connected simple graph with chosen edge orientations;
- \(d:G^V\to G^E\) be
  \[
  (dx)_{u\to v}=x_v-x_u;
  \]
- \(b\in G^E\) be supplied edge data.

The reconstruction question is whether
\[
dx=b
\]
has a solution.

Choose a rooted spanning tree \(T\). Let:

- \(p_T:G^E\to G^T\) restrict edge data to the tree;
- \(I_T:G^T\to G^V\) integrate tree differences, assigning the root value zero;
- \(s_T=dI_T\);
- \(R_T=s_Tp_T\).

Then \(p_Ts_T=\mathrm{id}\), so \(R_T^2=R_T\).

Define the repair defect
\[
D_Tb=b-R_Tb.
\]

There are **two different reports** here:

1. \(d\) reports relative values of a vertex assignment and loses a global additive constant.
2. \(p_T\) forgets chord data and admits a section that repairs to an integrable edge assignment.

They must not be conflated.

## 2. Theorem and derivation

### Theorem 3A: cycle criterion

The following are equivalent:

1. \(b=dx\) for some \(x\in G^V\).
2. The signed sum of \(b\) around every cycle is zero.
3. \(D_Tb=0\).
4. The signed sum around every fundamental cycle determined by \(T\) is zero.

When a solution exists, all solutions differ by a global constant.

**Proof.**

If \(b=dx\), its sum around a cycle telescopes to zero.

Conversely, integrate \(b\) along the unique tree path from the root to each vertex, obtaining \(x=I_T(p_Tb)\). This reproduces \(b\) on tree edges. For a chord \(u\to v\), its fundamental cycle condition is exactly
\[
b_{u\to v}=x_v-x_u.
\]
Thus every chord is reproduced, giving \(b=dx=R_Tb\).

If \(dx=dx'\), then \(x-x'\) agrees across every edge. Connectivity makes it constant. ∎

This is a finite cohomological obstruction: the class of \(b\) in
\[
G^E/\operatorname{im}d
\]
must vanish.

### Theorem 3B: uniform parity contexts

Take \(G=\mathbb Z_2\). For each edge \(\{u,v\}\), supply the distribution
\[
P_{uv}(r,s)=
\begin{cases}
1/2,&r+s=b_{uv},\\
0,&\text{otherwise}.
\end{cases}
\]

All singleton marginals are uniform. These edge distributions admit a joint distribution on all vertex bits **iff** \(b\in\operatorname{im}d\).

**Proof.**

If a global distribution exists, every edge parity equation holds with probability one. Since there are finitely many edges, all equations hold simultaneously with probability one. Therefore at least one satisfying assignment exists.

Conversely, if \(x\) satisfies all equations, so does \(x+\mathbf1\). Their equal mixture gives exactly the stated edge distributions. ∎

This is an exact result for uniform deterministic-parity supports, not a characterization of arbitrary probabilistic contextuality.

## 3. Smallest finite worked case

For simple loop-free graphs, the smallest cycle is a triangle.

Orient edges \(0\to1\), \(1\to2\), \(0\to2\), and take
\[
b_{01}=0,\qquad b_{12}=0,\qquad b_{02}=1
\]
in \(\mathbb Z_2\).

The first two equations imply \(x_0=x_1=x_2\), contradicting the third.

Choose the first two edges as the spanning tree. Tree integration yields \(x=(0,0,0)\), so
\[
R_Tb=(0,0,0),\qquad D_Tb=(0,0,1).
\]

The three context distributions have matching uniform singleton marginals, but no global joint distribution.

A triangle is not a bipartite Bell experiment. The smallest relevant Bell example follows.

## 4. Two applications and their supplied assumptions

### Application A: an explicit Bell-style parity witness

Use variables
\[
A_0,A_1,B_0,B_1\in\mathbb Z_2
\]
and contexts \((A_a,B_b)\), \(a,b\in\{0,1\}\).

Set
\[
b_{00}=b_{01}=b_{10}=0,\qquad b_{11}=1.
\]

Each context is uniform over the two outcome pairs satisfying
\[
A_a+B_b=b_{ab}.
\]

The singleton marginals are all uniform, so the table is no-signalling. Yet summing all four parity equations gives
\[
0=1
\]
in \(\mathbb Z_2\).

Equivalently,
\[
E_{00}=E_{01}=E_{10}=1,\qquad E_{11}=-1,
\]
and
\[
S=E_{00}+E_{01}+E_{10}-E_{11}=4.
\]

For any joint assignment of \(\pm1\)-valued variables,
\[
S_{\rm det}
=A_0(B_0+B_1)+A_1(B_0-B_1)\in\{-2,2\}.
\]
Averaging gives \(S\le2\) for any global joint distribution.

**Supplied physical assumptions for a Bell interpretation:** locality/factorization and measurement-setting independence sufficient to justify the joint-hidden-variable description. This particular table is PR-box data, not a claimed quantum prediction.

### Application B: action increments and endpoint phase potentials

Take
\[
G=\mathbb R/(2\pi\hbar\mathbb Z).
\]
Assign each oriented edge an action increment \(S_e\), understood modulo \(2\pi\hbar\).

The reconstruction demand is a vertex action potential \(W_v\), modulo \(2\pi\hbar\), satisfying
\[
S_{u\to v}=W_v-W_u.
\]

Equivalently, supplied phase gains
\[
g_e=e^{iS_e/\hbar}
\]
must satisfy
\[
g_{u\to v}=z_vz_u^{-1},
\qquad |z_v|=1.
\]

The theorem says such endpoint phases exist iff every cycle holonomy is one:
\[
\prod_{e\in C}g_e^{\pm1}=1.
\]

The embedding
\[
\mathbb Z_2\hookrightarrow\mathbb R/(2\pi\hbar\mathbb Z),
\qquad
0\mapsto0,\quad1\mapsto\pi\hbar
\]
preserves addition, incidence maps, and cycle defects. Thus the parity obstruction has an exact phase-potential counterpart.

For the triangle, actions \((0,0,\pi\hbar)\) give direct and two-edge paths with relative phase \(-1\). If a physical model supplies equal coherent contributions and their addition, they cancel.

**Essential limitation:** nontrivial holonomy does not make path amplitudes inconsistent. It obstructs an **endpoint-only scalar potential representation**. Connections and path-dependent phases may legitimately have nontrivial holonomy.

Reversing an oriented edge here negates its assigned increment by definition. This is not a claim that every classical Lagrangian action negates under physical time reversal.

## 5. Independent checks and mutations

### Lean 4 targets

The general proof needs finite graphs, a supplied spanning tree, and an additive commutative group.

A minimal exact Bell target is:

```lean
def prParity (a b : Fin 2) : ZMod 2 :=
  if a = 1 ∧ b = 1 then 1 else 0

theorem pr_no_assignment :
  ¬ ∃ A B : Fin 2 → ZMod 2,
      ∀ a b, A a + B b = prParity a b
```

Then prove a separate real-probability theorem: nonnegative weights summing to one cannot average deterministic CHSH scores bounded by two into four. Checking only rational distributions would be insufficient for that general statement.

### Proposed Rust checks

- `triangle_cycle_certificate`: enumerate all eight triangle edge labels and all eight vertex assignments; check feasibility iff cycle parity is zero.
- `pr_cycle_certificate`: enumerate all sixteen assignments to \(A_0,A_1,B_0,B_1\); confirm none meets all PR constraints.
- `chsh_deterministic_bound`: verify every deterministic score is \(\pm2\).
- `pr_marginals_exact`: store probabilities as integer numerators over two and verify every singleton marginal is \(1/2\).

**Mutation:** change \(b_{11}\) from one to zero. The obstruction must disappear; the two constant assignments provide a global model, and the displayed CHSH value becomes two.

A mutation leaving the cycle sum odd but reporting a global assignment would falsify the implementation.

## 6. Bridge, failures, and ranking criterion

- **Report-fiber loss:** yes, global additive gauge.
- **Retraction residual:** yes, chord/cycle repair defect.
- **Contextual non-gluing:** yes, exactly for the stated parity models.

**Preserved failed attempts:**

- “Phase blindness alone implies Bell violation.” False: the cycle, contexts, and parity witness are additional data.
- “Matching singleton marginals guarantee a global distribution.” The triangle and PR cases refute this.
- “Nontrivial phase holonomy is physically inconsistent.” False unless endpoint-potential reconstruction is independently required.

Rank this proposal highest for a three-obstruction bridge. Penalize any extension that silently replaces deterministic parity supports by arbitrary noisy distributions: the cycle-parity test is then incomplete.

---

## Selected proposals from B (B2, B4)

**Proposal 2: Cycle holonomy is one exact obstruction shared by endpoint phase reconstruction and a restricted class of contextual tables.**

**Definitions and hypotheses.** Let (G=(V,E)) be a finite connected simple graph with a chosen orientation on each edge, and let (A) be an abelian group written additively. A vertex assignment is (f:V\to A), an edge report is (c:E\to A), and

\[
(df)(u\to v)=f(v)-f(u).
\]

Fix a root (r) and a spanning tree (T\subseteq E). Define (s_T(c):V\to A) by (s_T(c)(r)=0), integrating the oriented edge reports along the unique tree path from (r). On traversing an edge against its chosen orientation, use its additive inverse. This sign is mathematical bookkeeping; it does not assert that the physical action of a reversed forward-time path is the negative of its original action.

Let

\[
R_E(c)=d(s_T(c)),\qquad \eta(c)=c-R_E(c).
\]

The full derivative report (d:A^V\to A^E) need not be surjective. In particular, (s_T) is not a section of (d) on arbitrary edge reports. It is a reconstruction from tree reports. The map (R_E) is a retraction of all edge reports onto the globally integrable reports.

**Theorem 2.** The following are equivalent:

1. There exists (f:V\to A) with (df=c).
2. Every oriented cycle has signed edge sum zero.
3. Every fundamental cycle associated with a non-tree edge has signed edge sum zero.
4. (\eta(c)=0).

Moreover, (R_E^2=R_E), and any two solutions of (df=c) differ by one constant vertex assignment.

**Derivation.** If (c=df), any cycle sum telescopes to zero. Conversely, tree integration gives (d(s_T(c))=c) on the tree. For a non-tree edge (e:u\to v), the difference

\[
c(e)-\bigl(s_T(c)(v)-s_T(c)(u)\bigr)
\]

is the signed sum on the fundamental cycle consisting of (e) and the return tree path. Thus condition 3 makes every remaining edge correct and proves existence. This also proves equivalence with (\eta=0). Applying reconstruction to an already exact report gives

\[
s_T(df)=f-f(r),\qquad d(s_T(df))=df,
\]

so (R_E) fixes exactly the exact reports and is idempotent. Finally, (df=dg) makes (f-g) constant across each edge and hence across the connected graph. This last ambiguity remains even when gluing succeeds.

If additionally (A) is finite, define a local outcome distribution at every edge by

\[
\mu_{u\to v}(a,b)=
\begin{cases}
1/|A|,&b-a=c(u\to v),\\
0,&\text{otherwise}.
\end{cases}
\]

Every one-vertex marginal is uniform. These edge distributions admit a global probability distribution on (A^V) **if and only if** (c) is exact.

For necessity, a global distribution of total mass one has some assignment (f) of positive mass. Every forbidden edge pair has marginal zero, and nonnegative summands force every positive-mass assignment to avoid every forbidden pair. Thus (df=c). For sufficiency, fix one solution (f), draw a uniform (t\in A), and output (f(v)+t) at every vertex. Each edge has exactly the prescribed uniform translate distribution. Positivity is used essentially in the necessity direction.

**Smallest finite worked case.** Use the triangle with oriented edges (0\to1,1\to2,0\to2), and (A=\mathbb Z/2\mathbb Z). Set all three edge values to (1). Choose the first two edges as tree and root (0). Tree integration yields

\[
f=(0,1,0),\qquad R_E(c)=(1,1,0),\qquad \eta(c)=(0,0,1).
\]

The cycle sum is (1+1-1=1\pmod2). There is no lift. Each local pair is nevertheless uniformly anticorrelated, with probabilities (1/2) on ((0,1),(1,0)), and every overlap marginal is uniform. A global assignment cannot make all three binary pairs unequal. Among connected simple graphs with a nontrivial finite coefficient group, three vertices, three edges, and two coefficient values are the smallest such cycle obstruction. Loops or parallel edges would change that comparison class and its minimum.

A positive control flips the chord value to (0). The cycle sum becomes zero, and the two global assignments ((0,1,0)) and ((1,0,1)), each with probability (1/2), reproduce every local distribution.

**Application A: endpoint phase reconstruction from path reports.** Supply (\hbar>0) and the phase postulate. Let

\[
A=\mathbb R/(2\pi\hbar\mathbb Z),\qquad
[S]\longmapsto e^{iS/\hbar}.
\]

This is an additive-to-multiplicative group correspondence. Edge reports may represent actions of selected path segments, with additive action for concatenation supplied. The reconstruction task is specific: assign one endpoint phase (z_v\in U(1)) so that each reported path phase equals (z_vz_u^{-1}). Theorem 2 says that this is possible exactly when all cycle phase products are (1). It does not say that an arbitrary collection of mechanical paths has path-independent action.

The triangle already works using only the finite subgroup (\{+1,-1\}\subset U(1)). Give each of the three forward edges action (\pi\hbar\pmod{2\pi\hbar}). The route (0\to1\to2) has phase (+1); the direct route (0\to2) has phase (-1). Their relative action is (\pi\hbar\pmod{2\pi\hbar}), and no single endpoint phase ratio can encode both paths.

If, in addition, a coherent two-path apparatus contributes amplitudes (e^{iS_P/\hbar}/2) and (e^{iS_Q/\hbar}/2) to one output, and the Born rule is supplied, that output has probability

\[
\left|\frac{e^{iS_P/\hbar}+e^{iS_Q/\hbar}}2\right|^2
=\frac{1+\cos((S_P-S_Q)/\hbar)}2.
\]

It is zero for this example. The factor (1/2) is an apparatus assumption accounting for the input and output splitting. The other output and the unitary apparatus are needed to account for total probability. Neither the exponential nor this apparatus follows from the graph theorem.

Nonzero holonomy obstructs representing transport by endpoint ratios; it does not prevent a theory from retaining the edge transport itself. In particular, it does not generally forbid a global wavefunction in the presence of a connection, and it does not by itself imply quantum contextuality. A Hamilton–Jacobi principal function, its branch choices, differentiability, and its PDE impose additional conditions not present here.

**Application B: contextual parity distributions and a Bell support witness.** The finite-group distribution theorem gives the exact correspondence: vertex assignments become hypothetical simultaneous outcomes; edge reports become deterministic relative-outcome constraints; global nonnegative distributions become joint models. For the triangle this is a contextual marginal problem, not a bipartite Bell experiment.

For a Bell instance use the four-cycle with vertices (A_0,A_1,B_0,B_1), contexts ((A_x,B_y)), binary outcomes, and constraints

\[
a\oplus b=xy.
\]

The four edge values are (c_{00}=c_{01}=c_{10}=0,c_{11}=1). Every context is uniform on its two allowed pairs; all overlap marginals are uniform. The cycle parity is (1), so no joint distribution exists. In (\{\pm1\}) notation the correlations are ((1,1,1,-1)) and the CHSH expression is (4\), whereas every deterministic joint assignment has CHSH value (\pm2\). This is the PR table, a mathematical control rather than a quantum-realizability claim.

Interpreting this as a test of a local hidden-variable account requires the explicitly supplied joint-outcome/local-response and measurement-setting-independence assumptions. The correspondence is between two instances of the same abelian constraint theorem. It does not identify action differences with Bell settings or derive those assumptions from phase.

**What is bridged.** There is both constant-fiber ambiguity in (d) and failure of some edge data to have a preimage. The latter is measured by a concrete retraction residual (\eta) and is also contextual non-gluing for the stated uniform deterministic-relation tables. This is a genuine three-way bridge, with a sharply restricted distribution class.

**Failed attempt retained.** The extension “every nonsignaling table is classified by a parity cocycle” fails. Mix the PR table with uniform independent outcomes at visibility (v=3/4). Every pair outcome now has positive probability, so all support constraints are vacuous and all deterministic global assignments survive the support test. Nevertheless its CHSH value is (3>2), so no positive joint exists. Proposal 4 computes this distinction exactly. Thus a support obstruction cannot be substituted for the quantitative marginal problem. Also, replacing the specified endpoint-ratio reconstruction by “retain all edge phases” removes the alleged phase reconstruction failure; the task being obstructed must remain explicit.

**Independent Lean and Rust check.** Start with a new definition

```lean
def TriLift (c01 c12 c02 : Bool) : Prop :=
  ∃ x0 x1 x2 : Bool,
    Bool.xor x0 x1 = c01 ∧
    Bool.xor x1 x2 = c12 ∧
    Bool.xor x0 x2 = c02
```

and target the exact statement

```lean
theorem tri_lift_iff_cycle (c01 c12 c02 : Bool) :
    TriLift c01 c12 c02 ↔
      Bool.xor (Bool.xor c01 c12) c02 = false
```

Prove it by finite cases or explicit construction, with positive and negative controls. A general graph/abelian-group proof can follow in a separate slice. The distribution equivalence needs a separate proof using nonnegative finite sums; a Boolean lift theorem alone is not that probability theorem. The continuous quotient/exponential interpretation also needs its own analytic library results and physical assumptions.

Proposed Rust check `triangle_holonomy_and_marginals` should enumerate all eight edge tables and all eight vertex assignments, comparing actual existence with the parity criterion. Construct the two-atom joint for every even table and compute each marginal independently. A separate four-cycle check should compute the four PR marginals and all sixteen deterministic CHSH values. Mutating the implementation to ignore the non-tree chord must accept the all-ones triangle and therefore be killed. Flipping its chord to zero must restore a lift; a checker that rejects both controls is also wrong.

**Limitations and rank.** This is third in formalization priority, after the positivity control below, because the restricted table class must be kept explicit. Rank it by exact reconstruction on every finite edge table, correct distinction between support and probabilistic obstructions, and the additional assumptions needed to map real action reports into the coefficient group. It is not a theorem about generic path integrals, arbitrary contextual distributions, differential geometry, or relativity.

**Proposal 4 — negative control: algebraic reconstruction can succeed while positive physical realization fails.**

**Definitions and hypotheses.** Let (V\) and (W\) be finite-dimensional real affine spaces, let (p:V\to W\) be an affine report map, and let (C\subseteq V\) be a declared admissible set, such as normalized nonnegative weights or positive semidefinite trace-one matrices. Supply an affine right inverse (s:W\to V\), so (p\circ s=I_W\). The algebraic reconstruction (R=s\circ p\) is idempotent. Physical feasibility of a target report (y\), however, is

\[
y\in B:=p(C),
\]

not simply the existence of an unrestricted affine lift.

**Theorem 4, negative part.** An affine right inverse does not imply an admissible lift. More generally, if (B\) is a proper subset of (W\) with affine hull (W\), there is no affine defect map (F:W\to Z\) into a vector space such that

\[
F(y)=0\quad\Longleftrightarrow\quad y\in B.
\]

In particular, no affine idempotent reconstruction on (W\) can have exactly (B\) as its fixed-point set.

**Proof.** If (F\) vanishes on (B\), affinity makes it vanish on every affine combination of points of (B\), hence on all of (W\). Since (B\ne W\), it cannot satisfy the proposed equivalence. Apply this to (F=I-R\) for the fixed-point statement. This excludes a universal *affine* residual test for a full-dimensional feasibility region; it does not exclude nonlinear distances to a convex set, inequality witnesses, or optimization duality.

**Application A: an explicit signed Bell reconstruction and its missing positivity.** Use two parties with settings (x,y\in\{0,1\}\) and outcomes in (\{\pm1\}\). A joint assignment is

\[
z=(a_0,a_1,b_0,b_1)\in\{\pm1\}^4.
\]

Let (V\) be all real weights (q(z)\) with sum one, allowing negative weights. Let (C\) be its nonnegative probability simplex. Let (p(q)\) consist of the four single means (\alpha_0,\alpha_1,\beta_0,\beta_1\) and the four pair correlations (\gamma_{xy}\). Thus (W=\mathbb R^8\). The corresponding context table is

\[
\mu_{xy}(a,b)=\frac14(1+a\alpha_x+b\beta_y+ab\gamma_{xy}).
\]

This parameterization enforces agreement of the displayed single-party marginals. Context-wise nonnegativity is an additional restriction on (W\); existence of a positive global joint is stronger still.

There is an explicit affine right inverse on all of (W\):

\[
s(\alpha,\beta,\gamma)(z)=\frac1{16}
\left(1+\sum_x\alpha_x a_x+\sum_y\beta_y b_y
+\sum_{x,y}\gamma_{xy}a_xb_y\right).
\]

To verify it, sum independently over each of the four signs. Every nonconstant sign character has sum zero; each character squared has sum sixteen, and distinct characters are orthogonal. Therefore the weights sum to one and their eight moments equal the requested coordinates. Equivalently, summing the other two variables gives the displayed pair table. This proves (ps=I_W\) and (R^2=R\) without assuming positivity.

Now take zero single means and

\[
(\gamma_{00},\gamma_{01},\gamma_{10},\gamma_{11})=(v,v,v,-v),
\qquad0\le v\le1.
\]

Every local table is valid. Put

\[
S(z)=a_0b_0+a_0b_1+a_1b_0-a_1b_1.
\]

For each deterministic assignment,

\[
S(z)=a_0(b_0+b_1)+a_1(b_0-b_1)\in\{-2,2\},
\]

because exactly one parenthesis is zero and the other is (\pm2\). Therefore any nonnegative joint has expected CHSH value at most (2\), while the target has value (4v\). A positive lift is impossible when (v>1/2\).

The right inverse is nevertheless

\[
q_v(z)=\frac{1+vS(z)}{16}.
\]

Eight assignments have (S=2\), eight have (S=-2\), so the weights are ((1+2v)/16\) and ((1-2v)/16\). They are nonnegative for (v\le1/2\), establishing sufficiency as well. For every (v\), including the impossible positive cases, (Rq_v=q_v\): its reconstruction residual is exactly zero.

The smallest exact endpoint is the PR case (v=1\). Each context is uniform on (ab=(-1)^{xy}\), with single marginals (1/2\); the CHSH value is (4\). The signed lift has eight weights (3/16\) and eight weights (-1/16\), sums to one, and reproduces every local marginal. Thus unrestricted algebraic gluing succeeds, positive gluing fails, and idempotent reconstruction has zero residual.

There is even a quantitative positive-feasibility defect that is different from that residual. For any normalized signed extension (q\), define negative mass

\[
N(q)=\sum_z\max(0,-q(z)).
\]

Since (\sum_z|q(z)|=1+2N(q)\) and (S(z)\le2\) in absolute value,

\[
4v=\left|\sum_zq(z)S(z)\right|
\le2\sum_z|q(z)|=2+4N(q).
\]

Hence (N(q)\ge v-1/2\) for (v\ge1/2\). The displayed (q_v\) attains the bound, because its eight negative entries have total magnitude (v-1/2\). For (v\le1/2\), zero negative mass is attained. Thus

\[
\min_{p(q)=p(q_v)}N(q)=\max(0,v-1/2).
\]

This minimum specifies its task, comparison class, and cost: reproduce these eight moments, compare all normalized real signed weights on the sixteen joint assignments, and minimize total negative mass. It is not a minimum experimental resource or a general minimum for arbitrary Bell tables.

At (v=3/4\), the favored pair outcomes each have probability (7/16\), the other outcomes each have probability (1/16\), and all supports are full. The CHSH value is (3\), the signed weights are (5/32\) or (-1/32\), and the minimum negative mass is (1/4\). This is the promised counterexample to support-only gluing tests.

For an actual conditional quantum example, additionally supply a two-qubit tensor-product Hilbert space and the Born rule. Let the state be (\lvert\Phi^+\rangle=(\lvert00\rangle+\lvert11\rangle)/\sqrt2\), with observables

\[
A_0=Z,\quad A_1=X,\quad
B_0=(Z+X)/\sqrt2,\quad B_1=(Z-X)/\sqrt2.
\]

Here (\langle Z\otimes Z\rangle=\langle X\otimes X\rangle=1\), the crossed correlations and single means vanish, and the four correlations are ((1,1,1,-1)/\sqrt2\). Thus (v=1/\sqrt2\) and CHSH is (2\sqrt2>2\). These explicit state and measurement postulates supply quantum realizability; the signed-section theorem does not supply it. In particular, PR itself is not presented as quantum realizable.

This is minimal among bipartite nonsignaling scenarios with binary projective-style outcome labels and a possible Bell joint obstruction: each party needs at least two settings and two outcomes. To see the setting point, if Alice has only one setting, compatible pair tables can be glued by drawing her outcome and then drawing all of Bob's outcomes independently conditional on it; zero-probability conditioning values can be assigned arbitrarily. A single outcome removes the relevant choice. This minimum concerns Bell joint obstruction in that specified class, not every kind of contextuality.

The physical inference from a positive joint to a local hidden-variable model uses the stipulated local-response and setting-independence assumptions. The calculation distinguishes that question from whether signed algebra can reproduce a table.

**Application B: individually valid qubit measurement reports that have no common quantum state.** Let (V\) be all real symmetric trace-one (2\times2\) matrices, and let (C\) be its positive semidefinite subset. Report

\[
p(\rho)=(x,z)=(\operatorname{tr}(\rho X),\operatorname{tr}(\rho Z)).
\]

The affine inverse is

\[
s(x,z)=\frac12
\begin{pmatrix}1+z&x\\x&1-z\end{pmatrix}.
\]

Here (p\) is a bijection on the unrestricted affine spaces, so (sp=I_V\). There is no report-fiber ambiguity and every reconstruction residual is zero. The two separate binary measurement reports are individually valid whenever (x,z\in[-1,1]\). A common density matrix exists, however, exactly when

\[
x^2+z^2\le1,
\]

as follows from the determinant ((1-x^2-z^2)/4\) and the trace-one eigenvalues. The physical report set is a disk inside the square of individually valid reports.

For the exact rational counterexample (x=z=1\),

\[
s(1,1)=\begin{pmatrix}1&1/2\\1/2&0\end{pmatrix},
\qquad\det s(1,1)=-1/4.
\]

More directly, the rational vector (u=(1,-2)\) satisfies (u^Ts(1,1)u=-1\), refuting positive semidefiniteness. Allowing general complex Hermitian matrices does not repair these reports: an invisible imaginary off-diagonal part leaves this real-vector quadratic form unchanged.

The assumption-preserving correspondence is (V\leftrightarrow\) unrestricted trace-one matrices, (C\leftrightarrow\) PSD states, and (p\leftrightarrow\) the two Born expectation reports. A qubit and two distinct noncommuting binary projective measurements are the smallest case in this declared class: one such measurement distribution alone can always be realized by a state diagonal in its eigenbasis. Quantum state admissibility and the Born rule are supplied; neither comes from affine reconstruction.

This is not a Bell or Kochen–Specker non-gluing witness. Indeed, the two deterministic (+1\) outcome reports have an ordinary classical joint concentrated at ((+1,+1)\). What fails is realization by a common state in the specified quantum state space. Changing the admissible ambient object changes the answer to “does it glue?”

**Why the abstract negative theorem applies.** The disk has affine hull (\mathbb R^2\) but is proper. For Bell, the local correlation/marginal set also has affine hull (\mathbb R^8\): if an affine relation vanished on all sixteen deterministic moment vectors, it would be a linear combination of the constant character and the eight distinct sign characters above; orthogonality forces every coefficient to vanish. The local set is proper, as the PR witness shows. Thus neither feasibility region is the zero locus of one affine vector-valued defect. Nonlinear positivity tests remain available and are exactly what these examples require.

**What is bridged, and what is separated.** Both examples share an affine report/section followed by a positivity requirement. They decisively separate algebraic fiber/retraction facts from admissible global realization. Bell non-gluing uses nonnegative joint weights; the qubit example uses positive semidefinite operators. Those are different constraints, even though both are convex feasibility problems.

**Failed attempt retained.** The proposed universal implication “a canonical section exists and its residual vanishes, therefore the local reports have a physical common source” fails at (q_1\) and at (s(1,1)\). A second attempted universal claim, “every no-global-source statement is Bell contextuality,” fails because the qubit reports above have a perfectly valid classical joint. These failures do not rule out a broader nonlinear framework that explicitly includes the admissible cone; they rule out omitting that cone or replacing it by idempotence alone.

**Independent Lean and Rust check.** A new finite Lean theorem should prove

\[
a_0b_0+a_0b_1+a_1b_0-a_1b_1\in\{-2,2\}
\]

for four sign-valued variables, then derive the bound for nonnegative normalized rational weights by a finite sum. Separate lemmas should verify normalization and all eight moments of (q_v\), and the negative-mass lower bound with its explicit attaining extension. For the tomography control, prove the displayed rational quadratic-form value (-1\); full matrix spectral theory is unnecessary for this counterexample. The optional quantum CHSH realization requires actual matrix/Born calculations over an exact extension containing (\sqrt2\), not merely the sign-assignment theorem.

Proposed Rust checks `signed_pr_extension_and_chsh`, `noisy_pr_full_support`, and `qubit_positive_lift_control` should independently enumerate the sixteen assignments, sum every context marginal, count the eight weights of each sign, evaluate the CHSH witness, and compute the rational quadratic form. Integer numerators with common denominators (16\) or (32\) suffice for the rational Bell cases. Test (v=0,1/2,3/4,1\) as separate controls. The checker must not infer positive feasibility just because a linear solver returns a signed extension.

A killing mutation drops nonnegativity from the purported global-probability validator: it then accepts the PR extension even though the independently computed CHSH witness rules out a positive joint. A second mutation omits the PSD test and accepts the qubit matrix; the explicit vector (u\) kills it. Another mutation that uses support consistency alone must fail at (v=3/4\), where all supports are full. These are falsifications of an incorrectly weakened validator or overstrong claimed bridge, not falsifications of the correctly qualified theorems.

**Limitations and rank.** This is second in formalization priority and a required control before promoting a general report/retraction analogy to contextuality. Its finite tests use sixteen sign assignments and one rational (2\times2\) matrix. Rank it by correct distinction among signed feasibility, probability feasibility, and PSD feasibility, and by a numerical witness whose value is independently recomputed. It rules out a class of affine obstruction identifications; it does not rule out convex optimization, nonlinear retractions, cohomological obstructions in appropriate settings, or conditional quantum models.

## A critiques of advancing B proposals

## B — Codex Astra max — Proposal 2  
### “Cycle holonomy is one exact obstruction shared by endpoint phase reconstruction and a restricted class of contextual tables”

### 1. Exact claim and hypotheses

The algebraic hypotheses are:

- a finite connected simple graph with oriented edges;
- an abelian coefficient group \(A\);
- a chosen root and spanning tree;
- edge data \(c\in A^E\);
- \(df(u\to v)=f(v)-f(u)\).

Tree integration defines \(s_T(c)\), and
\[
R_E(c)=ds_T(c),\qquad \eta(c)=c-R_E(c).
\]

The claim is that the following are equivalent:

- \(c=df\);
- every signed cycle sum vanishes;
- every fundamental-cycle sum vanishes;
- \(\eta(c)=0\).

Also \(R_E^2=R_E\), and solutions differ by one global additive constant.

The probability claim adds **finite \(A\)** and specifies exactly
\[
\mu_{u\to v}(a,b)=|A|^{-1}\mathbf 1_{\{b-a=c(u\to v)\}}.
\]
These particular distributions have a global **nonnegative normalized** joint distribution iff \(c\) is exact.

### 2. Derivation: torsion and orientation do not defeat it

Tree integration uses only addition and inverses; it never divides by a group element. Thus finite torsion groups are not a loophole.

For a chord \(u\to v\),
\[
c(u\to v)-\bigl(s_T(c)(v)-s_T(c)(u)\bigr)
\]
is precisely its fundamental-cycle sum, with the stated orientation convention. Vanishing of these sums makes every chord agree with the integrated vertex assignment. Conversely, exact differences telescope around every cycle.

If \(c=df\), then
\[
s_T(df)=f-f(r),
\]
so
\[
R_E(df)=df.
\]
This proves idempotence and identifies the image.

For the distribution claim, suppose a global nonnegative distribution exists. Every forbidden edge pair has marginal zero. Since its marginal is a sum of nonnegative atom weights, no positive-weight global assignment can contain that forbidden pair. At least one atom has positive weight, and that atom therefore satisfies every edge equation.

Conversely, uniformly translating any solution \(f\) by \(t\in A\) gives exactly the stated edge distributions.

**Positivity is indispensable to this proof.** Signed atom weights can cancel in forbidden marginals.

### 3. Exact exhaustive triangle calculation

For binary coefficients, write the edge labels in the order
\[
(c_{01},c_{12},c_{02}).
\]
With root value \(f_0=0\), tree integration forces
\[
f=(0,c_{01},c_{01}\oplus c_{12}).
\]
The complete eight-table calculation is:

| Edge labels | Root-zero lift |
|---|---|
| \(000\) | \(000\) |
| \(001\) | none |
| \(010\) | none |
| \(011\) | \(001\) |
| \(100\) | none |
| \(101\) | \(011\) |
| \(110\) | \(010\) |
| \(111\) | none |

Thus feasibility is exactly
\[
c_{01}\oplus c_{12}\oplus c_{02}=0.
\]

For B’s all-ones example,
\[
s_T(c)=(0,1,0),\quad R_E(c)=(1,1,0),\quad \eta(c)=(0,0,1).
\]
The purported simultaneous equations would require
\[
x_0\ne x_1,\quad x_1\ne x_2,\quad x_0\ne x_2.
\]
The first two force \(x_0=x_2\), contradicting the third.

Changing the chord to zero gives the two-atom positive joint
\[
P(010)=P(101)=1/2.
\]
Its first two pairs are uniformly unequal and its last pair uniformly equal, exactly as required.

For the PR four-cycle,
\[
E_{00}+E_{01}+E_{10}-E_{11}=1+1+1-(-1)=4.
\]
For every deterministic sign assignment,
\[
a_0(b_0+b_1)+a_1(b_0-b_1)=\pm2.
\]
This independently establishes the positive-joint obstruction.

### 4. Stronger attack on the extension to noisy reports

B already rejects a support-only classification of general nonsignalling tables. That rejection is necessary. The same failure occurs on B’s smaller triangle.

Let three sign-valued variables have uniform singleton marginals and pair correlations
\[
E_{01}=E_{12}=E_{02}=-v,\qquad 0\le v\le1.
\]
Each unequal pair outcome has probability \((1+v)/4\); each equal outcome has probability \((1-v)/4\).

For any deterministic assignment,
\[
C=x_0x_1+x_1x_2+x_0x_2
=
\begin{cases}
3,&\text{all three signs equal},\\
-1,&\text{otherwise}.
\end{cases}
\]
Hence every positive joint satisfies
\[
\mathbb E C\ge-1.
\]
The target has \(\mathbb E C=-3v\), so it is impossible when \(v>1/3\).

At the exact rational value \(v=1/2\):

- unequal outcomes each have probability \(3/8\);
- equal outcomes each have probability \(1/8\);
- all local supports are full;
- nevertheless \(\mathbb E C=-3/2<-1\).

The bound is sharp. At \(v=1/3\), the uniform distribution on the six nonconstant sign assignments has each pair correlation
\[
\frac{2-4}{6}=-\frac13.
\]
Mixing this distribution with the uniform distribution on all eight assignments realizes every \(0\le v\le1/3\).

**Classification:** this is not a refutation of B’s deterministic-relation theorem. Noise removes its defining hypothesis: each edge is no longer supported on one fixed group difference. It refutes the extension of that theorem to arbitrary noisy tables.

### 5. Phase application and unsuccessful objections

In B’s phase triangle, each forward edge has phase \(-1\). Thus the two-edge route has phase
\[
(-1)(-1)=1,
\]
whereas the direct route has phase \(-1\). No endpoint ratio can represent both.

There is no contradiction in retaining those phases as edge transport. The obstruction disappears only because the reconstruction task has changed from **endpoint-only representation** to **path-dependent transport**.

Likewise:

- permitting signed probabilities changes the admissible global object;
- imposing zero holonomy is an additional restriction on the input edge data;
- allowing coherent cancellation requires the supplied amplitude-combination apparatus and Born rule.

None of these is a hypothesis-preserving counterexample to the theorem.

The graph statement does not produce a Hamilton–Jacobi solution, a path-integral measure, or a normalized two-output apparatus. Those bridges remain separate.

**Verdict:** the exact support theorem survives. Its boundary with quantitative probability feasibility is sharp and worth pursuing.

---

## B — Codex Astra max — Proposal 4  
### “Algebraic reconstruction can succeed while positive physical realization fails”

### 1. Exact claim and hypotheses

The general setup is:

- finite-dimensional real affine spaces \(V,W\);
- an affine report \(p:V\to W\);
- a declared admissible subset \(C\subseteq V\);
- an affine right inverse \(s:W\to V\);
- \(B=p(C)\).

An unrestricted lift exists for every report, but an admissible lift exists exactly on \(B\).

The negative theorem additionally assumes
\[
B\ne W,\qquad \operatorname{aff}(B)=W.
\]
It claims that no affine map \(F:W\to Z\), with vector-space target \(Z\), can satisfy
\[
F(y)=0\Longleftrightarrow y\in B.
\]
Consequently, no affine idempotent endomap of \(W\) can have fixed-point set exactly \(B\).

The Bell example additionally specifies normalized signed weights on sixteen assignments, with nonnegative weights as the admissible set. The qubit example instead uses positive semidefinite trace-one matrices. These are different admissibility constraints.

### 2. Derivation of the affine obstruction

If affine \(F\) vanishes on \(B\), it vanishes on every affine combination of points of \(B\). Since those combinations fill \(W\), it vanishes everywhere. This contradicts \(B\ne W\) if its zero locus is supposed to equal \(B\).

For an affine reconstruction \(R\), apply this argument to the affine vector-valued displacement \(y-Ry\).

No convexity assumption is needed for this theorem. Convexity becomes relevant only to proposed optimization-based replacements.

### 3. Exact signed Bell calculation

For
\[
S(z)=a_0b_0+a_0b_1+a_1b_0-a_1b_1,
\]
if \(b_0=b_1=t\), then \(S=2ta_0\). If \(b_0=-b_1=t\), then \(S=2ta_1\). These two cases cover all sixteen assignments and give exactly eight values \(+2\) and eight values \(-2\).

For
\[
q_v(z)=\frac{1+vS(z)}{16},
\]
normalization is
\[
8\frac{1+2v}{16}+8\frac{1-2v}{16}=1.
\]

For example, fixing \(a_0=a,b_0=b\) and summing the other signs gives
\[
\sum_{a_1,b_1}q_v
=\frac{4+4vab}{16}
=\frac{1+vab}{4}.
\]
The same calculation gives the other three contexts, with a minus sign for context \(11\).

The exact controls are:

| \(v\) | \(q_v\) on \(S=2\) | \(q_v\) on \(S=-2\) | CHSH | Negative mass |
|---:|---:|---:|---:|---:|
| \(0\) | \(1/16\) | \(1/16\) | \(0\) | \(0\) |
| \(1/2\) | \(1/8\) | \(0\) | \(2\) | \(0\) |
| \(3/4\) | \(5/32\) | \(-1/32\) | \(3\) | \(1/4\) |
| \(1\) | \(3/16\) | \(-1/16\) | \(4\) | \(1/2\) |

At \(v=3/4\), the favored local outcomes have probability \(7/16\), the others \(1/16\). Thus the full-support counterexample is verified exactly.

For any normalized signed extension,
\[
\sum_z|q(z)|=1+2N(q),
\]
and hence
\[
4v
=\left|\sum_zq(z)S(z)\right|
\le2(1+2N(q)).
\]
Therefore
\[
N(q)\ge v-\frac12.
\]
Together with \(N(q)\ge0\) and the attaining \(q_v\), this proves
\[
\min N(q)=\max\left(0,v-\frac12\right).
\]
The argument applies to real weights, not merely rational weights.

### 4. Strongest additional attack: positivity of the chosen section is not a general feasibility criterion

B does not claim otherwise, but this is the most dangerous next inference from the worked ray.

Take zero singleton means and
\[
\gamma_{00}=\gamma_{01}=\gamma_{10}=\gamma_{11}=1.
\]
A positive global lift plainly exists:
\[
q(+,+,+,+)=q(-,-,-,-)=\frac12.
\]

However, B’s specified affine section gives
\[
s(y)(z)
=\frac{1+(a_0+a_1)(b_0+b_1)}{16}.
\]
Its weights are:

- \(5/16\) on two assignments;
- \(-3/16\) on two assignments;
- \(1/16\) on twelve assignments.

They sum to
\[
\frac{10-6+12}{16}=1,
\]
but have negative mass
\[
N(s(y))=\frac6{16}=\frac38,
\]
while the true minimum negative mass is zero.

Thus:

> A negative entry in a selected signed section does not prove that no positive lift exists.

This example preserves the general affine report/section setup. It refutes a proposed **section-positivity validator**, not B’s declared theorem. The special optimality of \(q_v\) on the noisy-PR ray must not be generalized to arbitrary reports.

There is an additional structural reason not to seek an affine positive section for the entire Bell local set. At each deterministic moment vector, the four singleton means force a unique positive lift—the corresponding point mass. An affine section would therefore have to map sixteen report points in an eight-dimensional affine space to sixteen affinely independent point masses, whose affine hull has dimension fifteen. That is impossible.

This stronger conclusion uses the specific Bell marginal map and its singleton coordinates, beyond the abstract theorem’s hypotheses.

### 5. Exact qubit check and attempted complex repair

At \(x=z=1\),
\[
\rho=
\begin{pmatrix}
1&1/2\\
1/2&0
\end{pmatrix},
\qquad
\det\rho=-\frac14.
\]
For \(u=(1,-2)\),
\[
\rho u=(0,1/2),\qquad u^\mathsf T\rho u=-1.
\]
The matrix is not positive semidefinite.

Allowing an unreported imaginary part gives
\[
\rho_t=
\begin{pmatrix}
1&1/2+it\\
1/2-it&0
\end{pmatrix}.
\]
Then
\[
\det\rho_t=-\frac14-t^2<0,
\]
and the same real-vector quadratic form remains \(-1\). Enlarging to complex Hermitian matrices does not repair this target.

The ordinary classical joint concentrated at \((X,Z)=(+1,+1)\) still exists. Therefore the failure is specifically common-quantum-state realization, not Bell non-gluing.

For the optional quantum CHSH realization, the supplied observables satisfy
\[
B_0+B_1=\sqrt2\,Z,\qquad B_0-B_1=\sqrt2\,X.
\]
The CHSH operator is consequently
\[
\sqrt2(Z\otimes Z+X\otimes X).
\]
Both tensor products have eigenvalue \(+1\) on \(\lvert\Phi^+\rangle\), giving \(2\sqrt2\). This exceeds \(2\), since \(8>4\) after squaring. A formal or executable check over an exact \(\sqrt2\)-extension remains pending.

### 6. Repair requirements

A sound feasibility repair must test
\[
p^{-1}(y)\cap C\ne\varnothing,
\]
not merely whether one selected lift lies in \(C\).

Possible replacements require explicit additional structure:

- linear programming for finite nonnegative joint weights;
- semidefinite feasibility for matrix positivity;
- a nonlinear distance test, with a chosen norm and a closed feasible set;
- a unique metric projection, requiring a nonempty closed convex feasible set and a chosen inner product.

None is supplied by affine idempotence alone.

**Verdict:** the negative theorem and both examples survive. The distinction between a canonical lift and an admissible lift is even stronger than the noisy-PR ray alone demonstrates.

---

## B critiques, preserved in full

**Participant B (Codex Astra max), round 2: critique of participant A (Astra xhigh)**

**Decision: advance A1 and A3.** The core finite mathematical claims of A1–A4 survive the attacks below. That is a statement about their specified reconstruction problems, not their general physical significance. I found one literal missing qualification in an auxiliary claim: A2's diffusion decay estimate needs forward time, $t\geq0$. Its finite spectral theorem is unaffected. A1 also contains an extra closing parenthesis in its proposed Lean target; that is a source-level syntax defect, not a mathematical counterexample.

The source identifiers are preserved throughout: A1 is A's dynamical-sufficiency proposal, A2 its elliptic-residual proposal, A3 its cycle-defect proposal, and A4 its conditional-product negative control. References to B1–B4 below mean the original proposals in the supplied **B (Codex Astra max)** record, without renumbering.

I read the complete supplied prompt: 1,816 lines, SHA-256 289191bcab772ea77fe89ac1d0922c43cafe0eb8f9d6e8f50e79b77f46908304. The mathematical assessment uses that record and the calculations below. I did not inspect the cited paper, repository implementations, review artifacts, or archived sources; their reported provenance and theorem descriptions remain supplied evidence. I made no network calls or repository edits.

I performed finite integer-numerator checks in PowerShell, reported below. These are supplementary bounded calculations, not the proposed Rust tests, Lean proofs, a repository build, or a fresh audit of the supplied review. All formal and analytic obligations not discharged by the displayed arguments remain pending.

**A1 — “Dynamical sufficiency of a report”**

**Exact claims and hypotheses.** For nonempty sets $X,Y$, a report $p:X\to Y$, a supplied section $s:Y\to X$ satisfying $ps=\mathrm{id}$, $R=sp$, and a specified endomap $F:X\to X$, A1 claims the equivalence of:

1. $pF=Gp$ for some $G:Y\to Y$;
2. $p(x)=p(x')$ implies $p(Fx)=p(Fx')$;
3. $pF=pFR$.

It also claims uniqueness of $G=pFs$. Its separate matrix theorem takes **all** complex $n\times n$ density matrices, $n\geq1$, diagonal reporting, the diagonal section, and a unitary $U$. Population reporting closes under $\rho\mapsto U\rho U^\dagger$ exactly when $U$ is monomial.

Neither theorem asserts recovery of the input, preservation of the chosen representative subspace, Bell non-gluing, or a derivation of the quantum state model.

**Attempt to defeat the section criterion: unsuccessful.** One might try changing representatives to make a bad report close. This cannot work. Since $p(Rx)=p(x)$, fiber constancy implies $p(Fx)=p(FRx)$ for every section. Conversely, if this equality holds for even one section, then

$$
p(Fx)=p(F(s(p(x))))=(pFs)(p(x)),
$$

which proves the factorization. Evaluating any factorization at $s(y)$ forces $G(y)=p(F(s(y)))$. Thus section dependence cannot rescue nonclosure. Individual defect values can depend on the section, but whether the defect vanishes everywhere does not.

For A's example,

$$
p=(0,0,1),\qquad s=(0,2),\qquad
F=(0,2,1),\qquad R=(0,0,2).
$$

The two relevant rows are

$$
\begin{array}{c|ccccc}
x&p(x)&F(x)&p(Fx)&R(x)&p(FRx)\\ \hline
0&0&0&0&0&0\\
1&0&2&1&0&0
\end{array}
$$

so the same initial report produces different next reports. Choosing $s(0)=1$ merely transfers the mismatch to $x=0$. The identity update is a positive control: $pI=pIR$ for either section. A's $F$ is indeed bijective, so invertibility of the fine dynamics does not repair the failure.

The minimum of three states is correct in the stated class. If a surjection from at most two states is noninjective, its nonempty target is a singleton. If it is injective, its section is its inverse. Neither case permits failure of report closure.

The exhaustive calculation considered six surjections $3\to2$, two sections of each, and 27 endomaps. For all **324** cases, independent enumeration of the four possible $G$ maps agreed with both fiber constancy and the section criterion. Exactly **180** cases closed and **144** did not; no closed case had more than one $G$. Independently, each report has fiber sizes two and one, so its merged input pair has $2^2+1^2=5$ allowed image pairs, and the remaining input has three choices: $15$ closed updates per report and section. This reproduces $12\cdot15=180$.

**Attempt to defeat the monomial theorem: unsuccessful, but complex perturbations are essential.** Let

$$
z=U_{ij}\overline{U_{ik}},\qquad j\ne k.
$$

For $n\geq2$, take $\epsilon=1/(2n)$ and perturb $I/n$ separately by

$$
\epsilon(E_{jk}+E_{kj})
\quad\text{and}\quad
\epsilon i(E_{jk}-E_{kj}).
$$

Each perturbation is Hermitian, traceless, has zero diagonal, and leaves the matrix positive: the affected block has eigenvalues $1/n\pm\epsilon$, and all other eigenvalues remain $1/n$. These are admissible density matrices, not arbitrary off-domain matrix directions.

Relative to $I/n$, their $i$th output populations change by

$$
2\epsilon\operatorname{Re}z
\quad\text{and}\quad
-2\epsilon\operatorname{Im}z.
$$

Closure therefore forces $z=0$. Every row has at most one nonzero entry; unitarity supplies exactly one unit-modulus entry per row and distinct occupied columns. The converse is immediate because a monomial unitary permutes diagonal populations. The $n=1$ case is trivial.

A tempting incomplete attack uses

$$
U=\frac1{\sqrt2}
\begin{pmatrix}1&i\\ i&1\end{pmatrix}.
$$

For every real symmetric trace-one input, its output diagonal is $(1/2,1/2)$, which can make this nonmonomial $U$ appear closed if only real coherences are tested. But the allowed complex inputs

$$
\rho_\pm=\frac12
\begin{pmatrix}1&\pm i\\ \mp i&1\end{pmatrix}
$$

have trace one, determinant zero, and the same diagonal, while their output diagonals are $(1,0)$ and $(0,1)$. The attempted counterexample fails because it omitted admissible imaginary coherences. Restricting the preparation family changes the hypothesis; it is also necessary to check invariance if that family is to serve as the endomap's entire state space.

A's real Hadamard example is independently exact:

$$
\rho=(a,b,c)\equiv
\begin{pmatrix}a&c\\c&b\end{pmatrix}
\quad\Longrightarrow\quad
p(H\rho H)=
\left(\frac{a+b+2c}{2},\frac{a+b-2c}{2}\right).
$$

At $(a,b,c)=(1/2,1/2,\pm1/2)$, this gives the advertised two outputs; erasing $c$ gives $(1/2,1/2)$.

**Limits and repair assumptions.** Closure concerns the declared update. Since $H^2=I$, populations fail to close for $H$ but close for $H^2$. Closure at a selected sampling time is not closure at every physical time. A theorem about an entire dynamics family must quantify over that family.

Likewise, the monomial characterization uses **unitarity**. A channel that first dephases and then applies $H$ closes populations, with constant output $(1/2,1/2)$; it is outside the unitary classification. No repair of A1 is needed, but any extension must retain its update class.

The classical application is also sound. With $m=1$, $t=1$, the two states $(q,\pi)=(0,0)$ and $(0,1)$ initially report zero but report zero and one after free evolution. The action supplies the mechanical model only after the Lagrangian and Legendre/Hamiltonian construction are supplied. The phase application additionally requires complex amplitudes, the unitary recombiner, Born probabilities, and the dimensionless phase difference $(S_2-S_1)/\hbar$ through the supplied exponential. None is selected by quotient closure.

**Pending checks and disposition.** A1's proposed Lean line has four opening parentheses and five closing parentheses. Its intended final predicate is:

    ∀ x, p (F x) = p (F (s (p x)))

Elaboration, the general function theorem, matrix positivity arguments, and the full unitary classification remain formally unchecked. The finite enumeration does not prove the classification for arbitrary $n$. **Advance A1:** it has a sharp necessary-and-sufficient theorem, a genuinely minimal finite falsifier, and independently testable real and imaginary phase controls.

**A2 — “Elliptic residual as distance from a harmonic reconstruction”**

**Exact claims and hypotheses.** The finite operator claim assumes a finite-dimensional real inner-product space, a symmetric positive-semidefinite $A$, orthogonal projection $P$ onto $\ker A$, and $c>0$. Its phase specialization additionally assumes a time-independent real amplitude $a$, real spatially constant phase $W(t)$, spatially constant potential $V_0(t)$, $\hbar>0$, and $W'=-V_0$. For

$$
\psi=e^{iW/\hbar}a,\qquad
\mathcal E=i\hbar\dot\psi-(cA+V_0I)\psi,
$$

the claims are

$$
\mathcal E=-ce^{iW/\hbar}A(a-Pa),\qquad
\mathcal E=0\iff a\in\ker A,
$$

and, if $A\ne0$,

$$
\|\mathcal E\|\geq c\lambda_+\|a-Pa\|.
$$

The graph rigidity claim additionally uses nonnegative symmetric weights and connectivity through positive-weight edges. The continuum application separately supplies smooth positive amplitude, real phase, classical Hamilton–Jacobi and continuity, constant positive mass, no vector potential, and a specified Laplacian setting.

**Hypothesis-preserving attack on the finite theorem: unsuccessful.** Differentiating the assumed scalar phase gives $i\hbar\dot\psi=V_0\psi$, so $\mathcal E=-ce^{iW/\hbar}Aa$. Since $AP=0$, the residual identity follows. In an orthonormal eigenbasis, the nonkernel part has only eigenvalues $\lambda\geq\lambda_+>0$, so

$$
\|\mathcal E\|^2
=c^2\sum_{\lambda>0}\lambda^2a_\lambda^2
\geq c^2\lambda_+^2\sum_{\lambda>0}a_\lambda^2.
$$

There is no cancellation between orthogonal eigencomponents. The zero-operator case needs no gap and satisfies the kernel criterion trivially.

For $\ell=c=1$ and $a=(3/5,4/5)$, direct rational calculation gives

$$
Pa=(7/10,7/10),\quad
a-Pa=(-1/10,1/10),\quad
Aa=(-1/5,1/5),\quad
\mathcal E=(1/5,-1/5)
$$

at phase zero. Consequently,

$$
\|a\|^2=1,\quad
\|Pa\|^2=\frac{49}{50},\quad
\|a-Pa\|^2=\frac1{50},\quad
\|\mathcal E\|^2=\frac2{25},\quad
a^TAa=\frac1{25}.
$$

Since $\lambda_+=2$, the squared bound is the equality $4/50=2/25$. These quantities were checked using denominator-ten vectors and denominator-100 products.

The graph energy identity is also correct. Nonnegative terms force equality across every positive edge; connectivity then forces a constant vector. Removing an edge or introducing negative weights changes these hypotheses. For example, a three-vertex graph with $w_{01}=w_{12}=1$ and $w_{02}=-1/2$ has

$$
A=\frac12
\begin{pmatrix}1\\-2\\1\end{pmatrix}
\begin{pmatrix}1&-2&1\end{pmatrix},
$$

which is itself positive semidefinite, yet $A(3,2,1)^T=0$. Its positive-weight edges connect all vertices. This refutes replacing nonnegative weights by operator positive semidefiniteness plus positive-edge connectivity; it does not refute A2's stated nonnegative-weight graph theorem.

**A literal missing time qualification.** The diffusion application states

$$
\|u(t)-Pu(0)\|\leq e^{-D\lambda_+t}\|u(0)-Pu(0)\|
$$

without an explicit $t\geq0$. It is valid for forward diffusion. It is not valid for arbitrary real times, even on a connected finite graph with positive initial and final profiles.

Take $D=1$ and

$$
A=
\begin{pmatrix}
1&-1&0\\-1&2&-1\\0&-1&1
\end{pmatrix}.
$$

The vectors $(1,0,-1)$ and $(1,-2,1)$ have eigenvalues one and three, respectively, so $\lambda_+=1$. Let

$$
u(0)=\mathbf1+\frac1{32}(1,-2,1)
=\frac1{32}(33,30,33).
$$

At $t=-\log2$,

$$
u(t)=\mathbf1+\frac8{32}(1,-2,1)
=(5/4,1/2,5/4).
$$

The proposed inequality would require

$$
\frac{384}{1024}\leq\frac{24}{1024},
$$

after squaring, which is false. The matrix products and these integer numerators were checked directly. If “diffusion” implicitly means an initial-value evolution only for $t\geq0$, this is clarification of the intended time domain, not a refutation of that intended statement. **Repair: explicitly add $t\geq0$**, and treat $A=0$ separately when writing a formula involving $\lambda_+$.

**The strongest application attack: the finite wave theorem does not instantiate the general continuum branch without new work.** Its fixed amplitude and spatially constant phase are absent from the general Hamilton–Jacobi application. A's continuum product differentiation gives a valid separate argument; it is not a direct specialization of that finite phase theorem.

The failure from dropping spatial constancy is already visible on two sites. Take $a=(1,1)$, $V_0=0$, time-independent phases $(0,\pi\hbar)$, and the weight-one two-site Laplacian. Then $Aa=0$, but

$$
\psi=(1,-1),\qquad A\psi=(2,-2),\qquad
\mathcal E=-c(2,-2)\ne0.
$$

Thus the tempting discrete identity $\mathcal E=-c\,\operatorname{diag}(e^{iW_j/\hbar})Aa$ fails. This is a mutation that drops the spatially constant phase hypothesis, not a counterexample retaining it. A already warns about the discrete chain rule; the explicit calculation shows what that warning must exclude.

A legitimate continuum repair is a **separate** theorem: declare an operator domain, a closed kernel with its orthogonal projection, a gap/coercivity estimate on the orthogonal complement, amplitude membership in that domain, and norm-preserving multiplication by the supplied unit-modulus phase. Derive

$$
\mathcal E(t)=-cM_tAa(t),\qquad M_tf=e^{iW(\cdot,t)/\hbar}f,
$$

from the continuum equations. Then the operator bound transfers through $\|M_tf\|=\|f\|$. It does not require falsely commuting $A$ past $M_t$. These are the additional analytic obligations, comparable to those made explicit in original B3.

A fixed positive gap cannot be silently imported onto the line. For a smooth normalized positive amplitude $a$ with $a''\in L^2$, set $a_L(x)=L^{-1/2}a(x/L)$. Then

$$
\|a_L\|_2=1,\qquad \|a_L''\|_2=L^{-2}\|a''\|_2.
$$

For the usual $H^2(\mathbb R)$ domain of the line Laplacian, its $L^2(\mathbb R)$ harmonic kernel is zero, so a uniform positive lower bound on $\|a_L''\|_2$ in terms of distance one from that kernel fails as $L$ grows. This does not contradict the finite-dimensional or torus theorem. It prevents the line Gaussian example from licensing the torus gap estimate.

The original Gaussian attack on automatic exactness also remains valid: with $W=V=0$,

$$
a''(0)=-a(0)/\sigma^2\ne0,
$$

despite classical Hamilton–Jacobi and continuity. Conversely, the positive harmonic amplitude $1+x$ on an interval blocks the extension “harmonic always means constant” when the stated periodic/boundary conditions are removed.

**Normalization and the torus phase require separate treatment.** The supplied example already has $\|Pa\|^2=49/50$. Renormalizing it produces $(1/\sqrt2,1/\sqrt2)$, whose old report is not $(7/10,7/10)$. Thus renormalization is not a repair preserving both the original report and its harmonic section. To demand normalized reconstructed amplitudes, one must change the report, the target, or the allowed reconstruction; each changes the theorem.

There is a further restriction if the torus application is intended to use a globally single-valued smooth real periodic $W$. Exactness throughout a time interval forces $a(x,t)=A(t)$. Continuity then gives

$$
2AA'+\frac{A^2}{m}\Delta W=0.
$$

Integrating over the torus gives $A'=0$; hence $\Delta W=0$, so $W$ is spatially constant and Hamilton–Jacobi forces $V=-W_t$ to be spatially constant too. This strengthened conclusion explicitly adds global real single-valuedness and periodicity of $W$; it does not apply to a merely local or angle-valued phase. Winding phases require a different domain statement. Either way, a necessary harmonic-amplitude condition is not a construction of nontrivial classical branches or a propagator.

**Disposition.** A2 survives as a finite operator theorem and an independently derived conditional PDE residual identity. Its harmonic report is deliberately introduced; the original $(\rho,W)$ data has not forgotten $a=\sqrt\rho$. Reject A2 **from round 3**, not as false, because its most relevant physical application still needs a different analytic theorem, a domain, a gap, and a precise phase convention. The finite graph check alone cannot discharge that debt.

**A3 — “Cycle defects as a common algebra for phase potentials and parity contexts”**

**Exact claims and hypotheses.** For an abelian group $G$, a finite connected simple oriented graph, incidence map $(dx)_{u\to v}=x_v-x_u$, a root and a supplied spanning tree $T$, define tree restriction $p_T$, rooted tree integration $I_T$, $s_T=dI_T$, $R_T=s_Tp_T$, and $D_Tb=b-R_Tb$. A3 claims equivalence of exactness $b\in\operatorname{im}d$, vanishing cycle sums, vanishing fundamental cycle sums, and $D_Tb=0$. Solutions differ by a constant.

Its probability theorem is restricted to $G=\mathbb Z_2$ and edge tables uniform on deterministic parity supports. It claims that these tables have a normalized nonnegative global joint exactly when the parity equations have a common assignment.

**Hypothesis-preserving attacks on both theorems: unsuccessful.** Tree integration reproduces every tree edge. For a chord $u\to v$, the difference $b_{uv}-(x_v-x_u)$ is its fundamental-cycle sum. Zero fundamental defects therefore reproduce every edge without dividing in $G$. Exact reports telescope around all cycles. Connectivity makes any difference of solutions constant. This proof also covers torsion groups; no vector-space assumption is hidden in it.

For the probability implication, a global nonnegative distribution whose forbidden edge pairs have zero marginal mass assigns probability zero to every violation. Since there are finitely many edges, all edge equations hold simultaneously with probability one. The finite assignment space must contain a satisfying assignment. Conversely, the equal mixture of a solution $x$ and its complement gives exactly the two required outcomes of each edge. An attempted signed-distribution rescue fails at the hypothesis “nonnegative.”

For A's triangle $b=(0,0,1)$, the first two constraints force $x_0=x_1=x_2$ and the third demands inequality. With the first two edges as tree, $R_Tb=(0,0,0)$ and $D_Tb=(0,0,1)$.

The exhaustive triangle test considered all eight edge labelings and all eight assignments. The four even-cycle labelings each have exactly two lifts; the four odd-cycle labelings have none. The source PR constraints have zero lifts among 16 assignments. Flipping $b_{11}$ to zero restores exactly two lifts. The deterministic CHSH values are $+2$ on eight assignments and $-2$ on eight assignments.

**A genuine qualification about the residual.** $D_Tb$ depends on the spanning tree. For the same triangle, changing from $T=\{01,12\}$ to $T'=\{01,02\}$ gives rooted integration $x=(0,0,1)$ and

$$
R_{T'}b=(0,1,1),\qquad D_{T'}b=(0,1,0)
$$

over $\mathbb Z_2$. Thus the defect coordinate moves to a different chord. Its vanishing and the quotient obstruction are invariant; the residual itself is not a canonical geometric normal, nor does A3 define a minimum repair cost. Turning it into such an object would require a specified metric/cost and a new optimization or projection theorem.

**Strongest attack on breadth: noisy tables defeat the support criterion.** This is an explicitly false extension, not a refutation of A3's deterministic-parity theorem. Using original B4's control, mix the PR table with uniform independent outcomes at visibility $v=3/4$. Each favored pair outcome has probability $7/16$; each other outcome has probability $1/16$. Every single marginal is $8/16=1/2$. All context supports are full, so every global bit assignment survives the support test.

Nevertheless,

$$
E_{00}=E_{01}=E_{10}=3/4,\qquad E_{11}=-3/4,\qquad S=3>2.
$$

The nonnegative joint is impossible. A signed joint exists:

$$
q(z)=\frac{1+(3/4)S_{\mathrm{det}}(z)}{16}.
$$

Its eight positive weights are $5/32$ and its eight negative weights are $-1/32$. Their sum is $(40-8)/32=1$, and their negative mass is $8/32=1/4$. Direct marginal summation produced, with common denominator 32,

$$
(14,2,2,14)
$$

in each of the first three contexts and $(2,14,14,2)$ in the fourth, with correlations $(24,24,24,-24)/32$. These are exactly the stated noisy tables.

This calculation blocks two mistaken proofs: support compatibility cannot replace probability compatibility, and a signed solution cannot replace a positive one. At $v=1/2$, the same signed formula has weights $1/8$ or zero and is a genuine global distribution. At $v=3/4$, it is not. The parity-support theorem does not supply this quantitative boundary.

**The phase correspondence is exact, with a narrower conclusion than generic wave reconstruction.** The map

$$
\phi:\mathbb Z_2\longrightarrow\mathbb R/(2\pi\hbar\mathbb Z),
\qquad \phi(1)=\pi\hbar
$$

is an injective group homomorphism for $\hbar>0$ and commutes with incidence and cycle sums. Therefore it both preserves and reflects vanishing of the binary cycle obstruction. Equivalently, a hypothetical endpoint-phase lift can be gauged to root phase one, after which connectivity forces every vertex phase into $\{+1,-1\}$; it would yield a binary lift.

For A's triangle, gains $(1,1,-1)$ have cycle product $-1$. The two-edge route has gain $+1$ and the direct route gain $-1$, so they cannot both equal a single endpoint ratio. They can perfectly well be retained as path-dependent transport data. The attempted inference “nonzero holonomy prevents a global wavefunction or a coherent path model” consequently fails. The demanded endpoint-only representation is essential.

Even cancellation requires the supplied equal coherent output contributions and their addition; the graph has not specified magnitudes, an apparatus, a measure, or the Born rule. Action units enter through $S/\hbar$, and the exponential remains supplied.

The orientation warning is also substantive. For $L=m\dot q^2/2$, reversing the velocity of a path while retaining a positive time interval preserves its positive kinetic action; it does not negate it. The sign attached to traversing a graph edge backward is the inverse in the coefficient group, not a theorem about physical reversal of Lagrangian trajectories. Mapping actual action data into this graph requires that transport/concatenation interpretation separately.

For Bell, A's table has the correctly specified four contexts, uniform overlap marginals, and CHSH value four. It is PR data, not quantum-realizability evidence. The local-response and setting-independence assumptions required for the hidden-variable interpretation are additional to the graph theorem.

**Pending checks and disposition.** Formal graph/tree integration, the general abelian-group equivalence, the real nonnegative-probability implication, and the continuous quotient/exponential correspondence remain uncompiled. Enumerating deterministic assignments proves their finite score values; the bound for all real probability distributions still needs the finite-sum argument using positivity and normalization. **Advance A3:** it supplies the strongest exact bridge among gauge ambiguity, a repair residual, and a specifically bounded no-global-joint problem. Round 3 must retain the noisy full-support control and the endpoint-only reconstruction demand.

**A4 — “Serious negative control: conditional-product reconstruction on trees”**

**Exact claims and hypotheses.** A4 takes finite nonempty outcome sets $A,S,B$, normalized nonnegative tables $\mu(a,s),\nu(s,b)$ with identical overlap marginal $\sigma(s)$, the unrestricted joint probability simplex $X$, and its marginal report $p:X\to Y$. The proposed section is

$$
J(a,s,b)=
\begin{cases}
\mu(a,s)\nu(s,b)/\sigma(s),&\sigma(s)>0,\\
0,&\sigma(s)=0.
\end{cases}
$$

It claims the prescribed marginals, normalization, $ps_{\mathrm{ci}}=\mathrm{id}$, idempotence of $R=s_{\mathrm{ci}}p$, zero reported marginals of $\lambda-R\lambda$, and fixed points exactly at conditional independence on positive overlap values. Its extension assumes a finite tree of bags satisfying running intersection, with neighboring overlap agreement.

**Attempts using zero overlap or hidden correlation: unsuccessful.** If $\sigma(s)=0$, nonnegative summands force every $\mu(a,s)$ and $\nu(s,b)$ to vanish. The zero branch therefore preserves every demanded marginal. If $\sigma(s)>0$,

$$
\sum_bJ(a,s,b)=
\frac{\mu(a,s)}{\sigma(s)}\sum_b\nu(s,b)=\mu(a,s),
$$

and similarly for $\nu$. Summing the marginal establishes total mass one. The fixed-point condition is precisely the conditional-product formula.

This also proves the tree extension: for a leaf bag, running intersection identifies its intersection with all remaining variables with its overlap with its neighbor. The same gluing step attaches the leaf, including zero overlap probabilities. Merely drawing a tree between bags does not establish running intersection.

For singleton $S$, A's example is correct:

$$
\lambda=
\begin{pmatrix}1/2&0\\0&1/2\end{pmatrix},\quad
R\lambda=
\begin{pmatrix}1/4&1/4\\1/4&1/4\end{pmatrix},\quad
K=
\begin{pmatrix}1/4&-1/4\\-1/4&1/4\end{pmatrix}.
$$

All row and column sums of $K$ vanish, $\|K\|_1=1$, and total variation is $1/2$. Every $\lambda_t$ in A's stated interval $0\leq t\leq1/2$ is nonnegative and has the same reports. This is substantial identification failure with no existence failure.

The finite enumeration checked all **35** tables with denominator four: marginal preservation, a second reconstruction computed at its resulting denominator, and zero row/column residuals all passed. For binary $AS$ and $SB$ tables with denominator two, there were **34** overlap-compatible pairs, including **18** with a zero overlap value; all constructed joints had the requested marginals and total mass one. Omitting division by $\sigma$ failed normalization on all **16** pairs with both overlap values of mass $1/2$.

**False tree extension, explicitly witnessed.** Arrange the bags $\{0,1\},\{1,2\},\{0,2\}$ on a path. Give them A3's two equality tables and one inequality table. Neighboring overlap marginals agree, and indeed every pairwise singleton overlap agrees. No joint exists. The missing hypothesis is running intersection: variable zero appears in the two endpoint bags but not the intervening bag. This does not refute A4 with running intersection intact.

**A stronger geometric control.** A4 correctly refuses to call $K$ a geometric normal residual. This is testable without continuum machinery. Take

$$
\lambda=
\begin{pmatrix}3/4&0\\0&1/4\end{pmatrix},\qquad
R\lambda=
\begin{pmatrix}9/16&3/16\\3/16&1/16\end{pmatrix},\qquad
K=\frac3{16}\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$

Parameterize product tables by their first row and column probabilities $\alpha,\beta$. At $\alpha=\beta=3/4$, a tangent obtained by varying $\alpha$ is

$$
T=
\begin{pmatrix}3/4&1/4\\-3/4&-1/4\end{pmatrix}.
$$

Their Euclidean matrix inner product is

$$
\langle K,T\rangle=\frac{12}{64}=\frac3{16}\ne0.
$$

Thus the conditional-product reconstruction is not an orthogonal projection onto the product-table manifold in this metric. Zero reported marginals do not establish geometric normality. The integer numerator dot product was checked directly.

It is also not affine: it fixes the two deterministic diagonal atoms, but maps their equal mixture to the uniform product rather than to their diagonal mixture. These are counterexamples to extensions that A4 explicitly declines, not to its stated section theorem.

**The physical-state attack succeeds against a strengthened domain claim only.** In A's clock example, with metric $ds^2=c^2dt^2-dx^2$, $T=5$ seconds, and $v=3c/5$,

$$
\sqrt{1-v^2/c^2}=\sqrt{16/25}=4/5,
$$

so the supplied ideal worldlines have proper times five and four seconds. The piecewise integral ignores the single turnaround instant; a smooth accelerated replacement needs its own integral.

The physical support relation is

$$
\mathcal C=\{(H,C)=(0,5),(1,4)\}.
$$

The equal physical ensemble lies in $\mathcal C$. Its two reports have an unrestricted product reconstruction with four atoms of mass $1/4$, of which two are outside $\mathcal C$. Thus exactly half of the reconstructed mass violates the supplied proper-time relation. There remains a physical completion—the original correlated one—so this is failure of this section to preserve the physical model, not failure of physical existence for those particular reports.

By contrast, the reports $H=0$ with certainty and $C=4$ with certainty have the unrestricted completion concentrated at $(0,4)$ and no completion in $\mathcal C$. Their overlap report agrees. This changes the ambient admissible set from the unrestricted simplex used in the theorem.

There is a precise support-preservation repair. For an allowed relation $\mathcal C_s\subseteq A\times B$, the conditional-product section respects it exactly when, for every $\sigma(s)>0$,

$$
\operatorname{supp}\mu(\cdot,s)\times
\operatorname{supp}\nu(s,\cdot)\subseteq\mathcal C_s.
$$

This follows because $J(a,s,b)>0$ exactly when both factors are positive. **This rectangle condition is a new assumption**, not a consequence of overlap agreement. The clock ensemble violates it. A different coupling can obey a support relation without conditional independence, so the repair must not be presented as a necessary condition for every possible physical completion.

A4's two quantum singleton reports similarly glue as ordinary classical marginal data. This does not construct a simultaneous sharp $X,Z$ measurement or reproduce sequential statistics. Original B4's reports $x=z=1$ sharpen the distinction: their classical joint is trivial, but the candidate real qubit matrix

$$
\begin{pmatrix}1&1/2\\1/2&0\end{pmatrix}
$$

has determinant $-1/4$ and gives quadratic form $-1$ on $(1,-2)$. An imaginary off-diagonal part leaves this real-vector quadratic form unchanged, so allowing complex Hermitian matrices does not restore positivity. No common positive quantum state exists. This changes the reconstruction category, rather than refuting ordinary two-context gluing.

**Pending checks and disposition.** The general real-probability gluing proof, formal zero branch, and running-intersection induction remain uncompiled; the bounded rational enumeration does not establish arbitrary finite cardinalities. Metric integration and the ideal-clock postulate are separate from the probability theorem. Reject A4 **as a separate round-3 candidate**, while retaining it as a mandatory control for A1 and A3: its core gluing result already has a short complete derivation, and advancing it toward constraint-preserving reconstruction would require specifying a new admissible set and new hypotheses.

**Verification ledger and round-3 conditions**

| Item | Result obtained here | What remains pending |
|---|---|---|
| A1 finite quotient test | 324 cases; 180 closed, 144 nonclosed; all three criteria agreed; uniqueness checked | Lean theorem and iteration lemma; generic matrix classification formalization |
| A1 complex unitary attack | Explicit admissible imaginary-coherence pair defeats the apparent nonmonomial counterexample | Executable exact complex-matrix test and general positivity proof |
| A2 two-site residual | Exact vectors, normalization loss, energy, and saturated squared gap verified | Continuum operator domain, phase multiplication, spectral gap, and formal PDE identity |
| A2 diffusion time domain | Three-site eigenvectors and backward-time rational contradiction checked | Add $t\geq0$ to the intended decay statement; handle zero operator explicitly |
| A3 triangle and PR | Four feasible triangle tables with two lifts each; four infeasible; no PR lift; mutation has two | General graph/group proof and real-probability theorem |
| A3 CHSH and noise | Eight deterministic scores of each sign; exact $v=3/4$ signed extension and all marginals checked | Any extension classifying general noisy tables; quantum realization is not claimed for PR |
| A4 marginal reconstruction | 35 denominator-four tables and 34 overlap-compatible denominator-two pairs passed | General finite-set theorem and junction-tree induction |
| A4 geometric and physical controls | Nonzero tangent pairing $3/16$; clock reconstruction puts mass $1/2$ outside physical support | Any claimed normal geometry or preservation of a specified physical state space |

The initial closure-check execution used PowerShell's default table formatter, which suppressed fields of a later differently shaped result object. I reran the calculation with explicit JSON output before using its counts. No mathematical result is inferred from the suppressed output. None of the advertised Rust check names was executed, and no Lean target was compiled. The supplied Boolean projection theorem names and abstract TFQ-0607 interface remain descriptions from the prompt, with their exact declarations and axiom dependencies uninspected.

**Selection and rejection reasons.**

- **Advance A1 — participant A (Astra xhigh), original Proposal 1.** It identifies exactly when a report is sufficient for a declared prediction task. Round 3 should produce the function-level proof and distinguish all-state complex population closure from tests of a real preparation slice. Preserve the three-state counterexample, both coherence directions, and the $H$ versus $H^2$ control.
- **Advance A3 — participant A (Astra xhigh), original Proposal 3.** It has an assumption-preserving algebraic map between parity obstruction and endpoint-phase obstruction, together with a separately proved positive-joint criterion for its restricted tables. Round 3 should explicitly preserve the distinction between support and probability, between tree-dependent residual coordinates and the invariant obstruction, and between endpoint ratios and path-dependent phases.
- **Do not advance A2 — original Proposal 2.** The finite theorem is sound, but the useful continuum application needs a separately stated analytic result; amplitude normalization, global phase conventions, and forward-time decay require careful domain choices. The graph calculation cannot settle them.
- **Do not advance A4 — original Proposal 4.** Its unrestricted gluing theorem survives and its controls are important. They should accompany the selected work. A further positive theorem preserving physical constraints is a different research target and must first specify the admissible state class.

No hypothesis-preserving refutation of the four core finite theorems was found. The actual defeats above target identifiable omitted conditions or explicitly stronger extensions. They do not derive quantum mechanics, a propagator, a metric, or a clock law from report loss.

ADVANCE: A1, A3
