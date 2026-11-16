## Scope and evidence status

These are four independent proposals, not derivations of quantum mechanics or relativity from Omega Codex. Each specifies a reconstruction problem, proves a limited mathematical claim, and retains a nearby failed claim as a control.

I treat the paper review, repository descriptions, hashes, and revision identifiers as **supplied reports**. I have not independently inspected the paper, repository, or proofs, and have not compiled or executed anything.

**Lean evidence gap.** The brief supplies the identifiers `ProjectionObstruction.Factorization.retract_idempotent` and `leftover_with_still_picture`, but not their complete declarations. I therefore cannot honestly reproduce their existing argument signatures. The described Boolean two-field implementation does not establish a differentiable density-operator theorem. Likewise, TFQ-0607 requires its abstract interface to be instantiated and its hypotheses checked. The Lean declarations below are **proposed verification targets**, not claims about existing files or successful elaboration. I do not attribute the untracked TFQM educational files to the supplied HEAD.

---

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

# Proposal 2 — Elliptic residual as distance from a harmonic reconstruction

**Central idea:** In a specified kinetic theory, an equation residual can be quantitatively related to the component discarded by projection onto the kinetic operator’s kernel.

## 1. Definitions and hypotheses

First take a finite-dimensional real inner-product space \(V\), with:

- \(A:V\to V\) symmetric and positive semidefinite;
- \(P\) the orthogonal projection onto \(\ker A\);
- \(c>0\);
- report \(p(a)=Pa\in\ker A\), section the inclusion, and \(R=P\).

For a graph application, let \(G\) be a finite connected undirected weighted graph. Weights satisfy
\[
w_{ij}=w_{ji}\ge0,
\]
and
\[
(Aa)_i=\sum_jw_{ij}(a_i-a_j).
\]
Positive-weight edges connect the graph.

For the phase equation, additionally supply:

- \(\hbar>0\);
- a fixed real amplitude \(a\);
- a real spatially constant phase \(W(t)\);
- a spatially constant potential \(V_0(t)\);
- \(W'(t)=-V_0(t)\);
- \(\psi(t)=e^{iW(t)/\hbar}a\).

Define the wave-equation residual
\[
\mathcal E=i\hbar\dot\psi-(cA+V_0I)\psi.
\]

## 2. Theorem and detailed derivation

### Theorem 2A: residual–projection identity and spectral bound

Under the preceding hypotheses,
\[
\mathcal E=-c\,e^{iW/\hbar}Aa
          =-c\,e^{iW/\hbar}A(a-Pa).
\]

Consequently:

1. \(\mathcal E=0\) iff \(a\in\ker A\).
2. If \(A\ne0\), with smallest positive eigenvalue \(\lambda_+\), then
   \[
   \|\mathcal E\|\ge c\lambda_+\|a-Pa\|.
   \]

**Proof.**

Since
\[
\dot\psi=\frac{iW'}{\hbar}\psi,
\]
we have
\[
i\hbar\dot\psi=-W'\psi=V_0\psi.
\]
Subtracting \((cA+V_0I)\psi\) gives the identity.

Write \(a\) in an orthonormal eigenbasis:
\[
a=\sum_k a_ke_k,\qquad Ae_k=\lambda_ke_k.
\]
Then
\[
a-Pa=\sum_{\lambda_k>0}a_ke_k
\]
and
\[
\|\mathcal E\|^2
=c^2\sum_{\lambda_k>0}\lambda_k^2a_k^2
\ge c^2\lambda_+^2\sum_{\lambda_k>0}a_k^2.
\]
This proves the bound and the kernel criterion. ∎

### Theorem 2B: connected-graph rigidity

For the graph operator,
\[
\langle a,Aa\rangle
=\frac12\sum_{i,j}w_{ij}(a_i-a_j)^2.
\]
Hence
\[
Aa=0\quad\Longleftrightarrow\quad a\text{ is constant}.
\]

**Derivation.**

Expand \(\sum_i a_i\sum_jw_{ij}(a_i-a_j)\), exchange \(i,j\), and average the two expressions. If \(Aa=0\), the energy is zero. Every summand is nonnegative, so amplitudes agree across every positive-weight edge. Connectivity propagates equality to all vertices. The converse is immediate.

## 3. Smallest finite worked case

Use two vertices connected with weight \(1/\ell^2\):
\[
A=\frac1{\ell^2}
\begin{pmatrix}1&-1\\-1&1\end{pmatrix},
\qquad
a=\begin{pmatrix}3/5\\4/5\end{pmatrix}.
\]

The amplitude is positive and normalized:
\[
\|a\|^2=9/25+16/25=1.
\]

Its harmonic reconstruction is
\[
Pa=\begin{pmatrix}7/10\\7/10\end{pmatrix},
\qquad
a-Pa=\begin{pmatrix}-1/10\\1/10\end{pmatrix}.
\]

At phase \(W=0\),
\[
Aa=\frac1{5\ell^2}\begin{pmatrix}-1\\1\end{pmatrix},
\qquad
\mathcal E=\frac c{5\ell^2}\begin{pmatrix}1\\-1\end{pmatrix}.
\]

Moreover,
\[
\lambda_+=\frac2{\ell^2},
\qquad
\|\mathcal E\|=c\lambda_+\|a-Pa\|.
\]
The lower bound is attained.

A connected one-vertex graph has no nonconstant amplitude, so two vertices are minimal.

**Important domain qualification:** \(P\) is a retraction in the amplitude vector space. It does not preserve normalization: here \(\|Pa\|^2=49/50\). This is not a density-operator retraction theorem.

## 4. Two applications and their supplied assumptions

### Application A: the supplied classical-branch Schrödinger residual

Adopt the review’s assumptions:

- smooth positive density \(\rho=a^2\);
- real smooth \(W\);
- constant \(m>0\);
- no vector potential;
- classical Hamilton–Jacobi and continuity equations.

Let
\[
c=\frac{\hbar^2}{2m},
\qquad
\psi=ae^{iW/\hbar}.
\]

Direct product differentiation gives
\[
\begin{aligned}
i\hbar\partial_t\psi
-\left(-c\Delta+V\right)\psi
=e^{iW/\hbar}\Big[
&-a\left(W_t+\frac{|\nabla W|^2}{2m}+V\right)\\
&+i\hbar\left(a_t+\frac{\nabla a\cdot\nabla W}{m}
+\frac{a\Delta W}{2m}\right)
+c\Delta a
\Big].
\end{aligned}
\]

Hamilton–Jacobi eliminates the first bracket. Since \(a>0\), continuity for \(a^2\) eliminates the imaginary bracket. Thus
\[
\mathcal E=c\,e^{iW/\hbar}\Delta a.
\]

This is the supplied review identity, rederived algebraically here—not an independent audit of its implementation.

On a connected flat torus, with periodic smooth amplitude,
\[
A=-\Delta,\qquad P=\text{spatial average}.
\]
Integration by parts gives
\[
\int a(-\Delta a)=\int|\nabla a|^2.
\]
Therefore an exact classical branch must have spatially constant amplitude. A spectral gap gives the corresponding quantitative distance estimate.

The finite and continuum correspondence is:
\[
A_{\rm graph}\leftrightarrow-\Delta,\quad
\ker A\leftrightarrow\text{harmonic amplitudes},\quad
P\leftrightarrow\text{harmonic projection}.
\]

**Preserved failed attempt:**  
“Classical Hamilton–Jacobi plus continuity automatically yields an exact wave.”

For \(V=W=0\), choose
\[
a(x)=(\pi\sigma^2)^{-1/4}e^{-x^2/(2\sigma^2)}.
\]
The classical equations hold for the stationary density, but
\[
a''(x)=\left(\frac{x^2}{\sigma^4}-\frac1{\sigma^2}\right)a(x),
\]
so the residual is nonzero, including at \(x=0\).

### Application B: diffusion or consensus

Supply graph diffusion
\[
\dot u=-D Au,\qquad D>0.
\]

Then \(Pu(t)=Pu(0)\), while
\[
\|u(t)-Pu(0)\|
\le e^{-D\lambda_+t}\|u(0)-Pu(0)\|.
\]

For the same initial amplitude \(a\),
\[
\mathcal E=\frac cD e^{iW/\hbar}\dot u(0).
\]

Thus the same operator detects:

- failure of a phase-weighted amplitude to satisfy the chosen wave equation;
- failure of a graph profile to be a diffusion equilibrium.

This is an exact operator correspondence, not an assertion that diffusion and quantum evolution are physically identical.

**Units:** if \(A\) has units length\(^{-2}\), \(D\) has units length\(^2\)/time, and \(c=\hbar^2/(2m)\) has units energy·length\(^2\). The residual has units energy times amplitude.

## 5. Independent checks and mutations

### Lean 4 targets

With
\[
\operatorname{lap}(w,a,i)=\sum_jw_{ij}(a_i-a_j),
\]
a finite target is:

```lean
theorem lap_energy
    {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (a : ι → ℝ)
    (hsym : ∀ i j, w i j = w j i) :
    (∑ i, a i * lap w a i) =
      (1 / 2 : ℝ) *
        ∑ i, ∑ j, w i j * (a i - a j)^2
```

Then prove kernel rigidity from nonnegative weights and an explicitly defined positive-edge connectivity predicate.

The analytic extension separately needs:

- domains for \(-\Delta\);
- integration by parts or periodic Fourier analysis;
- differentiability and product rules;
- positivity permitting division by \(a\);
- a spectral-gap theorem.

Finite Boolean or rational graph checks do not establish these.

### Proposed Rust checks

`two_site_residual_exact`, with \(\ell=c=1\), should verify rationally:
\[
Aa=(-1/5,1/5),\quad
\mathcal E=(1/5,-1/5),
\]
\[
\|a-Pa\|^2=1/50,\quad
\|\mathcal E\|^2=2/25,\quad
a^\mathsf TAa=1/25.
\]

For small connected weighted graphs, verify the energy identity on rational test vectors and check the kernel by exact Gaussian elimination.

**Mutations:**

- Delete the only edge. A nonconstant amplitude becomes harmonic, falsifying any version that omitted connectivity.
- Introduce a negative weight. The nonnegative-energy argument must be rejected.
- Apply a continuum chain rule to a graph with varying vertex phase. This is generally invalid: discrete differences of exponentials are not continuum derivatives. The finite wave theorem above intentionally uses spatially constant phase.

## 6. Bridge, limitations, and ranking criterion

- **Report-fiber loss:** yes, for the deliberately defined harmonic-projection report.
- **Retraction residual:** yes, with a quantitative spectral bound.
- **Contextual non-gluing:** no.

Crucially, the review’s \((\rho,W)\) data already determines \(a=\sqrt\rho\). Its Schrödinger residual is not caused by forgetting \(a\). The projection report is an additional mathematical construction.

Rank this proposal highly for action-to-wave relevance, but penalize its analytic verification debt. Boundary conditions matter: without suitable boundary conditions, a positive nonconstant harmonic amplitude such as \(a(x)=1+x\) on an interval defeats “harmonic implies constant.”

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

# Proposal 4 — Serious negative control: conditional-product reconstruction on trees

**Central idea:** Substantial report loss and a nonzero reconstruction residual can coexist with guaranteed global compatibility. This supplies a control against treating every lost correlation as contextual non-gluing.

## 1. Definitions and hypotheses

Let \(A,S,B\) be finite nonempty outcome sets.

Supply normalized nonnegative distributions
\[
\mu(a,s),\qquad \nu(s,b)
\]
whose overlap marginals agree:
\[
\sigma(s)=\sum_a\mu(a,s)=\sum_b\nu(s,b).
\]

Let \(X\) be the simplex of joint distributions \(\lambda(a,s,b)\). Define the report
\[
p(\lambda)=\left(\lambda_{AS},\lambda_{SB}\right).
\]

Its target \(Y\) is the set of normalized nonnegative marginal pairs satisfying the displayed overlap condition.

Define a section \(s_{\rm ci}:Y\to X\) by
\[
J(a,s,b)=
\begin{cases}
\dfrac{\mu(a,s)\nu(s,b)}{\sigma(s)},&\sigma(s)>0,\\[6pt]
0,&\sigma(s)=0.
\end{cases}
\]

Let
\[
R=s_{\rm ci}\circ p.
\]

This reconstruction imposes conditional independence \(A\perp B\mid S\). It is generally nonlinear.

## 2. Theorem and detailed derivation

### Theorem 4A: compatible two-context reports always glue

The constructed \(J\) is a joint distribution with marginals \(\mu,\nu\). Consequently:
\[
ps_{\rm ci}=\mathrm{id},\qquad R^2=R.
\]

For any \(\lambda\), the residual
\[
K=\lambda-R\lambda
\]
has zero \(AS\) and \(SB\) marginals. Moreover, \(R\lambda=\lambda\) iff \(\lambda\) is conditionally independent given \(S\), on positive-probability overlap values.

**Proof.**

If \(\sigma(s)=0\), nonnegativity and the zero sums imply
\[
\mu(a,s)=\nu(s,b)=0
\]
for all \(a,b\). The zero branch therefore preserves both marginals.

If \(\sigma(s)>0\),
\[
\sum_bJ(a,s,b)
=\frac{\mu(a,s)}{\sigma(s)}\sum_b\nu(s,b)
=\mu(a,s).
\]
The other marginal follows identically. Summing either marginal proves normalization.

Thus \(pJ=(\mu,\nu)\), establishing the section property and idempotence. Subtracting equal marginals gives the zero-marginal residual. The fixed-point condition is exactly the conditional-product formula. ∎

### Theorem 4B: junction-tree extension

Suppose contexts form the bags of a finite tree, satisfy the running-intersection property, and carry distributions agreeing on neighboring overlaps. Then there is a global joint distribution reproducing every context distribution.

**Derivation.**

Remove a leaf context. By running intersection, its intersection with all remaining variables equals its overlap with its neighbor. Inductively glue the remaining contexts, then apply Theorem 4A to attach the leaf. Repeating constructs a global distribution. Zero overlap probabilities are handled by the same zero branch.

This is an existence theorem for unrestricted classical probability distributions, not for every constrained physical state space.

## 3. Smallest finite worked case

Let \(S\) be a singleton and \(A=B=\{0,1\}\). Consider
\[
\lambda=
\begin{pmatrix}
1/2&0\\
0&1/2
\end{pmatrix}.
\]

Both marginals are uniform. The reconstruction is
\[
R\lambda=
\begin{pmatrix}
1/4&1/4\\
1/4&1/4
\end{pmatrix}.
\]

Therefore
\[
K=
\begin{pmatrix}
1/4&-1/4\\
-1/4&1/4
\end{pmatrix},
\qquad
\|K\|_1=1,
\qquad
\operatorname{TV}(\lambda,R\lambda)=1/2.
\]

The same reports admit the entire family
\[
\lambda_t=
\begin{pmatrix}
t&1/2-t\\
1/2-t&t
\end{pmatrix},
\qquad0\le t\le1/2.
\]

Thus:

- identification fails badly;
- the retraction changes the original;
- global existence nevertheless holds.

Four elementary outcomes are minimal for a nonunique unrestricted two-marginal completion: both exclusive variable sets must have at least two values.

**Preserved failed attempt:**  
“A nonzero reconstruction residual witnesses non-gluing.”  
This example disproves it quantitatively.

## 4. Two applications and their supplied assumptions

### Application A: two quantum measurement reports do not by themselves produce Bell non-gluing

For
\[
\psi_\theta=\frac{(1,e^{i\theta})}{\sqrt2},
\]
supply quantum predictions for measurements \(Z\) and \(X\):
\[
\mu_Z(\pm1)=1/2,
\]
\[
\mu_X(+1)=\cos^2(\theta/2),\qquad
\mu_X(-1)=\sin^2(\theta/2).
\]

Take the contexts to be the two singleton variables \(\{Z\}\) and \(\{X\}\). Their overlap is empty. The theorem constructs
\[
q_\theta(z,x)=\mu_Z(z)\mu_X(x).
\]

This joint distribution reproduces both single-measurement reports. Therefore those reports alone cannot witness failure of a global probabilistic assignment.

If \(\theta=(S_2-S_1)/\hbar\), the exponential rule and \(\hbar\) remain supplied physical assumptions. Interference changes \(\mu_X\), but does not invalidate this two-context gluing construction.

**What this does not prove:** that \(X\) and \(Z\) have a simultaneous sharp quantum measurement, or that the product joint reproduces sequential-measurement statistics. It is a joint model only for the specified marginal data.

The assumption-preserving map sends the supplied quantum predictions to two ordinary finite probability distributions. The theorem applies after that explicitly declared forgetting of operational measurement structure.

### Application B: clock reports, path reports, and physical constraints

Supply flat \(1+1\)-dimensional Minkowski spacetime:
\[
ds^2=c^2dt^2-dx^2.
\]

Take common endpoints
\[
(0,0),\qquad(T,0),
\]
and worldlines
\[
x_0(t)=0,
\]
\[
x_1(t)=
\begin{cases}
vt,&0\le t\le T/2,\\
v(T-t),&T/2\le t\le T,
\end{cases}
\qquad |v|<c.
\]

With ideal clocks measuring proper time,
\[
\tau_0=T,\qquad
\tau_1=T\sqrt{1-v^2/c^2}.
\]

Choose \(T=5\) seconds and \(v=3c/5\). Then
\[
\tau_0=5\text{ seconds},\qquad
\tau_1=4\text{ seconds}.
\]

This is an ideal piecewise-\(C^1\) worldline with an instantaneous turnaround. Smooth finite-acceleration replacements require recalculation.

Now let:

- \(H\in\{0,1\}\) label the worldline;
- \(E\) be the common endpoint report;
- \(C\in\{5,4\}\) be the clock reading.

An equal ensemble of the two histories produces a joint law with two nonzero atoms:
\[
P(H=0,E=e,C=5)=1/2,
\]
\[
P(H=1,E=e,C=4)=1/2.
\]

Report only \((H,E)\) and \((E,C)\). These reports glue, and the conditional-product section assigns probability \(1/4\) to all four \(H,C\) pairs.

That reconstruction preserves the reports but gives positive probability to the physically incorrect combinations \((H=0,C=4)\) and \((H=1,C=5)\).

This exposes the exact limitation:

> A set-theoretic or probabilistic section need not preserve a supplied metric-dependent physical law.

Indeed, the locally compatible reports “certainly \(H=0\)” and “certainly \(C=4\)” have an unrestricted probabilistic completion, but no completion satisfying the specified proper-time law.

The clock discrepancy follows from the supplied metric and worldlines—not from report loss, coordinates alone, or the gluing theorem.

## 5. Independent checks and mutations

### Lean 4 targets

Define `glue` by the displayed conditional-product formula. A useful core target is:

```lean
theorem glue_marginals
    {A S B : Type*}
    [Fintype A] [Fintype S] [Fintype B]
    (μ : A → S → ℝ)
    (ν : S → B → ℝ)
    (σ : S → ℝ)
    (hμ : ∀ a s, 0 ≤ μ a s)
    (hν : ∀ s b, 0 ≤ ν s b)
    (hleft : ∀ s, (∑ a, μ a s) = σ s)
    (hright : ∀ s, (∑ b, ν s b) = σ s) :
    (∀ a s, (∑ b, glue μ ν σ a s b) = μ a s) ∧
    (∀ s b, (∑ a, glue μ ν σ a s b) = ν s b)
```

Normalization, the section property, and idempotence then follow.

For the clock application, distinguish:

1. exact algebra proving \(\sqrt{1-(3/5)^2}=4/5\);
2. integration along the supplied piecewise worldline;
3. the physical postulate that ideal clocks measure this proper time.

A finite probability proof establishes none of item 3.

### Proposed Rust checks

- `binary_marginal_retraction`:
  enumerate all \(2\times2\) probability tables with integer numerators summing to four. There are 35 such tables. Check exactly:
  \[
  p(R\lambda)=p(\lambda),\quad R^2\lambda=R\lambda,
  \]
  and every row and column sum of \(K\) is zero.
- `overlap_zero_branch`:
  enumerate binary \(AS\) and \(SB\) tables with denominator two, retain matching overlap marginals, and check the constructed joint. Include zero-probability overlap values.
- `clock_support_control`:
  verify that the product reconstruction preserves both reports but violates the metric-supplied support relation on half its mass.

**Mutations:**

- Omit division by \(\sigma(s)\). With two overlap values each of mass \(1/2\), the resulting total mass becomes \(1/2\), not one.
- Replace the tree condition by unrestricted pairwise overlap consistency. Proposal 3’s odd-parity triangle falsifies the extension.
- Assert that the section preserves all physical constraints. The clock support example falsifies that assertion.

## 6. Bridge, limitations, and ranking criterion

- **Report-fiber loss:** yes.
- **Retraction residual:** yes, a zero-marginal signed correlation residual.
- **Contextual non-gluing:** explicitly absent under the tree hypotheses; it can reappear after adding constraints not represented by those hypotheses.

This is a serious negative/control proposal. Its success criterion is not producing a new physical effect, but correctly separating:

1. nonunique reconstruction;
2. existence of some joint probability law;
3. existence of a joint law inside a supplied physical model.

The retraction is not generally an orthogonal projection, and its signed residual should not be called a geometric normal residual without further work.

---

## Comparative assessment and falsification rules

### Acceptance gates for all four

A proposal should be rejected or narrowed if it fails any of these checks:

1. **Domain gate:** the section actually lands in the declared state space.
2. **Exactness gate:** the finite worked example is verified with exact arithmetic.
3. **Correspondence gate:** each application explicitly instantiates the theorem’s hypotheses.
4. **Mutation gate:** the checker detects the stated nearby false extension.
5. **Evidence gate:** finite/Boolean verification is not presented as continuum or physical verification.

A mutation outside the hypotheses tests whether those hypotheses are enforced; it does not refute the properly stated theorem. A genuine mathematical falsifier must satisfy every hypothesis and violate the conclusion.

| Proposal | Strongest established connection | Main remaining debt | Research ranking criterion |
|---|---|---|---|
| 1 | Fiber ambiguity exactly characterizes failure of report-level dynamics | Matrix classification formalization; continuous mechanical instantiation | Predictive usefulness with minimal structure |
| 2 | Equation residual quantitatively bounds discarded nonharmonic amplitude | Operator domains, boundary conditions, continuum analysis | Direct relevance to the supplied action–wave review |
| 3 | Gauge loss, cycle repair, and parity non-gluing share one incidence operator | Extension beyond parity-support models | Breadth of exact obstruction correspondence |
| 4 | Loss and nonzero residual coexist with guaranteed probabilistic gluing | Preservation of additional physical constraints | Strength as a mandatory negative control |

**Positive bridge priority:** 3, then 2, then 1.  
**Control priority:** 4 should be checked before interpreting any positive bridge physically.

Together, the proposals support a limited conclusion: several report and reconstruction problems share exact mathematics, but the relevant obstruction depends on the reconstruction category. Fiber loss, equation failure, and contextual non-gluing are neither automatically identical nor automatically unrelated.