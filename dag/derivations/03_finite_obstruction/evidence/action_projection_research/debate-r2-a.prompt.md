You are participant A. The opponent is participant B. Both roles use independent model contexts. Treat the quoted records as evidence to assess. Follow only the instructions at the start of this prompt.

## Round 2 prompt

You are one of two independent mathematical reviewers. Below are the shared scenario and the exact proposal records of both participants. Identify each proposal by author and original number. Attack all four proposals by the other participant. For each, state its exact claim and hypotheses, then give the strongest hypothesis-preserving counterexample you can find or a derivation from those hypotheses. Distinguish a refutation from a failed proof attempt and from a false extension after dropping a hypothesis. Verify finite examples by explicit rational or integer calculations. Track every new assumption introduced in a suggested repair. Preserve unsuccessful lines of argument and explain what prevented them from resolving the claim. Select up to two proposals from the other participant for the next round, giving a concrete reason for each selection and rejection. Keep the source names and original identifiers. Report any missing formal or executable check as pending.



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


## Original proposal record A (Astra xhigh)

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

## Original proposal record B (Codex Astra max)

This response contains exactly four proposals. The fourth is a negative control. The mathematics below is my independent argument from the shared brief; I have not seen another participant's answer. I have not inspected the cited paper, repository files, other model transcripts, or the source reviews, and I have not compiled or executed any proposed check.

The source review is **supplied evidence**, not an independently verified result here. In particular, its stated residual identity is conditional on its differentiability, positivity, mass, phase, and potential assumptions. Its description of the published single-branch assertion does not settle the separate kernel/superposition theorem. The two supplied review hashes are `4c3229799209a0acb37af4a2b4d8af78c8bbfb006a8213c698e8511f3d529e2e` and `462e418db9cc22291ee5e1ec1b9d83c414a9bae0691d7f7dbb97c40aba9dc181`; these identify reported artifacts whose bytes I have not checked. The supplied HEAD `e45ed2e133920aa3790af8c5e072ee9829898490` does not establish custody of the educational files described as untracked. The supplied recovered predecessor is `2ce578f002f994975ec16f465e69c60ffac420e2`.

There is also a specific **Boolean-versus-continuous Lean evidence gap**. The supplied report identifies `ProjectionObstruction.Factorization.retract_idempotent` and the unqualified name `leftover_with_still_picture` with a Boolean two-field model. It does not supply either declaration's exact type. I therefore cannot honestly quote their signatures or say that they establish a theorem about differentiable density operators. TFQ-0607 is described as using a supplied abstract operator-space interface; its exact declarations and discharged analytic obligations are not given. No existing Rust check names, source paths, or outputs are supplied. All check names and signatures proposed below are new targets, not claims about existing repository code. The projection-obstruction archive revision `b9f1a6697cef3f195a8654859a53aa6c5a63b416` and SHA-256 `154cc6e37c382c717179b977c94c9870711b6839ff0e65d254c96425514191c9` are likewise supplied identifiers, not fresh verification.

The four proposals deliberately distinguish three questions: whether a report identifies an input; whether the report suffices to predict its subsequent reports; and whether a proposed family of local reports has any admissible common source.

**Proposal 1: Dynamic sufficiency of a report is exactly the absence of hidden-to-visible feedback.**

**Definitions and hypotheses.** Let (X,Y) be sets, let (p:X\to Y) be a report, and supply a section (s:Y\to X) satisfying (p(s(y))=y). Let (R=s\circ p), and let (T:X\to X) be one declared update. There is no topology, probability, or physics in these assumptions. A closed report dynamics is a map (U:Y\to Y) such that

\[
p(Tx)=U(px)\qquad\text{for every }x\in X.
\]

The section is part of the data; the theorem does not invoke an unspecified choice of representatives. The demanded reconstruction is prediction of future reports, not recovery of every original state.

**Theorem 1.** The following conditions are equivalent:

1. A closed report dynamics (U) exists.
2. For all (x,x'), (px=px'\) implies (p(Tx)=p(Tx')\).
3. For all (x), (p(Tx)=p(T(Rx))\).

When they hold, (U=p\circ T\circ s) is the unique closed update. Moreover, (p(T^n x)=U^n(px)) for every natural number (n).

**Derivation.** A factorization through (p) gives condition 2 immediately. Since (p(Rx)=px), condition 2 applied to (x,Rx) gives condition 3. Conversely, condition 3 gives

\[
p(Tx)=p(T(s(px)))=(p\circ T\circ s)(px),
\]

which is condition 1. If (U) closes the report, applying its equation at (s(y)) gives (U(y)=p(T(s(y)))), proving uniqueness. Iteration follows by induction, applying the one-step equation to (T^n x). Separately,

\[
R^2=spsp=sp=R,
\]

but this identity was insufficient to prove any of the three conditions without the hypothesis about (T).

There is a useful linear refinement. Let (V,W) be vector spaces, let (p,s,A) be linear with (ps=I_W), and write (Q=I_V-sp). Every (v\in V) decomposes uniquely as (s(pv)+Qv), with (Qv\in\ker p). Then

\[
pAv=pAs(pv)+pAQv.
\]

Consequently the linear report closes if and only if (pAQ=0). Its unique closed operator is (pAs). In contrast, invariance of the chosen representative subspace (s(W)) is equivalent to (QAs=0). Both conditions together are equivalent to (AR=RA).

These are different defects. The reconstruction residual is (Qv). The normal update of a representative is (QAs(w)). The feedback that makes the report insufficient is (pAQv). A nonzero normal update is not, on its own, a failure of report closure.

For example, with (R=\operatorname{diag}(1,0)) on (\mathbb Q^2), the matrix

\[
A_1=\begin{pmatrix}0&1\\0&0\end{pmatrix}
\]

preserves the representative line but sends hidden information into the report. The matrix

\[
A_2=\begin{pmatrix}0&0\\1&0\end{pmatrix}
\]

has closed first-coordinate reporting but sends representatives out of that line. This checks the direction of the two implications without relying on a verbal analogy.

**Smallest finite worked case.** Take

\[
X=\{a,b,c\},\quad Y=\{0,1\},\quad
p(a)=p(b)=0,\quad p(c)=1,
\]

with (s(0)=a,s(1)=c), and update

\[
T(a)=a,\qquad T(b)=c,\qquad T(c)=c.
\]

The map (R) fixes (a,c) and sends (b) to (a), so (R^2=R). Nevertheless,

\[
p(Ta)=0\ne1=p(Tb),\qquad pa=pb.
\]

No (U) exists. The canonical candidate (pTs) incorrectly predicts report (0) from initial state (b). This is minimal among deterministic finite systems that merge two states and later distinguish their reports: (Y) needs at least two values, and a noninjective surjection onto (Y) then needs at least three states. This minimum counts states, under exactly that task and comparison class.

**Application A: a finite controller or coarse sensor.** Interpret (a,b) as two internal configurations with display (0), and (c) as a configuration with display (1). The common input event is (T). The assumption-preserving map sends internal configuration to (X), display to (p), and the input event to (T). The theorem says exactly when an implementation using only the current display can predict the next display. A more informative report or an explicit memory variable can repair the failure. This is an operational specification, with no physical measurement postulate assumed.

**Application B: two-path relative phase and recombination.** Now explicitly assume the standard finite-dimensional quantum state model, unitary recombination, and the Born probability rule. Also supply the action-to-phase postulate (e^{iS/\hbar}), with (\hbar>0) having units of action. For two coherent alternatives with equal incoming amplitude, write

\[
\psi_\theta=\frac{1}{\sqrt2}(1,e^{i\theta}),\qquad
\theta=\frac{S_2-S_1}{\hbar}.
\]

Let (X) be the (2\times2) density matrices, (p(\rho)) their diagonal probability vector, and (s) the diagonal density matrix with that vector. Thus (R) is dephasing in this basis. Let (T(\rho)=H\rho H^\dagger), where

\[
H=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}.
\]

Then (p(\rho_\theta)=(1/2,1/2)) for all (\theta), while

\[
p(T\rho_\theta)=\left(\frac{1+\cos\theta}{2},
\frac{1-\cos\theta}{2}\right).
\]

In particular, (S_2-S_1=0) and (S_2-S_1=\pi\hbar\pmod{2\pi\hbar}) produce the same initial report but outputs ((1,0)) and ((0,1)). The normalized incoming state, recombiner, and probability rule are supplied assumptions; none follows from the mere existence of an action.

The distinguishing calculation has a completely rational matrix version. Represent a real symmetric matrix by ((a,b,c)), meaning (\bigl(\begin{smallmatrix}a&c\\c&b\end{smallmatrix}\bigr)). Then

\[
T(a,b,c)=\left(\frac{a+b+2c}{2},\frac{a+b-2c}{2},\frac{a-b}{2}\right).
\]

The inputs ((1/2,1/2,\pm1/2)) are valid pure density matrices, their reconstruction residuals are the off-diagonal entries, and (pTQ) sends those entries to ((\pm1/2,\mp1/2)). This is an explicit assumption-preserving instance of the linear theorem. It does not require a continuum wave equation.

**What is bridged.** Report-fiber loss and retraction residual are connected to a specified dynamical prediction task. The phase example gives observable consequences under a stated recombiner. No Bell non-gluing follows: there is no family of Bell contexts or joint-distribution demand in this theorem.

**Failed attempt retained.** The implication “(R^2=R), therefore the reconstructed state has the same future reports” fails in the three-state example. The weaker implication “hidden information exists, therefore a given update reveals it” also fails: take (T=I), for which every report closes regardless of how much it forgets. Likewise, replacing the feedback test (pAQ=0) by the normal test (QAs=0) fails for (A_1).

**Independent Lean and Rust check.** A new Lean target could have this exact statement, with `ReportClosed` defined as the existential factorization above:

```lean
theorem report_closed_iff_fiber_constant
    {X Y : Type} (p : X → Y) (s : Y → X) (T : X → X)
    (hs : ∀ y, p (s y) = y) :
    ReportClosed p T ↔
      ∀ x x', p x = p x' → p (T x) = p (T x')
```

Prove this by substitution and the supplied section, then prove the reconstruction criterion and the iteration lemma. Use `Fin 3` and `Fin 2` for the explicit counterexample. A separate rational-matrix lemma should check both density inputs and the displayed formula for (T); the general physical interpretation is not a Boolean consequence.

Proposed Rust checks `report_closure_three_state` and `hadamard_report_feedback` should independently enumerate same-report state pairs and compute the rational matrices. The first should test the fiber condition directly, not call the candidate reconstructed update as its own oracle. Bounds and table lengths must be checked. A killing mutation is to check the closure equation only on chosen representatives: that mutated criterion accepts the three-state example, while direct evaluation at (b) refutes it. A second mutation that erases (c) before the matrix update must fail the expected outputs ((1,0)) and ((0,1)).

**Limitations and rank.** This is the first formalization priority: a three-state counterexample and a two-dimensional rational quantum example test a general theorem with no analytic prerequisites. The criterion is for the declared update or family of updates; it does not say that a report fails every task. Choosing (s) does not recover the original state, make the section continuous, or establish a natural section. Its ranking criterion is exact agreement between an independently tested fiber condition and the factorization theorem, followed by the smallest faithful interference instance.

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

**Proposal 3: A Laplacian defect quantitatively detects distance from a harmonic reconstruction, under a coercivity hypothesis.**

**Definitions and hypotheses.** Let (\mathcal H) be a real Hilbert space, (K) a symmetric nonnegative operator with declared domain, and (M=\ker K). Supply the orthogonal projection (P) onto (M), with (P\) and (Q=I-P\) preserving the operator domain. Assume a positive constant (\lambda\) such that

\[
\langle r,Kr\rangle\ge\lambda\|r\|^2
\quad\text{for every }r\in\operatorname{dom}(K)\cap M^\perp.
\]

For (a\in\operatorname{dom}(K)), define the report (p(a)=Pa\in M), use inclusion (s:M\hookrightarrow\mathcal H), and define the reconstruction residual (r=Qa). The equation defect is (\delta(a)=Ka). The gap inequality is a hypothesis, not a consequence of merely having an idempotent map.

**Theorem 3.** Under these hypotheses,

\[
\delta(a)=Kr,\qquad
\lambda\|r\|\le\|\delta(a)\|,
\qquad
\delta(a)=0\Longleftrightarrow a=Pa.
\]

**Derivation.** Since (Pa\in\ker K), (Ka=KQa=Kr). Also

\[
\lambda\|r\|^2
\le\langle r,Kr\rangle
=\langle r,Ka\rangle
\le\|r\|\,\|Ka\|.
\]

For (r\ne0), divide by (\|r\|); for (r=0), the inequality is immediate. The equivalence follows from the bound in one direction and (KPa=0) in the other. This gives an actual error estimate, not just an existence assertion. It specifically concerns projection onto a known operator kernel.

**Finite realization and smallest worked case.** For a finite connected undirected graph with positive symmetric edge weights (w_{ij}), put

\[
(La)_i=\sum_jw_{ij}(a_i-a_j),\qquad
Pa=\left(\frac1n\sum_i a_i\right)\mathbf1.
\]

Using each undirected edge once,

\[
a^TLa=\sum_{\{i,j\}\in E}w_{ij}(a_i-a_j)^2.
\]

Thus (La=0\) forces equality across every edge and hence constant (a\); conversely constants are killed by (L\). The operator is symmetric nonnegative, and its least positive eigenvalue supplies the finite gap. No general density-operator assertion is needed.

The smallest connected graph with a nonconstant vertex function has two vertices and one edge. For weight one,

\[
L=\begin{pmatrix}1&-1\\-1&1\end{pmatrix},\quad
a=(1,2),\quad Pa=(3/2,3/2),
\]

\[
r=(-1/2,1/2),\qquad La=(-1,1),\qquad
a^TLa=1.
\]

Here (\lambda=2\), (\|r\|^2=1/2\), and (\|La\|^2=2\), so the squared bound (\lambda^2\|r\|^2\le\|La\|^2\) is an equality. All these checks use rational arithmetic. If an amplitude norm of one is desired, scale by (1/\sqrt5\); the rational version is the simpler exact test. The minimum counts vertices among connected graphs with a nonzero harmonic reconstruction residual.

**Application A: the supplied classical-branch Schrödinger residual, with extra analytic hypotheses made explicit.** Supply (\hbar,m>0\), a real potential (V\), a smooth positive amplitude (a\), a smooth real phase (W\), and no vector potential. Let

\[
\psi=ae^{iW/\hbar},\qquad k=\frac{\hbar^2}{2m}.
\]

Define the Schrödinger defect with an explicit sign convention by

\[
\mathcal D(\psi)=i\hbar\partial_t\psi+k\Delta\psi-V\psi.
\]

Direct product differentiation gives

\[
e^{-iW/\hbar}\mathcal D(\psi)
=-a\left(W_t+\frac{|\nabla W|^2}{2m}+V\right)
+k\Delta a
+i\hbar\left(a_t+\frac{\nabla a\cdot\nabla W}{m}
+\frac{a\Delta W}{2m}\right).
\]

For clarity, the intermediate identities are

\[
\partial_t\psi=e^{iW/\hbar}(a_t+iaW_t/\hbar),
\]

\[
\Delta\psi=e^{iW/\hbar}
\left(\Delta a+\frac{2i}{\hbar}\nabla a\cdot\nabla W
+\frac{i}{\hbar}a\Delta W-\frac{a}{\hbar^2}|\nabla W|^2\right).
\]

Classical Hamilton–Jacobi makes the real bracket vanish. Continuity for (\rho=a^2\),

\[
\partial_t(a^2)+\operatorname{div}(a^2\nabla W/m)=0,
\]

is (2a\) times the imaginary bracket; positivity of (a\) permits division. Thus

\[
\mathcal D(\psi)=k e^{iW/\hbar}\Delta a.
\]

This reproduces the identity stated in the supplied review under its stated hypotheses; it is not an independent inspection of the paper or its Lean file. The coefficient and complex exponential are nonzero, so exactness of this classical branch is equivalent to (\Delta a=0\).

To apply Theorem 3 quantitatively, add an analytic setting where its hypotheses hold. For example, take a connected compact Riemannian manifold without boundary, use the Riemannian volume and Laplacian, take (K=-\Delta\), and supply the appropriate smoothness/domain conditions and Poincaré gap (\lambda_1>0\). Integration by parts gives

\[
\int a(-\Delta a)=\int|\nabla a|^2,
\]

so harmonic amplitudes are constant. With (P\) the spatial average, the assumption-preserving map is

\[
\mathcal H\mapsto L^2(M),\quad K\mapsto-\Delta,
\quad r\mapsto a-\bar a,
\quad\mathcal D(\psi)\mapsto-k e^{iW/\hbar}Ka.
\]

Multiplication by (e^{iW/\hbar}\) preserves the (L^2\) norm, yielding

\[
\|\mathcal D(\psi)\|_2\ge k\lambda_1\|a-\bar a\|_2.
\]

A normalized positive exact classical branch in this setting must have (a=\operatorname{Vol}(M)^{-1/2}\). This is a necessary amplitude condition, not a general construction of an admissible phase or propagator. A globally real smooth phase on a closed manifold can impose further restrictions; angle-valued or multiple phase branches require a different statement.

The dimensions also matter: (\Delta a/a\) has units of inverse length squared, so (k\Delta a/a\) is an energy. Dividing the exact Schrödinger condition by positive (a\) gives the additional potential

\[
Q_{\rm quantum}=-\frac{\hbar^2}{2m}\frac{\Delta a}{a},
\]

with equation (W_t+|\nabla W|^2/(2m)+V+Q_{\rm quantum}=0\). This is the usual conditional rewriting of the supplied Schrödinger model, not a derivation of that model from classical action.

As a separate explicit failure on the line, choose (W=0,V=0\) and

\[
a(x)=(\alpha/\pi)^{1/4}e^{-\alpha x^2/2},\qquad\alpha>0.
\]

It has (\int a^2=1\), is stationary, and satisfies the classical continuity and Hamilton–Jacobi equations. But (a''=(\alpha^2x^2-\alpha)a\), so (\mathcal D(\psi)(0)=-k\alpha a(0)\ne0\). Here (\alpha\) has units of inverse length squared. This calculation uses the displayed functions; it makes no claim about every theorem in the cited paper.

**Application B: graph relaxation and an exactly closed coarse report.** For the same weighted graph, prescribe

\[
\dot a=-\kappa La,\qquad\kappa>0.
\]

The report (Pa\) is constant because (PL=0\). Yet a nonconstant state has nonzero equation defect (La\) and reconstruction residual (Qa\). Moreover,

\[
\frac d{dt}\|Qa\|^2=-2\kappa\langle Qa,LQa\rangle
\le-2\kappa\lambda\|Qa\|^2.
\]

Thus the residual controls convergence to the reconstructed constant state. This application is a graph diffusion/consensus model supplied as dynamics, not a discretized Schrödinger equation.

For a fully rational one-step version in the two-vertex example, let (T=I-L/4\). Then (T(1,2)=(5/4,7/4)\), the mean stays (3/2\), and the reconstruction residual halves. The map from Theorem 3 is literally (K=L\) and (P=\) averaging. Relative to Proposal 1, the mean report is dynamically closed although the fine state is not at equilibrium. This distinguishes an equation residual from hidden-to-visible feedback.

**What is bridged.** Operator defect and distance to a specified retraction are connected quantitatively. Under separately supplied analytic and physical hypotheses, the reviewed action–amplitude residual is an instance. There is no contextual non-gluing theorem here. The graph is not a proof that a continuum physical system is accurately discretized.

**Failed attempts retained.** First, “nonconstant amplitude always prevents a classical branch from being exact” is false without the domain/boundary restrictions. On the open interval (0<x<1\), (a(x)=\sqrt{3/7}(1+x)\) is positive, normalized, nonconstant, and harmonic. With (W=V=0\) it satisfies both interior equations exactly. Whether it belongs to a specified self-adjoint boundary-value problem is a separate question. Second, if the graph is disconnected, a vector constant separately on components can be nonconstant globally with (La=0\); connectivity cannot be omitted. Third, amplitude averaging is not a normalization-preserving quantum state reconstruction: for (a=(1,2)/\sqrt5\), (\|Pa\|^2=9/10\). Treating (P\) as a quantum channel would therefore be an invalid inference.

**Independent Lean and Rust check.** First prove a finite rational lemma that the graph quadratic form is the sum of weighted edge squares, and a connectedness lemma identifying the kernel. For the smallest slice, proposed Lean target `two_vertex_laplacian_defect` can state the exact polynomial identities

\[
L(x,y)=(x-y,y-x),\quad
L(x,y)=2\bigl((x,y)-((x+y)/2,(x+y)/2)\bigr)
\]

over (\mathbb Q\), together with (L(x,y)=0\leftrightarrow x=y\). These do not require square roots or a spectral library. A distinct Hilbert-space theorem should state all domain and coercivity assumptions before proving the estimate. The analytic Schrödinger identity, integration by parts, exponential modulus, Gaussian admissibility, and any solution existence must be separate obligations. The supplied Boolean theorem discharges none of them; an algebraic differentiation interface is also not a construction of continuum solutions.

Proposed Rust check `two_vertex_laplacian_residual` should compute the displayed vectors, the energy identity, the squared gap bound, and the rational relaxation step. Mutating the defect to (L(Pa)\) incorrectly reports zero for (a=(1,2)\) and must be killed. Removing the edge gives a second control that must invalidate the connected-kernel conclusion. A separate symbolic or formally differentiated Gaussian check can test the residual identity later; a finite graph calculation must not be reported as that analytic check.

**Limitations and rank.** This is fourth in formalization priority because its most interesting application needs domains, boundary conditions, differentiability, and an analytic gap that are not supplied by existing Boolean evidence. Rank it by whether the exact gap assumptions and PDE domains are discharged, and by whether the claimed estimate retains its physical units. Its finite graph theorem is ready for a small independent check; continuum existence, kernel composition, measure choice, convergence, normalization of propagators, and general product-state geometry remain outside it.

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

The proposed execution order is therefore **1, 4, 2, 3**. That order ranks finite auditability and protection against a false unification before analytic ambition. All four deserve rejection if their advertised minimal counterexample or mutation does not behave as stated.

| Proposal | Exact finite object | What its theorem connects | Extra requirements for the physical interpretation |
|---|---|---|---|
| 1. Dynamic sufficiency | Three-state update; rational two-level matrices | Fiber ambiguity, reconstruction, and future reports | A declared update; for interference, phase postulate, unitary apparatus, and Born rule |
| 2. Cycle holonomy | Binary triangle and four-cycle | Global lift, cycle residual, and restricted contextual tables | Action additivity and phase correspondence; for Bell, specified contexts and local-model assumptions |
| 3. Laplacian defect | Two-vertex weighted graph | Operator residual and distance to harmonic reconstruction | PDE regularity, domain, boundary conditions, gap, and the supplied Schrödinger model |
| 4. Positive-feasibility control | Sixteen signed assignments; one (2\times2\) matrix | Failure of admissible realization despite affine reconstruction | The actual admissible cone and measurement model |

No proposal derives a metric, proper time, or a clock comparison, so none is offered as a result about relativity. No proposal constructs a path-integral measure or proves propagator composition or convergence. The concrete mathematical progress is four falsifiable statements with distinct reconstruction demands; every analytic and physical map above remains conditional on its explicitly stated assumptions.
