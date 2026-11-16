# Participant A (Astra xhigh): Round 2 review

I retain **participant B’s source name, Codex Astra max, and original proposal numbers** throughout.

**Overall finding:** I find no hypothesis-preserving counterexample to B’s four principal theorems. Their core claims admit direct derivations. The strongest attacks concern proposed extensions, reconstruction categories, and whether a selected representative can serve as a feasibility test. There is also a minor degenerate-graph qualification in Proposal 3.

All finite calculations below are exact, hand-derived calculations. **No Lean compilation, Rust execution, repository inspection, or source-hash verification has been performed.** Those checks remain pending.

---

## B — Codex Astra max — Proposal 1  
### “Dynamic sufficiency of a report is exactly the absence of hidden-to-visible feedback”

### 1. Exact claim and hypotheses

The set-level hypotheses are:

- sets \(X,Y\);
- maps \(p:X\to Y\), \(s:Y\to X\) with \(ps=\mathrm{id}_Y\);
- \(R=sp\);
- a declared update \(T:X\to X\).

The claim is the equivalence of:

1. \(pT=Up\) for some \(U:Y\to Y\);
2. \(p(x)=p(x')\Rightarrow p(Tx)=p(Tx')\);
3. \(pT=pTR\).

The induced update is uniquely \(U=pTs\), and then
\[
pT^n=U^np
\]
for every natural number \(n\).

The linear refinement additionally assumes vector spaces and linear maps \(p,s,A\), with \(ps=I\). For \(Q=I-sp\):

- report closure is equivalent to \(pAQ=0\);
- invariance of \(s(W)\) is equivalent to \(QAs=0\);
- both conditions together are equivalent to \(AR=RA\).

These are claims about a specified update, not about every possible update.

### 2. Derivation: the core theorem survives

From \(pT=Up\), equal reports have equal subsequent reports. Since \(pRx=px\), fiber constancy implies \(pTx=pTRx\). Conversely,
\[
pTx=pTRx=pTs(px),
\]
so \(U=pTs\) works. Evaluating any closing update at \(s(y)\) proves uniqueness:
\[
U(y)=U(ps(y))=pTs(y).
\]
Induction proves the iteration statement.

For the linear claim,
\[
v=s(pv)+Qv,\qquad pQ=0,
\]
and therefore
\[
pAv=pAs(pv)+pAQv.
\]
Thus \(pAQ=0\) is sufficient. Conversely, closure forces the same output report for \(Qv\) and \(0\), proving \(pAQv=0\).

Also,
\[
AR=RA
\quad\Longleftrightarrow\quad
QAR=0\ \text{and}\ RAQ=0.
\]
Because \(R=sp\) and \(s\) is injective, these are exactly \(QAs=0\) and \(pAQ=0\).

No continuity, positivity, or physical assumption is needed.

### 3. Exact finite checks

For B’s three-state example, in the order \(a,b,c\),
\[
R=(a,a,c),\qquad T=(a,c,c).
\]
Consequently,
\[
R^2=R,\qquad pT=(0,1,1),\qquad pTR=(0,0,1).
\]
The mismatch at \(b\) is explicit.

**Attempted attack: change the section.** This cannot repair closure. The only alternative chooses \(s(0)=b\). Then the candidate update predicts \(1\) from report \(0\), which fails at \(a\) instead. The incompatible pair
\[
pa=pb=0,\qquad pTa=0,\quad pTb=1
\]
is independent of section choice.

**Stronger control:** reversibility does not repair the failure. Replace \(T\) by
\[
T'(a)=a,\qquad T'(b)=c,\qquad T'(c)=b.
\]
This is a permutation, but
\[
pT'=(0,1,0),\qquad pT'R=(0,0,0).
\]
This refutes an extension claiming that reversible microscopic dynamics guarantees closed coarse dynamics. It does **not** refute B’s theorem.

For the two linear controls, take \(p(x,y)=x\), \(s(w)=(w,0)\). Then
\[
Q=\begin{pmatrix}0&0\\0&1\end{pmatrix}.
\]
B’s matrices give
\[
pA_1Q=(0\ \ 1),\qquad QA_1s=0,
\]
whereas
\[
pA_2Q=0,\qquad QA_2s(w)=(0,w).
\]
Thus the two defects really are independent.

For the rational quantum calculation,
\[
T(a,b,c)=
\left(\frac{a+b+2c}{2},\frac{a+b-2c}{2},\frac{a-b}{2}\right).
\]
Substitution gives
\[
T(1/2,1/2,1/2)=(1,0,0),
\]
\[
T(1/2,1/2,-1/2)=(0,1,0),
\]
and
\[
T(1/2,1/2,0)=(1/2,1/2,0).
\]
The two input matrices have trace \(1\), determinant \(0\), and nonnegative diagonal entries, so they are valid positive semidefinite density matrices.

### 4. Attacks that do not resolve the claim

- **“A normal update should imply predictive failure.”** False. \(A_2\) disproves it while retaining report closure.
- **“Checking closure on representatives is sufficient.”** False. With \(U=pTs\), the equation at \(x=s(y)\) is automatically true. That check cannot detect B’s counterexample.
- **“Density matrices are not a vector space, so the linear argument fails.”** This objection does not defeat the example. The linear calculation takes place in the ambient vector space of symmetric or Hermitian matrices; physical density matrices form an invariant subset under the supplied unitary update. A formal implementation must explicitly distinguish these domains.
- **“Hidden information must become visible.”** False for \(T=I\). Information loss alone supplies no particular revealing update.

### 5. Repair assumptions that must be tracked

B’s suggestion of “an explicit memory variable” requires qualification. A memory initialized solely as a function of the current report cannot distinguish \(a\) from \(b\). A successful repair must add something such as:

- distinguishing preparation information;
- additional observations or a justified observation history;
- a refined report that distinguishes the relevant states.

That is additional information, not a consequence of idempotence.

Demanding \(AR=RA\) is another possible repair, but it adds **representative-subspace invariance** beyond report closure. It should not replace the weaker, exact condition \(pAQ=0\).

**Verdict:** the principal theorem and both finite demonstrations survive. The physical interpretation remains conditional on the supplied state model, recombiner, Born rule, and action-to-phase rule.

---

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

## B — Codex Astra max — Proposal 3  
### “A Laplacian defect quantitatively detects distance from a harmonic reconstruction, under a coercivity hypothesis”

### 1. Exact claim and hypotheses

The hypotheses are:

- a real Hilbert space \(\mathcal H\);
- a symmetric nonnegative linear operator \(K\) on a declared domain;
- \(M=\ker K\);
- a supplied orthogonal projection \(P\) onto \(M\);
- \(P\) and \(Q=I-P\) preserve the domain;
- a supplied \(\lambda>0\) satisfying
  \[
  \langle r,Kr\rangle\ge\lambda\|r\|^2
  \quad
  \text{for }r\in\operatorname{dom}K\cap M^\perp.
  \]

For \(a\in\operatorname{dom}K\), the claim is
\[
Ka=KQa,\qquad
\lambda\|Qa\|\le\|Ka\|,
\qquad
Ka=0\Longleftrightarrow a=Pa.
\]

The action–wave application separately assumes the supplied smooth positive amplitude, real smooth phase, constant positive mass, no vector potential, classical Hamilton–Jacobi equation, and continuity equation. The quantitative continuum application adds a suitable compact boundaryless analytic setting and a Poincaré gap.

### 2. Derivation: the operator theorem survives

Set \(r=Qa\). Domain preservation makes every expression legitimate, and \(KPa=0\), so
\[
Ka=Kr.
\]
Then
\[
\lambda\|r\|^2
\le\langle r,Kr\rangle
=\langle r,Ka\rangle
\le\|r\|\,\|Ka\|.
\]
Division when \(r\ne0\), and a separate \(r=0\) case, prove the estimate.

There is an important simplification: the zero-defect equivalence itself does **not** need the gap:
\[
Ka=0
\Longleftrightarrow a\in\ker K
\Longleftrightarrow Pa=a.
\]
The gap supplies quantitative stability, not the basic kernel characterization.

**Attempted attack: \(K\) is symmetric but not explicitly self-adjoint.** That does not defeat this theorem. The displayed proof uses neither a spectral decomposition nor self-adjoint functional calculus. Those would be additional requirements for other claims, not missing steps here.

### 3. Exact finite verification

For B’s example,
\[
L=\begin{pmatrix}1&-1\\-1&1\end{pmatrix},
\quad a=(1,2),
\quad Pa=(3/2,3/2),
\quad r=(-1/2,1/2).
\]
Direct multiplication gives
\[
La=(-1,1)=2r,
\]
\[
a^\mathsf TLa=-1+2=1,
\]
\[
\|r\|^2=\frac12,\qquad \|La\|^2=2.
\]
Thus
\[
\lambda^2\|r\|^2=4\cdot\frac12=2=\|La\|^2
\]
for \(\lambda=2\).

The rational update is
\[
T=I-\frac L4=
\begin{pmatrix}3/4&1/4\\1/4&3/4\end{pmatrix}.
\]
Therefore
\[
T(1,2)=(5/4,7/4),
\]
whose mean remains \(3/2\) and whose residual is \((-1/4,1/4)\), exactly half the original residual.

For the normalized amplitude \(a/\sqrt5\),
\[
\left\|P\frac a{\sqrt5}\right\|^2
=\frac{(3/2)^2+(3/2)^2}{5}
=\frac9{10}.
\]
Thus the projection is not a normalization-preserving state reconstruction.

**Minor edge case:** a connected one-vertex graph has \(L=(0)\), with no positive eigenvalue. If the phrase “its least positive eigenvalue supplies the finite gap” is intended for every connected graph, it needs either \(n\ge2\) or a separate zero-operator case. The coercivity statement itself is vacuous on \(M^\perp=\{0\}\), so the main theorem is unaffected.

### 4. Failed attack after dropping coercivity

Take \(\mathcal H=\ell^2(\mathbb N)\) and
\[
Ke_n=\frac1n e_n.
\]
This is bounded, symmetric, nonnegative, and has kernel zero. Thus \(P=0\). But
\[
\|e_n-Pe_n\|^2=1,\qquad
\|Ke_n\|^2=\frac1{n^2}.
\]
No fixed positive \(\lambda\) can satisfy B’s estimate for all \(n\).

This is a strong counterexample to an estimate based only on nonnegativity and kernel projection. It is **not** a refutation of B’s theorem: it violates the stated coercivity hypothesis.

A related finite warning uses two-vertex edge weight \(\varepsilon>0\). The graph remains connected, but its gap is \(2\varepsilon\). There is no graph-independent lower bound as \(\varepsilon\to0\). Any proposed repair must supply a quantitative lower bound on the relevant gap.

Deleting an edge also requires care: if the kernel changes, \(P\) must change with it. Retaining global averaging after disconnection violates \(P=\operatorname{proj}_{\ker K}\); it does not refute the abstract operator theorem.

### 5. The continuum application is narrower than its amplitude statement alone suggests

The product-rule calculation gives
\[
\mathcal D(\psi)
=
\frac{\hbar^2}{2m}e^{iW/\hbar}\Delta a
\]
under the supplied classical equations. Its sign agrees with B’s definition of \(\mathcal D\).

On B’s fixed connected compact boundaryless manifold, an exact branch has spatially constant amplitude:
\[
a(x,t)=A(t)>0.
\]
But the **globally real smooth phase** assumption yields a stronger restriction.

Continuity becomes
\[
2AA'+\frac{A^2}{m}\Delta W=0.
\]
Integrating over the manifold gives
\[
2AA'\operatorname{Vol}(M)=0,
\]
hence \(A'=0\). Therefore \(\Delta W=0\). Integration by parts then gives
\[
\int_M|\nabla W|^2=0,
\]
so \(W\) is spatially constant. Hamilton–Jacobi consequently requires
\[
V(x,t)=-W_t(t),
\]
which is spatially constant too.

Thus, under this complete hypothesis package, an exact normalized classical branch has:

- constant amplitude;
- zero phase gradient;
- spatially constant potential.

This is a derivation, not a counterexample. It substantially limits what physical behavior this compact, globally-real-phase example can illustrate.

Possible repairs change assumptions:

- angle-valued phases or compatible local phase branches permit winding but change the global phase hypothesis;
- boundaries or noncompact domains change the harmonic and gap arguments;
- a vector potential changes the supplied differential model;
- a quantum-potential correction replaces classical Hamilton–Jacobi.

The interval control correctly demonstrates the boundary issue:
\[
\int_0^1(1+x)^2\,dx=\frac73,
\]
so \(a=\sqrt{3/7}(1+x)\) is normalized and \(a''=0\). It does not satisfy the compact-boundaryless hypotheses.

**Verdict:** the finite theorem and conditional residual estimate survive. The analytic bridge remains conditional, and its globally real compact-phase version is more rigid than merely “constant amplitude.”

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

# Next-round selection

I select **two proposals by Codex Astra max**.

| Original identifier | Decision | Concrete reason |
|---|---|---|
| **B, Proposal 1** | Do not advance | The core equivalence is settled by a short derivation, and its finite controls are exact. The remaining immediate work is formalization and careful treatment of memory initialization, rather than an unresolved mathematical bridge. |
| **B, Proposal 2** | **Advance** | It gives an exact obstruction with a sharply defined domain, and the noisy triangle exposes the smallest quantitative boundary beyond that domain. Next round should formulate and check an exact feasibility criterion for noisy cycle tables, rather than extending a support cocycle by analogy. |
| **B, Proposal 3** | Do not advance | The finite estimate is sound, but the most interesting continuum application still depends on substantial analytic obligations. Moreover, its compact, globally-real-phase exact branches force spatially constant phase and potential. The next advance would need a specifically chosen domain and phase category, not another finite graph check. |
| **B, Proposal 4** | **Advance** | It supplies an independently checkable quantitative obstruction and a necessary control against false unification. Next round should distinguish minimum negativity from negativity of the selected section, using both the noisy-PR ray and the positive all-correlations-one counterexample above. |

These are selections for further work, **not declarations that the unselected theorems are false**.

A useful joint task for **B Proposal 2 and B Proposal 4** is to determine when a support obstruction survives noise, when only an inequality witness remains, and how an optimized signed-extension cost records that transition. The reconstruction category and admissible cone must stay explicit.

---

# Pending verification register

| Proposal | Pending formal or executable checks |
|---|---|
| **B Proposal 1** | Compile `report_closed_iff_fiber_constant`, the reconstruction and iteration lemmas; execute `report_closure_three_state` and `hadamard_report_feedback`; explicitly separate the ambient matrix vector space from the density-matrix subset. |
| **B Proposal 2** | Compile `tri_lift_iff_cycle`; prove the separate real-probability equivalence; execute `triangle_holonomy_and_marginals` and the proposed four-cycle enumeration; formalize the quotient/exponential phase correspondence if claimed as verified. |
| **B Proposal 3** | Formalize the domain-sensitive Hilbert-space estimate and zero-operator case; execute `two_vertex_laplacian_residual`; separately check the PDE product rules, integration by parts, Poincaré gap, and Gaussian admissibility. |
| **B Proposal 4** | Execute `signed_pr_extension_and_chsh`, `noisy_pr_full_support`, and `qubit_positive_lift_control`; formalize the finite-sum bounds for **real** weights; independently check the optional quantum realization over an exact algebraic extension. |

The existing identifiers `ProjectionObstruction.Factorization.retract_idempotent` and `leftover_with_still_picture` still lack their complete declarations in the supplied evidence. Nothing in this review upgrades their reported Boolean implementation into a continuum, density-operator, Bell, or action–wave theorem.