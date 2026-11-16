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
