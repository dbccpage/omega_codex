# What a Repair Must Preserve

## Finite obstruction certificates, structural growth, and Regge geometry

**Jeremy H. Carroll**  
**Standalone working edition — 10 December 2026**  
**Companion:** [claim ledger and standalone checks](paper_claim_ledger.md)  
**GR090 integration addendum (§12):** PO-035 R01–R04 integrated at `REQUIRES_CORRECTION`, twelve source papers dispositioned, Slice B finite mechanisms mechanized at the tightened scope of §12.4.1; P01–P29 and O01–O08 unchanged. No derivation of GR, Lorentz invariance, a continuum limit, or dynamical halting is claimed; those bridges remain **OPEN**. **AuthorityEffect: None.**

## Abstract

A residual becomes an obstruction only relative to specified operations that are allowed to remove it. We study finite data modulo a linear repair map, using a weighted \(\ell^1\) quotient norm and independently checkable primal–dual certificates. For a cochain segment, this quotient fits into a short exact sequence whose kernel is cohomology and whose image records failure of closure. The distinction explains how attaching a face can remove a cohomology class, create a finite spectral gap, and leave every old repair residual unchanged. For a change of representation, preservation of obstruction is controlled by the induced quotient map: injectivity of the raw data map alone is insufficient. We give an exact criterion for reflecting zero, a telescoping residual-loss identity, and a factorization criterion for observable recovery.

These results organize several geometric constructions. A six-sector simplicial star realizes identity and half-turn return from consistent edge lengths. An analytic family of four-dimensional Regge metrics disproves a universal scalar coboundary identity for deficit angles, while retaining the role of ordered, transported holonomies. Squared-edge interpolation gives a global \(\ell^1\) bound for the dihedral phase of any two nondegenerate Euclidean tetrahedra. We also prove that a standard coexact gradient direction can increase an \(\ell^1\) residual for every positive step size, and give a local nonlinear exclusion certificate with an explicit remainder budget. A finite Gram residual measures completeness of a declared preparation family. We relate it to Venkatesa Chandrasekaran’s proposed null-cone quantization and test the boundary gluing identity on independently supplied complex data. Together these constructions specify what a finite witness establishes, what a structural extension changes, and what additional hypotheses a continuum or physical interpretation requires.

**Keywords:** quotient norm; obstruction; cohomology; exact certificate; Regge calculus; holonomy; observation; Gram matrix.

## A reading route from comparisons to geometry

Hector’s two cameras record a clock, a person, and a sandwich changing in each of two places. Someone sets an hour of one recording beside a year of the other. What in the recordings warrants matching those stretches? In Carlo Rovelli’s satellite example, the base receives a transmitted clock reading and reads its own clock at reception. Reception supplies the pairing. Given the physical model and its initial data, GR constrains which pairs can occur. Hector’s earlier question is how the parties could warrant a comparison while the identities of what they compare are still at issue. [Hector’s Bucket 001](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/ideas/hectors_bucket_001_comparison_of_comparisons.md) · [Rovelli, §III, p. 3](docs/partial_observables.pdf#page=3)

We can ask a narrower question once each clock has an observer, a record of local succession, and specified pairs of events. Could we shift each clock’s zero so that every matched pair agrees? On a connected finite comparison graph with reversible edges and rational offsets, the answer is yes exactly when the offsets sum to zero on every closed walk. Going around a triangle can expose a discrepancy that any one pair of clocks could absorb. This is a result about clock **origins**. A comparison of rates or a physical account of the stipulated hour and year would require more. Under the special-relativistic terms of II.2/II.4 of the [Two Ships specification](docs/papers_and_derivations.md), its §7 supplies one such comparison: Doppler factor `17532` gives `35064` traveller ticks against `307371025` home ticks, one hour against one Julian year to five digits. [Clock comparison in Lean](lean4/WitnessedDifference/ClockComparison.lean)

The hollow triangle in [P07](#p07) gives that discrepancy a geometric setting. Attaching its face makes a new test possible while the price of the old repairs stays fixed. To speak of the shape of a simplex we next **supply squared edge lengths**. A Gram matrix then gives a determinant test, and the Cayley–Menger identity relates that determinant to the squared volume. To transport a frame around a hinge we also need compatible face data, a choice of plane and orientation, and sector angles consistent with the metric. The bundled rational examples exhibit both identity return and noncommuting returns. [Squared-edge algebra](lean4/WitnessedDifference/CayleyMengerSchlafli.lean) · [Metric hinge transport](lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean)

An equation of motion requires a choice of action, allowed variations, and fixed boundary data. For a finite three-dimensional complex of box cells with quarter-turn dihedral angles, changing one zone length by an integer step changes the action by that step times the zone’s total deficit. Stationarity for all variations fixing boundary zones is equivalent to zero total deficit in every free zone. In the simplicial problem of [P19](#p19), the angles can themselves vary with the lengths. Recovering continuum Einstein dynamics would require a specified family of such metrics, a controlled limit of their stationarity equations, and a boundary observable that can be compared across that family. [Box-cell variation in Lean](lean4/WitnessedDifference/BoxReggeAction.lean) · [Open constructions O01–O07](paper_claim_ledger.md#5-active-construction-obligations)

[Section 9.3](#null-cone) follows Chandrasekaran from a clock defined by null focusing to a proposed equality between two boundary measurements. The finite example computes both measurements independently.

## 1. The question and its supplied terms

Suppose a calculation encounters a residual that cannot be removed by its present moves. There are several possible next actions: change the datum, admit additional moves, extend the carrier, or change the representation in which the residual is observed. These actions have different mathematical effects. A useful obstruction theory must say which action has occurred and what survives it.

The question of this paper is:

> When a residual disappears, has an allowed repair removed it, has a larger system changed the available repairs, or has the report ceased to distinguish it?

We begin with finite vector spaces, maps, and positive weights. Their admission is explicit. The results do not require a claim that these mathematical objects, spacetime, or a physical observer have already been derived from a more primitive ontology. This gives the obstruction-removal/structure-building program a definite mathematical interface: every move acts on declared terms, and every successful repair has a witness that can be checked in those terms.

<a id="p01"></a>

**Definition 1 — repair datum [P01].** A finite linear repair datum consists of

\[
U=\mathbb R^n,\qquad V=\mathbb R^m,\qquad D:U\to V,
\qquad a_i>0,\qquad \omega\in V.
\]

The allowed repairs are the vectors in \(\operatorname{im}D\). We write

\[
\|r\|_{1,a}=\sum_{i=1}^m a_i|r_i|,
\qquad
\Phi_{D,a}(\omega)=\inf_{\alpha\in U}\|\omega-D\alpha\|_{1,a}.
\tag{1}
\]

The weights specify the price or normalization of each residual component. If components have different physical units, the weights must account for them. Positive weights are essential: a zero-weight coordinate would introduce an additional invisibility not supplied by \(D\).

The choice of \(\ell^1\) expresses additive absolute residual cost. Counting or multiplicity alone does not force this choice. Other norms give other costs on the same quotient. In finite dimension, changing from a positive \(\ell^1\) norm to a positive \(\ell^2\) norm does not change whether a datum belongs to the same repair image.

The central results are self-contained finite arguments. Standard imported results are cited where used. The companion ledger records source provenance, historical corrections, executable finite checks, and the exact status of claims that require further construction. No claim of priority is made for the standard algebra or for the elementary extensions proved here.

## 2. A quotient residual and its certificate

### 2.1 The quotient norm

<a id="p02"></a>

**Theorem 2 — residual norm [P02].** The infimum in (1) is attained. It defines a norm on

\[
Q_D=V/\operatorname{im}D.
\]

In particular,

\[
\begin{aligned}
\Phi_{D,a}(\omega)&=0\iff\omega\in\operatorname{im}D,\\
\Phi_{D,a}(\omega+D\gamma)&=\Phi_{D,a}(\omega),\\
\Phi_{D,a}(t\omega)&=|t|\Phi_{D,a}(\omega),\\
\Phi_{D,a}(\omega+\nu)&\le\Phi_{D,a}(\omega)+\Phi_{D,a}(\nu),\\
|\Phi_{D,a}(\omega)-\Phi_{D,a}(\nu)|&\le\|\omega-\nu\|_{1,a}.
\end{aligned}
\tag{2}
\]

**Proof.** The image of \(D\) is a closed subspace of a finite-dimensional normed space. A minimizing sequence of image vectors can be restricted to a bounded set: if \(\|\omega-y\|_{1,a}\) is bounded, then so is \(\|y\|_{1,a}\). A convergent subsequence therefore attains the distance. Positivity of the weights and closedness of the image give zero separation. Translation by \(D\gamma\), scaling of repair variables, and the triangle inequality prove the remaining statements. \(\square\)

The residual norm records what the declared repairs cannot remove. It does not by itself select a unique representative or a unique repairing potential. Multiple optimal residuals and the kernel of \(D\) can both produce nonuniqueness.

### 2.2 A witness independent of the optimizer

<a id="p03"></a>

**Theorem 3 — weighted dual certificate [P03].**

\[
\boxed{
\Phi_{D,a}(\omega)
=\max_{D^Tw=0,\ |w_i|\le a_i}w^T\omega.
}
\tag{3}
\]

**Proof.** Introduce \(r=\omega-D\alpha\) and nonnegative variables \(u_i\) with \(-u_i\le r_i\le u_i\). The primal linear program minimizes \(\sum_i a_i u_i\). Its dual is exactly the maximization in (3). The primal is feasible and has a finite optimum, so finite linear-programming duality applies [R1]. Equivalently, weak duality is immediate from

\[
w^T\omega=w^T(\omega-D\alpha)
\le\sum_i a_i|\omega_i-(D\alpha)_i|.
\]

Strong duality supplies a witness attaining the lower bound. \(\square\)

A certificate is therefore a candidate \(\alpha\), its residual \(r\), and a dual vector \(w\) satisfying

\[
r=\omega-D\alpha,\quad D^Tw=0,\quad |w_i|\le a_i,
\quad w^T\omega=\sum_i a_i|r_i|.
\tag{4}
\]

Checking these equalities and inequalities proves the claimed optimum without trusting the search procedure. Rational inputs admit rational optimal certificates. Exact rational verification is particularly useful when the question is whether the residual is exactly zero. A small floating-point residual answers a different question unless an error enclosure is supplied.

The condition \(D^Tw=0\) says that the witness annihilates every allowed repair. For an incidence matrix this is a circulation condition. For a general matrix it is the annihilator condition, without an automatic graph interpretation.

### 2.3 The complete triangle calculation

<a id="p04"></a>

**Proposition 4 — weighted cycle residual [P04].** Orient the three edges of a triangle cyclically and set

\[
D=\begin{pmatrix}-1&1&0\\0&-1&1\\1&0&-1\end{pmatrix}.
\]

For \(s=\omega_1+\omega_2+\omega_3\),

\[
\boxed{\Phi_{D,a}(\omega)=a_{\min}|s|,
\qquad a_{\min}=\min_i a_i.}
\tag{5}
\]

**Proof.** The image of \(D\) is the plane of vectors with zero coordinate sum. Every residual therefore has sum \(s\), and

\[
\sum_i a_i|r_i|\ge a_{\min}\left|\sum_i r_i\right|=a_{\min}|s|.
\]

Concentrating \(s\) on an edge of minimum weight attains the bound. The constant dual vector \(w_i=a_{\min}\operatorname{sgn}(s)\), with \(w=0\) when \(s=0\), certifies it. \(\square\)

With unit weights, both a concentrated residual and \((s/3,s/3,s/3)\) are optimal. Equal spreading is generally not optimal with unequal weights: for weights \((1,2,3)\) and \(s=1\), it costs \(2\), whereas the optimum is \(1\). This distinction matters whenever a symmetric fit is presented as a weighted optimization result.

## 3. Closure, topology, and structural growth

### 3.1 What the quotient contains

Suppose the repair datum belongs to a cochain segment

\[
C^k\xrightarrow{D}C^{k+1}\xrightarrow{E}C^{k+2},
\qquad ED=0.
\tag{6}
\]

A datum is **exact** if it lies in \(\operatorname{im}D\), **closed** if it lies in \(\ker E\), and **open** if \(E\omega\ne0\). Exactness implies closure. An open datum cannot be repaired by \(D\), because \(E(\omega-D\alpha)=E\omega\) for every \(\alpha\).

<a id="p05"></a>

**Theorem 5 — quotient/closure exact sequence [P05].** There is a canonical short exact sequence

\[
0\longrightarrow H^{k+1}
\longrightarrow Q_D
\xrightarrow{\ \overline E\ }\operatorname{im}E
\longrightarrow0,
\qquad
\overline E[\omega]=E\omega,
\tag{7}
\]

where \(H^{k+1}=\ker E/\operatorname{im}D\).

**Proof.** Equation (6) makes \(\overline E\) well-defined. It is onto its indicated image, and its kernel is precisely \(\ker E/\operatorname{im}D\). \(\square\)

Thus a positive quotient residual can carry two different kinds of information: a nonzero cohomology class, or failure of the next closure test. Over a field, (7) splits as a sequence of vector spaces, but it supplies neither a canonical splitting nor an additive decomposition of the \(\ell^1\) norm. A nonclosed residual is not automatically a cohomology class.

### 3.2 Faithful extension cannot erase the old residual

<a id="p06"></a>

**Theorem 6 — restriction bound [P06].** Let \(i:K\hookrightarrow K'\) be an inclusion of finite cell complexes. Give old cells the same positive weights in both complexes and use the full cellular coboundaries as repair maps. For every extended datum \(\omega'\),

\[
\Phi_K(i^*\omega')\le\Phi_{K'}(\omega').
\tag{8}
\]

**Proof.** Restriction commutes with the coboundary, and discarding new coordinates cannot increase the weighted norm. Restrict every candidate repair upstairs and take the infimum. \(\square\)

If \(i^*\omega'=\omega\), a faithful extension therefore cannot lower the old residual. In degree one, adding only cells of dimension two or higher leaves \(C^0,C^1,d_0\) unchanged, so the degree-one quotient residual is exactly unchanged. What can change is the successor test \(d_1\).

<a id="p07"></a>

**Example 7 — one attachment, three different changes [P07].** Start with the hollow triangle of Proposition 4, then attach its face. The new successor map is \(E=(1,1,1)\). For \(\omega=(1,0,0)\),

\[
\Phi_D(\omega)=1\quad\text{before and after},
\qquad E\omega=1\quad\text{after attachment}.
\]

The hollow triangle has \(H^1\cong\mathbb R\); the filled triangle has \(H^1=0\). Its former class has failed to extend as a closed datum. It has not become exact under the unchanged \(D\).

With the counting inner product, the degree-one Hodge Laplacian also changes:

\[
\Delta_1^{\mathrm{hollow}}=DD^T=3I-\mathbf1\mathbf1^T,
\qquad
\Delta_1^{\mathrm{filled}}=DD^T+E^TE=3I.
\tag{9}
\]

The spectra are \(\{0,3,3\}\) and \(\{3,3,3\}\), respectively. A specified finite operator has acquired a positive gap, topology has changed, and the old repair residual has remained fixed. A physical mass would require an additional operator interpretation and scale.

### 3.3 Relative obstruction and the scope of a filtration

<a id="p08"></a>

**Proposition 8 — obstruction to closed extension [P08].** The short exact sequence of cellular cochain complexes

\[
0\to C^*(K',K)\to C^*(K')\to C^*(K)\to0
\]

gives a connecting map

\[
H^k(K')\to H^k(K)\xrightarrow{\delta}H^{k+1}(K',K).
\tag{10}
\]

A closed class on \(K\) extends to a closed class on \(K'\) exactly when its image under \(\delta\) vanishes. To construct \(\delta\), extend a cocycle as a cochain and take its coboundary; this coboundary vanishes on \(K\), so it is a relative cocycle. Different extensions change it by a relative coboundary. Exactness follows by subtracting that relative cochain when the connecting class is zero.

For the filled triangle, \(H^1(K)\to H^2(K',K)\) is an isomorphism. The exposed face value represents a nonzero relative class even though it is an exact absolute two-cochain. Relative and absolute exactness answer different extension questions.

<a id="p09"></a>

**Filtration statement [P09].** A finite, bounded filtration of a fixed terminal cochain complex yields a spectral sequence converging to the associated graded of its cohomology [R2]. This organizes when classes are born, obstructed, or killed within that specified filtration. It does not certify stability under every possible future extension. Over the integers, the associated graded can also leave extension data unresolved: the matrices

\[
A=\begin{pmatrix}2&0\\1&2\end{pmatrix},
\qquad B=\begin{pmatrix}2&0\\0&2\end{pmatrix}
\]

have cokernels \(\mathbb Z/4\) and \((\mathbb Z/2)^2\), while suitable two-step filtrations give two \(\mathbb Z/2\) graded pieces in each case.

The dimension of a cochain, the stage of a construction, and the dimension of a physical spacetime remain separate supplied quantities. None is identified with another by (7)–(10).

## 4. Changes of representation and observable recovery

### 4.1 The correct preservation criterion

Let \((U,V,D)\) and \((U',V',D')\) be repair data, with linear maps \(F_0:U\to U'\), \(F:V\to V'\), satisfying

\[
FD=D'F_0.
\tag{11}
\]

This says that allowed source repairs remain allowed after transport.

<a id="p10"></a>

**Theorem 10 — transport and reflection of zero [P10].** If \(F\) is contractive for the declared weighted norms, then

\[
\Phi_{D'}(F\omega)\le\Phi_D(\omega).
\tag{12}
\]

Moreover, the target residual vanishes only when the source residual vanishes, for every datum, exactly when

\[
\boxed{F^{-1}(\operatorname{im}D')=\operatorname{im}D.}
\tag{13}
\]

This is injectivity of the induced map \(V/\operatorname{im}D\to V'/\operatorname{im}D'\).

**Proof.** Equation (11) transports a candidate residual to
\(F(\omega-D\alpha)=F\omega-D'F_0\alpha\). Contractivity and infimization give (12). By Theorem 2, reflection of zero is exactly the preimage equality (13). \(\square\)

If a contractive, repair-compatible map \(R:V'\to V\) satisfies \(RF=I\), applying (12) in both directions gives equality of residuals on the image of \(F\).

Raw injectivity is insufficient. Take source \(D=0\) on \(\mathbb R\), target \(D'=I\), and \(F=I\). The raw datum is retained perfectly, but the target declares every datum repairable. Its quotient residual is zero. Conversely, with both repair maps zero, the projection \(F(x,y)=x+y\) erases \((1,-1)\) through an actual kernel. The two mechanisms are different.

If successor maps are also present and \(E'F=F_2E\) with \(F_2\) injective, an open source datum remains open. Exactification of that datum requires changing at least one of these preservation conditions.

### 4.2 A loss account without an information-theoretic assumption

<a id="p11"></a>

**Proposition 11 — residual loss under composition [P11].** For contractive, repair-compatible maps define

\[
L_F(\omega)=\Phi_D(\omega)-\Phi_{D'}(F\omega)\ge0.
\]

For composable \(F,G\),

\[
L_{GF}(\omega)=L_F(\omega)+L_G(F\omega).
\tag{14}
\]

The equality is telescoping. It supplies an exact account of residual-cost reduction along a chain of representations.

This quantity is not automatically entropy or loss of raw information. It can decrease because the raw map is noninjective, because the target admits more repairs, or because the target weights are smaller. For example, identity transport with all weights halved loses half the measured residual while retaining every coordinate and every repair class. Equation (14) is useful precisely when these terms are recorded.

### 4.3 Preventing a diagnostic from being repaired away

<a id="p12"></a>

**Proposition 12 — hidden signal and separate retention [P12].** If a signal \(h\) is encoded by a linear map \(A\) with \(\operatorname{im}A\subseteq\operatorname{im}D\), then

\[
\Phi_D(\omega+Ah)=\Phi_D(\omega).
\tag{15}
\]

In particular, an encoding \(p+d_0H\) cannot make the \(d_0\)-quotient sensitive to \(H\). To retain an independent signal, use

\[
\Omega=(p,H),\qquad \widetilde D\alpha=(D\alpha,0).
\]

With a sum norm and declared block weights,

\[
\Phi_{\widetilde D}(p,H)=\Phi_D(p)+\|H\|.
\tag{16}
\]

Both statements follow directly from the repair image. They explain an encoding failure and its repair. Calling \(H\) a gravitational constraint does not by itself establish the gravitational constraint algebra.

### 4.4 The observable is the recovery target

<a id="p13"></a>

**Theorem 13 — factorization through a report [P13].** For maps \(r:X\to Y\) and \(O:X\to Z\), a function \(\overline O:r(X)\to Z\) with \(O=\overline O\circ r\) exists exactly when \(O\) is constant on every fibre of \(r\).

**Proof.** Necessity follows by applying \(\overline O\) to equal reports. For sufficiency, define \(\overline O(r(x))=O(x)\); constancy on fibres makes this well-defined. \(\square\)

Full-state recovery requires \(r\) to be injective. Recovering a particular observable can require much less. If \(U:X\to X\) is a bijection, then \(r\circ U\) is injective exactly when \(r\) is injective. Reversible evolution cannot repair a reporting collision merely by preceding it with a permutation of the states.

For the quotient report \(q:V\to Q_D\), an observable descends exactly when it is constant on repair cosets. This is the operational meaning of the annihilator condition in (3): the dual witness is a linear observable that survives every declared repair.

<a id="p14"></a>

**Finite memory example [P14].** Consider a repeatable loop whose required output changes sign after every traversal, with fixed initial output \(+1\). Any deterministic finite-state realization with output determined by its state needs at least two states, because the empty history and one traversal have different outputs. A two-state toggle realizes the requirement. If the return is always \(+1\), one state suffices. This is a minimal memory result for a specified task. It requires no claim about a physical particle, consciousness, or computational speed.

## 5. A certificate is not a descent algorithm

### 5.1 Positive quadratic structure does not ensure absolute-residual descent

<a id="p15"></a>

**Proposition 15 — every positive step can fail [P15].** Let five triangles share one common edge, with two private edges per triangle. Orient the common edge consistently and write \(L=d_1\). Then

\[
LL^T=2I_5+\mathbf1\mathbf1^T.
\]

Choose \(\omega\) on a private edge so that \(r=L\omega=e_1\). For every \(\eta>0\), the simultaneous coexact update

\[
\omega'=\omega-\eta L^TL\omega
\]

strictly increases \(\|L\omega\|_1\).

**Proof.** The updated residual is

\[
r'=(1-3\eta,-\eta,-\eta,-\eta,-\eta),
\qquad \|r'\|_1=|1-3\eta|+4\eta.
\]

For \(0<\eta\le1/3\), this equals \(1+\eta>1\); for \(\eta\ge1/3\), it equals \(7\eta-1\ge4/3>1\). \(\square\)

For the different datum \(r=\mathbf1\), a step of \(1/3\) changes the mass from \(5\) to \(20/3\), while a step of \(1/7\) cancels it. Damping repairs that particular example but supplies no general \(\ell^1\)-descent theorem. A proposed dynamics must be assessed against the quantity it claims to decrease.

Enlarging the repair map from \(D\) to \([D\ B]\) is another operation entirely. It can reduce the quotient residual by enlarging its image. In the dual, the new columns impose the extra condition \(B^Tw=0\). An old positive witness survives the extension if it remains feasible.

### 5.2 A local certificate for a nonlinear equation

Suppose a nonlinear residual \(F(q)\) is evaluated along permitted parameters \(q=q_0+Bz\). Write

\[
F(q_0+Bz)=F_0+Jz+r(z),\qquad
\|r(z)\|_1\le\frac M2\|z\|_1^2
\tag{17}
\]

throughout \(\|z\|_1\le\rho\), on one admissible branch of the model.

<a id="p16"></a>

**Theorem 16 — nonlinear exclusion certificate [P16].** If

\[
\|y\|_\infty\le1,
\qquad \|J^Ty\|_\infty\le\eta,
\]

then throughout that ball,

\[
\boxed{
\|F(q_0+Bz)\|_1
\ge y^TF_0-\eta\rho-\frac M2\rho^2.
}
\tag{18}
\]

**Proof.** Pair (17) with \(y\). The linear term is bounded below by \(-\eta\|z\|_1\), the remainder by \(-\|r(z)\|_1\), and \(y^TF\le\|F\|_1\). \(\square\)

A positive right-hand side excludes a zero of the named residual within the named ball. The Jacobian and remainder bound are part of the evidence. A checker that accepts user-supplied bounds establishes the implication in (18), but does not establish that those bounds hold for a particular geometric model. Outside the ball or after a branch change, a new certificate is required.

## 6. A metric realization of return

The preceding sections do not require geometry. Geometry enters when the carrier, lengths, gluing, and measured transport are supplied together.

### 6.1 A six-sector simplicial star

<a id="p17"></a>

**Construction 17 — edge-derived normal return [P17].** Let

\[
K=\Delta^2*C_6
\]

be the join of the triangle \((0,1,2)\) with a six-cycle of vertices \(v_i\). Its top-dimensional simplices are \((0,1,2,v_i,v_{i+1})\), with cyclic indices. Assign squared edge lengths

\[
l_{01}^2=l_{02}^2=l_{0v_i}^2=1,\qquad
l_{12}^2=l_{1v_i}^2=l_{2v_i}^2=2,\qquad
l_{v_iv_{i+1}}^2=s_i\in(0,4).
\]

The vertex-based Gram matrix of each four-simplex is

\[
G_i=\operatorname{diag}\left(I_2,
\begin{pmatrix}1&c_i\\c_i&1\end{pmatrix}\right),
\qquad c_i=1-\frac{s_i}{2}.
\tag{19}
\]

It is positive definite because \(|c_i|<1\). Shared tetrahedral faces have identical edge data, so the vertex identifications define isometric face gluings. An ambient embedding of the entire star in \(\mathbb R^4\) is unnecessary. The hinge triangle is right-angled, with area \(1/2\).

The normal sector angle is \(\theta_i=\arccos c_i\). Two exact cases follow:

| Squared cycle-edge lengths | Total sector angle | Deficit \(\varepsilon=2\pi-\sum_i\theta_i\) | Normal return |
|---|---:|---:|---|
| \((4/5,2/5,2,4/5,2/5,2)\) | \(2\pi\) | \(0\) | \(I_2\) |
| \((2,2,2,2,2,2)\) | \(3\pi\) | \(-\pi\) | \(-I_2\) |

In the first row, the two acute angles have cosine/sine pairs \((3/5,4/5)\) and \((4/5,3/5)\); their sum is \(\pi/2\). Each group of three sectors therefore sums to \(\pi\). In the second row all six sectors are right angles. Tangential transport is the identity, so the full half-turn return is \(\operatorname{diag}(1,1,-1,-1)\).

### 6.2 Orientation and a lift must also be specified

<a id="p18"></a>

**Convention and lift [P18].** Define

\[
R(c,s)=\begin{pmatrix}c&-s\\s&c\end{pmatrix}.
\]

An oriented sector-development product gives \(R(\sum\theta_i)=R(-\varepsilon)\). In the deficit convention used here, holonomy is its inverse, \(U=R(\varepsilon)\). Identity and half-turn examples cannot distinguish these conventions because they equal their inverses. A generic rational rotation, such as \(R(3/5,4/5)^6\), supplies a check: its inverse is different.

Under the double cover \(\mathrm{Spin}(2)\to\mathrm{SO}(2)\), represented by \(u\mapsto u^2\), a vector half-turn lifts to either \(+i\) or \(-i\). Each lift has order four, whereas the vector return has order two. This identifies a distinction that becomes visible after choosing a lift. Lifting an endpoint matrix does not itself choose a coherent lift of the ordered transport path, a spin bundle, or a spin connection. It is not a derivation of exchange statistics or a solution of the fermion sign problem; those require a specified many-body amplitude, exchange operation, and computational task.

## 7. What Regge geometry asks the residual to measure

### 7.1 Action, curvature magnitude, and equation residual

For a supplied nondegenerate piecewise-Euclidean triangulation of a \(d\)-dimensional manifold with boundary, curvature is concentrated at codimension-two hinges. Interior hinge links are circles and boundary hinge links are intervals. With interior angles \(\theta_{h\sigma}\), define interior deficit and boundary turning by

\[
\varepsilon_h=2\pi-\sum_{\sigma\supset h}\theta_{h\sigma},
\qquad
\tau_h=\pi-\sum_{\sigma\supset h}\theta_{h\sigma},
\tag{20}
\]

using the first expression for interior hinges and the second for boundary hinges. The boundary distinction is necessary in the Regge action [R3, R4].

<a id="p19"></a>

**Geometric quantities [P19].** Suppressing a fixed gravitational prefactor and choosing no cosmological or matter term, set

\[
S_R(l)=\sum_{h\text{ interior}}A_h(l)\varepsilon_h(l)
+\sum_{h\text{ boundary}}A_h(l)\tau_h(l),
\tag{21}
\]

\[
M_R(l)=\sum_{h\text{ interior}}A_h(l)|\varepsilon_h(l)|,
\qquad
F_e(l)=\frac{\partial S_R}{\partial l_e}
\tag{22}
\]

for the declared interior variations and boundary conditions. Here \(A_h\) is the \((d-2)\)-volume of the hinge; it is an area in four dimensions.

The signed action, the positive curvature magnitude, and the stationarity equations serve different purposes. Since \(A_h>0\), \(M_R=0\) exactly when all included deficits vanish. This does not assert a global Euclidean embedding. Conversely, a curved vacuum metric need not have zero curvature magnitude. Minimizing \(M_R\) is therefore not automatically solving \(F=0\).

The area weight is geometrically meaningful: subdividing one hinge into pieces with the same deficit preserves its total contribution because their areas sum to the original area. This restricted identity does not imply invariance under arbitrary retriangulation. Under a uniform length scaling by \(\lambda\), \(S_R\) and \(M_R\) scale as \(\lambda^{d-2}\), while \(F_e\) scales as \(\lambda^{d-3}\), before any external coupling constant is included.

Thus applying (18) to gravity requires a named equation residual such as \(F_e\), an admissible metric domain, actual derivatives, and boundary data. A scalar count of nonzero curvature alone does not provide them. Discrete gauge symmetry also requires its own analysis; it is not generic on curved Regge configurations [R6].

### 7.2 An analytic counterexample to scalar closure

Deficit angles are scalar descriptions of rotations in different normal planes. Treating them as an ordinary scalar cochain and assuming \(d_2\varepsilon=0\) discards those planes and their transports.

<a id="p20"></a>

**Theorem 20 — scalar closure fails on genuine metrics [P20].** On the boundary \(\partial\Delta^5\), give edge \(01\) squared length \(x\in(1,8/3)\), and every other edge squared length \(1\). All four-simplices are nondegenerate Euclidean simplices, but scalar \(d_2\varepsilon\) is nonzero.

**Proof.** A four-simplex containing the distinguished edge has Gram matrix

\[
G(x)=\begin{pmatrix}
x&x/2&x/2&x/2\\
x/2&1&1/2&1/2\\
x/2&1/2&1&1/2\\
x/2&1/2&1/2&1
\end{pmatrix}.
\tag{23}
\]

Two eigenvalues are \(1/2\). On the remaining two-dimensional invariant subspace the leading diagonal entry is \(x>0\) and the determinant is \(x(8-3x)/4>0\). Hence (23) is positive definite. Simplices not containing the edge are regular.

Let

\[
\theta_0=\arccos(1/4),\quad
\theta_B=\arccos\sqrt{\frac{x}{8(3-x)}},\quad
\theta_C=\arccos\frac{4-3x}{4}.
\tag{24}
\]

The inverse-Gram formula for the angle between opposite facets gives \(\theta_B\) at a triangle containing one endpoint of \(01\) in a perturbed simplex, and \(\theta_C\) at a triangle containing neither endpoint. Each triangle belongs to three four-simplices. For example, \((2,3,4)\) belongs to one perturbed and two regular simplices, whereas \((0,2,3)\) belongs to two perturbed and one regular simplex. Therefore their deficits are

\[
\varepsilon_{234}=2\pi-(\theta_C+2\theta_0),
\qquad
\varepsilon_{023}=\varepsilon_{024}=\varepsilon_{034}
=2\pi-(2\theta_B+\theta_0).
\]

With the standard ascending orientation of \((0,2,3,4)\),

\[
(d_2\varepsilon)_{0234}
=\varepsilon_{234}-\varepsilon_{034}+\varepsilon_{024}-\varepsilon_{023}
=2\theta_B-\theta_C-\theta_0.
\tag{25}
\]

For \(x>1\), \(\theta_B<\theta_0<\theta_C\), so (25) is strictly negative. \(\square\)

At \(x=121/100\), (25) is approximately \(-0.2445706510\). The proof uses the exact inequalities, not that decimal. Its derivative at \(x=1\) is \(-3\sqrt{15}/10\); this background is the regular curved sphere, so that derivative is not being presented as a flat-background counterexample.

<a id="p21"></a>

**Imported geometric identity [P21].** Exact Regge Bianchi identities use ordered rotations transported into compatible frames around the appropriate dual-cell construction [R5]. Schematically,

\[
\prod_h T_hU_h^{\sigma_h}T_h^{-1}=I.
\tag{26}
\]

The order, orientations, paths, and incidence construction are part of the statement. An arbitrary word in two hinge rotations need not satisfy (26). Likewise, cancellation in a deliberately supplied inverse word does not establish that a simplicial geometry generates that word. The analytic counterexample above rejects scalar closure while leaving this geometric identity intact.

### 7.3 A limitation on invariant positive magnitudes

<a id="p22"></a>

**Proposition 22 — Lorentz-conjugation norm obstruction [P22].** There is no finite, positive-definite, positively homogeneous function on the Lorentz Lie algebra that is invariant under all proper orthochronous Lorentz conjugations.

**Proof.** In a null basis take

\[
\eta=\begin{pmatrix}0&0&1&0\\0&1&0&0\\1&0&0&0\\0&0&0&1\end{pmatrix},
\quad
B(t)=\operatorname{diag}(t,1,t^{-1},1),\quad t>0,
\]

\[
N=\begin{pmatrix}0&-1&0&0\\0&0&1&0\\0&0&0&0\\0&0&0&0\end{pmatrix}.
\]

Direct multiplication gives \(N^T\eta+\eta N=0\), \(B(t)^T\eta B(t)=\eta\), and \(B(t)NB(t)^{-1}=tN\). The boost path lies in the identity component. Conjugation invariance and positive homogeneity imply \(f(N)=f(2N)=2f(N)\), so \(f(N)=0\) despite \(N\ne0\). \(\square\)

A positive residual norm can still be used after choosing an observer, frame, or positive inner product. Such a choice must transform jointly with the quantities it measures. Traces and indefinite invariants answer different questions and need not separate all nonzero elements.

## 8. A global bound for the tetrahedral phase

The geometric phase associated with a Euclidean tetrahedron is another place where the additive norm gives a precise estimate. Let \(J=(J_e)\) be its six edge lengths, let \(\theta_e(J)\in(0,\pi)\) be consistently chosen interior dihedral angles, and put

\[
S(J)=\sum_e J_e\theta_e(J).
\]

The same argument works with all angles exterior. Euclidean Schläfli's identity is \(\sum_e J_e\,d\theta_e=0\), hence \(dS=\sum_e\theta_e\,dJ_e\). These conventions matter when comparing to the exterior-angle phase in the classical \(6j\) asymptotics [R7].

<a id="p23"></a>

**Theorem 23 — global endpoint bound [P23].** For any two nondegenerate Euclidean tetrahedra with corresponding edge lengths \(J,J'\),

\[
\boxed{|S(J')-S(J)|\le\pi\|J'-J\|_1.}
\tag{27}
\]

**Proof.** Interpolate the squared lengths,

\[
s_e(t)=(1-t)J_e^2+t(J'_e)^2,
\qquad J_e(t)=\sqrt{s_e(t)}.
\tag{28}
\]

Choose one vertex as origin. The tetrahedral Gram matrix has entries

\[
G_{ij}(t)=\frac{s_{0i}(t)+s_{0j}(t)-s_{ij}(t)}2.
\]

It is the convex combination of the positive-definite endpoint Gram matrices, so the entire path remains a nondegenerate Euclidean tetrahedron. Each \(J_e(t)\) is monotone, and therefore

\[
\int_0^1\|\dot J(t)\|_1\,dt=\|J'-J\|_1.
\]

Schläfli's identity gives

\[
|S(J')-S(J)|
\le\int_0^1\sum_e|\theta_e\dot J_e|\,dt
\le\pi\int_0^1\|\dot J(t)\|_1\,dt,
\]

which proves (27). \(\square\)

The interpolation removes a path-existence qualification: a nondegenerate coordinate-monotone path exists between every pair of endpoint tetrahedra. The bound concerns the phase. It does not bound a volume-dependent amplitude such as \(V^{-1/2}\), a quantum \(6j\) remainder, or the validity of an asymptotic expansion near degeneracy.

## 9. Boundary preparations and completeness of a readout

### 9.1 A finite Gram test

Let \(\mathcal H\) be a finite-dimensional complex Hilbert space with a specified positive inner product. The columns of \(A\) are a declared preparation family, and the columns of \(B\) are tested states, such as connected fillings. Let \({}^\dagger\) denote adjoint and \({}^+\) the Moore–Penrose inverse.

<a id="p24"></a>

**Theorem 24 — residual Gram criterion [P24].** Set

\[
P=A(A^\dagger A)^+A^\dagger,
\qquad
\mathcal S=B^\dagger(I-P)B.
\tag{29}
\]

Then \(P\) is the orthogonal projector onto \(\operatorname{span}A\), and

\[
\begin{aligned}
\mathcal S&=G_{BB}-G_{BA}G_{AA}^+G_{AB}\succeq0,\\
\mathcal S=0&\iff\operatorname{span}B\subseteq\operatorname{span}A,\\
\operatorname{rank}G_{[A,B]}&=\operatorname{rank}G_{AA}+\operatorname{rank}\mathcal S.
\end{aligned}
\tag{30}
\]

**Proof.** The projector formula follows from a singular-value decomposition of \(A\). Since \(I-P\) is an orthogonal projector,
\(\mathcal S=((I-P)B)^\dagger((I-P)B)\). Positivity and the zero criterion follow. Decomposing the combined span into \(\operatorname{span}A\) and its orthogonal residual proves the rank identity. \(\square\)

For example, let \(A\) contain \(e_1,e_2,e_1+e_2\) in \(\mathbb R^3\), and test \(b=(2,1,1)\). Its projection is \((2,1,0)\), residual is \(e_3\), and residual Gram value is \(1\). The tested state adds one independent direction.

The conclusion is relative to the declared family. A residual against an incomplete sample of product preparations does not prove intrinsic nonfactorization. In \(\mathbb C^2\otimes\mathbb C^2\), the sample \(\{|00\rangle\}\) misses \(|11\rangle\), although the full product basis spans the entire space. If the initial form is only positive semidefinite, its null space must first be quotiented consistently.

This finite criterion provides a precise comparison with the Gram and product-preparation completeness argument in Chandrasekaran's null-cone proposal [R8, §5.4, equations (5.70)–(5.74)]. The imported proposal also uses gluing and Hilbert–Schmidt identifications. Equation (30) tests a finite span; it does not prove those identifications or completeness over every physical preparation.

### 9.2 A cutoff is one term in a larger argument

<a id="p25"></a>

**Proposition 25 — trace and uniformity distinctions [P25].** If a self-adjoint operator obeys \(0\le A\le a_*I\), then functional calculus gives

\[
e^{-a_*}I\le e^{-A}\le I.
\]

Consequently \(\operatorname{Tr}(e^{-A})<\infty\) implies finite Hilbert-space dimension. The operator bound alone does not imply finite trace: \(A=0\) on an infinite-dimensional Hilbert space is a counterexample.

Likewise, fixed-regulator convergence need not be uniform. For

\[
f_N(L)=\frac{N}{L+N},\qquad N\in\mathbb N_{>0},
\]

every fixed-\(N\) limit as \(L\to\infty\) is zero, while \(\sup_N f_N(L)=1\) for every finite \(L\).

These distinctions locate the extra obligations in a cutoff argument. The null-cone proposal makes an area bound and a separate cut/uncut argument for finite dimension [R8, §§5.1–5.2]; it should not be reduced to the invalid assertion that bounded area alone forces finite dimension. Its clock-estimate heuristic, domain choices, trace bounds, and uniform limits remain separate objects for analysis. A finite number of bosonic modes also permits unbounded occupation unless an additional restriction is imposed.

<a id="null-cone"></a>

### 9.3 From a null clock to a boundary prediction

Venkatesa Chandrasekaran starts with first-order vacuum gravity in four Lorentzian dimensions. Two intersecting null hypersurfaces meet on a spacelike corner \(S\). His question is how much state information can be prepared and recovered at the boundary of the resulting causal diamond. This gives our program a concrete observable to aim for. Constructing the dimension, signature and gravitational action from more primitive comparisons remains O07. All equation numbers attributed to Chandrasekaran here refer to the 83-page v1 in the source packet. [Chandrasekaran, §§3–6](docs/3_paper.md) · [arXiv v1](https://arxiv.org/abs/2611.34924v1)

**A clock from focusing.** On a smooth expanding null generator before a caustic, let \(\rho_S(y)\) be the corner area radius, \(v=\rho/\rho_S\), and \(p_{\epsilon,y}>0\) the initial affine slope of \(\rho\). Integrating the null Raychaudhuri constraint gives the clock in (3.26)–(3.27),
\[
 u_*(y)=p_{\epsilon,y}\,[u(1,y)-u(\epsilon,y)]
       =\rho_S(y)\int_\epsilon^1 e^{\Xi_y(v)}\,dv .
\]
The integrated shear \(\Xi_y\) vanishes for a shear-free generator. The reading is then \((1-\epsilon)\rho_S\). A positive affine rescaling multiplies the interval and divides the slope by the same factor. Hector’s comparison question now has an answer in one supplied geometry: two affine descriptions agree on this reading. The native characteristic calculation takes optical data as input and tests the focusing equation along individual generators. [Source, §3](docs/3_paper.md) · [Characteristic evolution](code/rust/src/null_cone/characteristic.rs)

**From a reading to a state count.** At fixed corner area Chandrasekaran quantizes the reduced canonical pairs, chooses a state extension to the full algebra, and uses a clock spectral projection to select allowed preparations. A Gaussian must have weight on the limiting clock support to prepare a nonzero projected state. Appendix C constructs the limiting clock on its support. Footnote 18 identifies the approximation used to estimate the Gaussian weight in (5.19). In §5.2 the author uses a further cut-and-glue argument for finite dimension. [P25](#p25) explains the role of that step. A bound on the area gives a lower bound on each term of a thermal trace; bounding their sum controls how many orthogonal states fit. The Rust examples compute finite projected spectra, radial-mode sums and closed oscillator amplitudes. Extending these calculations to joint regulator removal and gravitational closed gluing requires the estimates in O05. [Conditional reconstruction](docs/7_paper_rewritten.md) · [Calculation guide](https://github.com/dbccpage/omega_codex/blob/1d31dd7ee705bda67ffef5cfc2c5d4efd668d8dd/atlas/ANA-200-SR-GR/rust/null_cone_replay/NATIVE_CALCULATIONS.md)

**An identity that can be tested two ways.** For a connected filling \(M_i\), Chandrasekaran obtains a state overlap \(G_{ij}\) by gluing \(M_j\) to the reflection of \(M_i\). Separate single-boundary insertions give a matrix \(N_i\) in an orthonormal cap basis. Equation (5.71) identifies the two forms,
\[
 G_{ij}=\langle M_i\mid M_j\rangle
        =\operatorname{Tr}(N_i^\dagger N_j)=H_{ij}.
\]
If this identity holds for every allowed filling, and the boundary basis is complete with the required convergence, (5.72)–(5.74) recover a filling from its product overlaps up to a null state. This is where the proposal meets [P24](#p24). Giving a finite Gram matrix alone settles which directions its sample spans. Testing the physical identification requires an independent way to obtain the glued form. [Source, §5.4, p. 50](docs/3_paper.md#page=50)

In our finite experiment each filling has independent state coordinates and a supplied boundary matrix. Take \(N_1=E_{00}\) and \(N_2=(\tfrac12+i)E_{00}+E_{01}\), where \(E_{ab}\) are matrix units on a two-dimensional cap. In an orthonormal five-dimensional state basis, take \(x_1=(1,0,0,0,1)\) and \(x_2=(\tfrac12+i,1,0,0,i)\). The first four coordinates reproduce the boundary entries in row order. The fifth is an orthogonal direction invisible at the cap. Computing \(G\) from the states and \(H\) from the matrices gives
\[
 G-H=\begin{pmatrix}1&i\\-i&1\end{pmatrix}.
\]
This matrix has rank one. Setting the fifth coordinates to zero gives equality on the entire span of these two fillings, by sesquilinearity. A reader can change either input independently and recover every overlap with exact complex rational arithmetic. A mismatch on arbitrary supplied data diagnoses failure of the proposed identification on that sample. Interpreting the difference as an omitted-state Gram requires a genuine projection, as supplied in this example. The Lean proof independently evaluates both forms and identifies the difference with the Gram matrix of the two omitted coordinates. [`two_filling_gluing_forms`](lean4/Monograph/BoundaryGluing.lean#L35) · [Rust calculation](code/rust/src/bin/boundary_gluing.rs) · [Two-filling input](code/rust/fixtures/boundary_gluing.json)

Chandrasekaran goes on to calculate a Schwarzschild logarithmic correction and a one-loop semiclassical response. The native reconstruction evaluates the local curvature coefficient and an explicitly specified wave family. Extending the first calculation to the full projected gravitational trace requires control of other saddle contributions. Extending the second requires a prescription for the coincident graviton tensor and its conserved finite part. A bridge from our Regge data would also have to construct null boundary data and show that refinement preserves both sides of the overlap test. The null-cone proposal and its physical conclusions are Chandrasekaran’s. The conditional reconstruction, Lean audit and earlier Rust replay are work of the Omega Codex reviewers. The two-form experiment above is an addition for this monograph. [Source ledger](paper_claim_ledger.md#46-the-external-null-cone-proposal-s18) · [Reviewer calculations](code/rust/README.md)

## 10. What a continuum construction must preserve

### 10.1 Finite propagation

<a id="p26"></a>

**Proposition 26 — dependency cone [P26].** Suppose a synchronous update at each graph vertex depends only on data within graph radius \(r\). After \(t\) updates its value depends only on initial data within radius \(rt\).

**Proof.** The initial statement is immediate at one step. A radius-\(r\) neighborhood of a radius-\(rt\) dependency set lies within radius \(r(t+1)\); induction completes the proof. \(\square\)

With spatial mesh scale \(h\) and time increment \(\Delta t\), the resulting dependency-speed bound is \(rh/\Delta t\). Under diffusive scaling \(\Delta t=h^2\), it diverges as \(h\to0\). A finite graph cone therefore does not by itself select a finite continuum light speed, Lorentz symmetry, or a physical time variable.

### 10.2 Refinement does not erase a directional cost

<a id="p27"></a>

**Example 27 — persistent anisotropy [P27].** A coordinate-edge finite-difference cost that converges to

\[
\int \bigl(|\partial_x u|+|\partial_y u|\bigr)\,dx\,dy
\tag{31}
\]

has a directional preference. On a unit-area region, linear fields with gradients \((1,0)\) and \((3/5,4/5)\) both have Euclidean gradient magnitude \(1\), but their costs in (31) are \(1\) and \(7/5\). Uniform refinement preserves this difference. Isotropy requires a construction that changes or averages the directional terms, with a corresponding convergence argument. Discrete-perimeter limits provide relevant conditional results [R9].

A continuum claim must name the spaces of interpolated fields, convergence topology, mesh conditions, and weights. A variational limit additionally needs the relevant lower-bound and recovery-sequence arguments, and compactness or equicoercivity when convergence of minimizers is claimed. Convergence of equations, their solutions, and residuals evaluated on sampled continuum solutions are distinct questions; this distinction is already significant in Regge convergence studies [R10].

For nonlinear geometry, the preservation target must also include nondegeneracy, signature, boundary conditions, and the observables compared across meshes. A fixed finite certificate remains useful at each stage, but a uniform family of such certificates is an additional theorem.

## 11. Consequences and the next construction

The results give a precise interpretation to the choice between removing an obstruction and building structure. With fixed terms, a repair is witnessed by membership in \(\operatorname{im}D\), and its failure can be witnessed by a dual observable. A structural extension can add closure tests, change topology, change a chosen spectrum, or enlarge the repair image. These effects should be recorded separately. A representation can preserve raw data while collapsing repair classes, or preserve the needed observable while discarding other data. Equations (7), (13), and the factorization theorem distinguish these cases.

The geometric examples make these distinctions concrete. Edge lengths can realize a return obstruction. A lift can distinguish histories that the vector return identifies. Scalar deficit bookkeeping can fail where framed transport is the correct object. A phase estimate can be globally valid while the associated amplitude remains uncontrolled. A positive boundary Gram residual can expose an incomplete preparation family without settling a claim about all possible preparations.

The next substantial construction is therefore specific: choose a family of nondegenerate Regge metrics with fixed boundary data; derive the connection, frame transport, and equation residual from the same edge data; supply validated derivative bounds; and use (18) either to exclude a proposed repair region or to guide a certified solve. Couple the construction to a declared boundary observable and check whether its report factors through the proposed simplification. A sequence of such constructions would then need the continuum conditions of §10.

This target retains the ambition of the obstruction program while making success a mathematical event: the datum, allowed change, preserved readout, and verifying witness are all present.

### 11.1 What would a quantum construction have to preserve?

A vector carried around the six-sector hinge of [P17](#p17) has a definite return. Asking what a spinor would do introduces a choice of lift. The two endpoint lifts in [P18](#p18) tell us what is possible at that endpoint. Coupling spinors to geometry requires lifts that agree along shared paths and an action for which those choices give consistent predictions. The tetrahedral phase bound in [P23](#p23) controls one ingredient of a semiclassical amplitude. Its prefactor and approximation error are further quantities to control, especially near a degenerate tetrahedron.

A boundary experiment supplies a way to ask which predictions would distinguish two proposed quantum theories. Venkatesa Chandrasekaran asks about boundary preparations in a null-cone quantization. In the finite comparison of [P24](#p24), one may choose a family of preparations in advance, set one filling aside, and ask whether its observable component lies outside their span. A positive residual answers that question for the declared family. To apply the question to gravity one must specify the physical state space, allowed preparations, gluing rule, and limiting clock, then establish how the boundary prediction relates to the classical geometry. O02, O03, and O05 record those open constructions. [Null-cone construction and executable example](#null-cone) · [Boundary comparison and its limits](paper_claim_ledger.md#46-the-external-null-cone-proposal-s18)

## Appendix A. Two finite algebraic boundaries

<a id="p28"></a>

### A.1 Fixed linear quotient energy [P28]

Theorem 2 gives

\[
E(t)=\Phi_D(t\omega)=|t|\Phi_D(\omega).
\]

If \(\Phi_D(\omega)>0\), the origin is the unique minimizer; if it is zero, the ray is flat. Along any affine line the quotient norm is convex, so it cannot have two wells separated by a higher value. Nonlinear encodings change the premise: \(\Phi_D((t^2-1)\omega)=|t^2-1|\Phi_D(\omega)\) has minima at \(\pm1\) when the base residual is positive. A double-well physical model therefore requires additional structure beyond this fixed linear ray.

<a id="p29"></a>

### A.2 Grading and a finite Hodge–Dirac operator [P29]

On a finite inner-product cochain complex with the degrees orthogonal, \(d^2=0\) gives

\[
\mathcal D=d+d^*,\qquad
\mathcal D^2=dd^*+d^*d=\Delta.
\]

Even/odd grading anticommutes with \(\mathcal D\); the index of its even-to-odd part is the Euler characteristic. These are finite algebraic identities with a supplied inner product and grading.

On a tensor product, the differential is

\[
d(x\otimes y)=dx\otimes y+(-1)^{\deg x}x\otimes dy.
\]

The sign cancels the cross terms in \(d^2\). Omitting it gives \(2d_1\otimes d_2\), which need not vanish in characteristic zero. Characteristic-two examples can conceal this error. These facts do not select a spacetime supersymmetry, particle spectrum, or energy scale.

## 12. GR090 integration: the PO-035 package and the twelve source papers

### 12.1 Scope and epistemic fence

This section integrates, into this canonical manuscript and its
[claim ledger](paper_claim_ledger.md), the package
`090_zero_container_relational_spacetime_and_witness_holonomy/` (PO-035,
v0.1.0, 2026-10-11) and the twelve named source papers listed in §12.3.
It changes no statement or status in P01–P29 and closes none of
O01–O08. It is not a derivation of general relativity, of Lorentz
invariance, of a continuum limit, or of Einstein dynamics, and it adds
no physical identification. Finite mechanisms are labelled by the
evidence that actually carries them — manuscript proof, imported
theorem, exact finite check, kernel-checked Lean declaration, reported
earlier computation, open bridge, retired-as-stated inference, or
`REQUIRES_CORRECTION` — and a label earned at finite scope is never
inherited by a continuum or physical reading. In particular the
emergence of general relativity, of Lorentz invariance, and of any
dynamical halting/stickiness behaviour is **OPEN** (O01–O08,
OBL-R01-01…04, OBL-R04-02/03), not a consequence of any finite
mechanism below. **AuthorityEffect: None.**

### 12.2 PO-035 rows R01–R04: integrated, not promoted

The four PO-035 master rows are carried in ledger §10 exactly at their
source status. All four remain **`REQUIRES_CORRECTION`**; none is
promoted into P01–P29, and the finite mechanisms in §12.4 do not
discharge their release-blocking obligations at master-row scope.

| Row | Source claim (kept, not endorsed) | Status | Relation to this paper | What remains owed |
|---|---|---|---|---|
| R01-EMERGENT-CAUSALITY | Duhamel/Lieb–Robinson envelope converges under refinement to the sharp Minkowski cone; defect 4-current conservation \(\partial_\mu J^\mu=\mathcal O(a^2)\to0\). | REQUIRES_CORRECTION (proof status: WRITTEN PROOF) | Finite propagation and anisotropy are P26/P27; the continuum/isotropic bridge is O04, term selection O07. | OBL-R01-01 metric scale/dilation non-invariance; OBL-R01-02 lattice-to-continuum velocity scaling; OBL-R01-03 null-boundary prefactor; OBL-R01-04 non-manufactured current conservation. |
| R02-RELATIONAL-SPINE | Eight-stage vocabulary Presentation → Family → Representation → Fiber Bundle → Fact → Compression → Obstruction → Relational Regge Curvature, without ambient containers. | REQUIRES_CORRECTION (proof status: FORMAL SPECIFICATION) | Supplied terms and repair data are P01; closure/growth distinctions are P05–P09. A vocabulary is not a functorial construction. | OBL-R02-01 identity-transport zero control; OBL-R02-02 cross-fiber transport / covariant coboundary; OBL-R02-03 categorical functoriality; validation of the spine stages as constructions rather than names. |
| R03-REGGE-HOLONOMY | Regge deficit \(\epsilon_h=2\pi-\sum\theta\) is identical to irreducible cochain quotient holonomy, with \(d^1\circ d^0\equiv0\). **[Correction: as originally displayed the quotient was ill-typed — see §12.4.1. The correctly typed objects are the class \([\delta]\in C^1/\operatorname{im}(d^0)\), the curvature \(d^1\delta\in C^2\), and the induced map \(\overline{d^1}:C^1/\operatorname{im}(d^0)\to C^2\); the original expression is retained only in the archival/historical copies under `docs/historical/090_po035/`, marked there as requiring correction, and is not a usable definition.]** | REQUIRES_CORRECTION (proof status: WRITTEN PROOF) | Action/curvature/stationarity are distinguished in P19; scalar closure is refuted in P20; ordered transported Bianchi is IMPORTED in P21, general integration O02. | OBL-R03-01 the deficit/holonomy identification itself; OBL-R03-02 signed-cosine-law correction (Thm 6.1 as printed returns deficit \(2\pi\) on the exact hexagonal-star control and is not a flatness proof); OBL-R03-03 geometric hypotheses for any bridge. \(d^1\circ d^0=0\) alone identifies nothing metric. |
| R04-OPERATIONAL-STICKINESS | \(\inf_\alpha\|\delta-d^0\alpha\|_1>0\) halts fluent continuation, certified by a dual witness \(y\in\ker((d^0)^T)\), \(\|y\|_\infty\le1\), \(y^T\delta>0\). **[Scope: a supplied witness can be *checked* exactly; checking validity is not *discovering* the witness or the optimum, and neither is a halting dynamics — halting remains OPEN.]** | REQUIRES_CORRECTION (proof status: WRITTEN PROOF) | Exact primal–dual certification is P03 and the weighted triangle P04; a certificate is not a descent or halting dynamics (P15, §5). | OBL-R04-01 exact (non-float) dual certificates at the claimed generality; OBL-R04-02 gauge friction vs dynamical halting; OBL-R04-03 an operational measure of the alleged halting. The triangle mechanism in §12.4 supplies the finite certificate pattern, not the operational claim. |

The source package's Python counts (README: 59 cases claimed; ledger
mapping rows 33/10/26/26 with shared suites) are **REPORTED** here, not
rerun in this integration, and by the source ledger's own fence a
Python `PASS` does not discharge a `REQUIRES_CORRECTION` row. The
090 code is a float/numpy/scipy stack, unlike the exact-rational
mechanisms of §12.4; it is therefore unported in this slice (see the
crosswalk), neither deleted nor silently endorsed.

### 12.3 The twelve source papers: disposition

Substantive content already consolidated into §§1–11 keeps the status
the ledger §2/§4 assigned it; this integration adds no new status.
Historical/process documents are evidence about earlier versions, not
current-status authority: their paths, branch pins, and test counts are
stale where they name `experiments/general_relativity/` or superseded
trees. Byte-identical archival copies of all twelve are staged under
`docs/historical/` (see `docs/historical/README.md`); original-path
deletion is Jeremy's later decision, listed in ledger §13. No shim or
forwarding stub replaces any of them.

| Source paper | Epistemic label | Integrated content / disposition |
|---|---|---|
| `constraint_closure_and_the_l1structure_of_physical_law.md` | Superseded consolidation source; Class-A finite content retained, high-energy material quarantined/RETIRED AS STATED | ℓ¹ residuals, exact strong duality, Regge examples → P02–P04, P12, P19, P28; finite constraint-closure mechanism → §12.4. Not a derivation of physical law. |
| `big_bang_and_the_gtoc_universe.md` | RELEASED v1.0 narrative (2026-07-29); finite algebra retained, cosmological reading OPEN/not established | Difference→succession→ℓ¹→cochain→Regge ascent → P02, P05–P13 via ledger §4.3. Physical/cosmological identification is not added. |
| `scaling_limits_on_l1_causal_lattice.md` | RECONSTRUCTED DRAFT v3.1; finite results retained, continuum claim OPEN | Finite propagation, Regge bookkeeping, lossy coarse-graining, scaling constants as interface parameters → P26/P27, O04; ℓ¹ causal-lattice counting/order/dilation → §12.4. Einstein equations are not proved there or here. |
| `spectral_sequences_growth_filtration.md` | Class-A finite note; convergence IMPORTED (P09), scalar-residual→permanent-class bridge OPEN | Growth filtrations, \(E_r\) page, LES/loss accounting, restriction contractivity → P06, P09–P11; graded tensor sign → P29 and §12.4. Repair interpretation corrected by GR_REVIEW; no particles/gauge/continuum derived. |
| `REGGE_WALK.md` | Executable-fixture walk, REPORTED replay (Rust binary outside this slice); TFQ-1137 OPEN | Pair→hinge rungs: transport return/sign, spin lifts, non-abelian DFM, horizon read-back, dual-cell word, Kasner, null-cone clock → P13/P14, P17/P18, P21, O02. Finite fixtures on supplied terms; 2026-10-21 DFM errata fence retained. |
| `regge_wall_alpha_conjecture.md` | [CONJECTURE, MOTIF]; flat-wall mechanism and 137 numerics RETIRED AS STATED (2026-11-26) | Only the open scaling question survives, fenced until its F2–F4 checks are green; no α value is claimed. Code counterpart remains labelled post-hoc in the crosswalk. |
| `GR_REVIEW_2026-11-26.md` | Historical/process: adversarial review of earlier versions | Corrections (scalar Bianchi closure fails linearized; spectral-sequence repair reading invalid) already reflected in P20/P21/P09; retire/keep-open list is provenance, not current authority. → `docs/historical/` |
| `SOURCE_TRIAGE_2026-11-28.md` | Historical/process: source triage register, historical pins | Direct/indirect/out-of-scope source map and TFQ-1135/1136/1137 errata retained as provenance. → `docs/historical/` |
| `panep_math_phys_review.md` | Historical/process: multi-lens audit, stale paths, REPORTED counts | KWIK/KWIO findings are evidence about the audited tree only; counts are not rerun here. → `docs/historical/` |
| `gr_py_refactor.md` | Historical/process: design blueprint, no files modified by it | Target layout that `code/python/` now largely realizes; tester receipts REPORTED. → `docs/historical/` |
| `progressive_prompt_sequences.md` | Historical/process: dispatch protocol, no claims of its own | Ten prompt sequences retained as process evidence under the AuthorityEffect: None ceiling. → `docs/historical/` |
| `salvage_assessment_20260802.md` | Historical/process: salvage map | Class A safe / B analogy / C quarantined split and self-falsification diagnostics retained; Class-A constraint closure → §12.4, Class C stays quarantined. → `docs/historical/` |

### 12.4 Finite mechanisms mechanized in this integration (Slice B)

The following finite mechanisms — and only these — are newly
mechanized, in core-only Lean 4 (toolchain v4.33.0, exact `Rat`, no
Mathlib) under `lean4/GR090/` and in exact `Fraction` Python at
`code/python/gr090_mechanisms.py` with tests at
`code/python/tests/test_gr090_mechanisms.py`. They formalize the finite
content underneath R02–R04, the scaling/spectral notes, and Class-A
constraint closure, with the ledger fences applied: additive cochain
curvature is **decoupled** from metric Regge deficit, and float LP
certificates are replaced by checkable exact rational dual witnesses.
They do not prove R01–R04 (all four remain `REQUIRES_CORRECTION`), do
not close O01–O08, and derive no GR, Lorentz, continuum, or
dynamical-halting statement; each of those bridges is **OPEN**.
Ledger §11 records holds-on terms and non-conclusions per mechanism
group, and §12.4.1 below fixes the exact scope of each mechanism so
that no finite instance is read as the general theorem it instances.

Lean declarations (68 theorems, exact names; finite carriers are typed `Fin 3 → Rat` for the triangle and `Fin 4 → Rat` for the unfilled cycle — `C0`/`C1`/`C0Cycle`/`C1Cycle` — not `Nat → Rat`; axiom audit covers all 101 declarations: 68 theorems + 32 defs/abbrevs + 1 structure):

| Namespace | Theorems |
|---|---|
| `GR090.CochainHolonomy` | `d1_d0_zero`, `holonomy_gauge_invariant`, `exact_holonomy_zero`, `zero_holonomy_exact`, `ker_d0T_triangle`, `dual_witness_bound`, `dual_bound_zero_on_exact`, `triangle_stickiness_witness`, `repair_cost_lower_bound`, `repair_cost_attained`, `triangle_repair_cost_exact`, `triangle_ones_repair_cost_three`, `gaugeEquiv_refl`, `gaugeEquiv_symm`, `gaugeEquiv_trans`, `holonomy_eq_of_gaugeEquiv`, `curvatureBar_mk`, `isFlat_iff_of_gaugeEquiv`, `isFlat_iff_exact`, `isFlat_iff_gaugeEquiv_zero`, `gaugeEquiv_of_holonomy_eq`, `curvatureBar_injective`, `curvatureBar_surjective`, `curvatureBar_bijective`, `repair_cost_gauge_invariant`, `curvatureBar_eq_zero_iff`, `d0Cycle_cycleSum_zero`, `gaugeEquivCycle_refl`, `gaugeEquivCycle_symm`, `gaugeEquivCycle_trans`, `cycleSum_eq_of_gaugeEquivCycle`, `curvatureBarCycle_mk`, `curvatureBarCycle_eq_zero`, `exact_isFlatCycle`, `cycleWitness_flat`, `cycleWitness_not_exact`, `cycleWitness_class_ne_zero`, `flat_not_exact_unfilled_cycle`, `exact_sequence_pointed`, `triangle_exact_sequence`, `cycle_exact_sequence`, `fin3_cases`, `fin4_cases`, `legacy_holonomy_zero_not_exact`, `legacy_restriction_not_injective` |
| `GR090.ReggeGaussBonnet` | `flat_vertex_deficit_zero`, `six_equilateral_flat`, `total_deficit_eq`, `gauss_bonnet_counting`, `tetrahedron_total`, `octahedron_total`, `icosahedron_total`, `curvature_deficit_decoupled` |
| `GR090.L1CausalLattice` | `causal_refl`, `causal_antisymm`, `causal_trans`, `dilate_preserves`, `diamondCount_succ`, `diamond_ratio_bounds` |
| `GR090.ConstraintClosure` | `self_bracket_zero_of_antisymm`, `closure_under_combination`, `dirac_1x1_singular`, `dirac_3x3_det_zero`, `dirac_pair_invertible`, `antisymm_not_jacobi_witness` |
| `GR090.TensorSign` | `graded_d_squared_zero`, `unsigned_d_squared_two`, `unsigned_not_nilpotent` |

In words: `GR090.CochainHolonomy` proves \(d^1\circ d^0=0\) and
gauge invariance of additive holonomy on the oriented triangle, exactness
iff zero holonomy there, and the exact dual-witness bound
\(y\cdot\delta\le\|\delta-d^0\alpha\|_1\) for
\(y\in\ker((d^0)^T)\), \(\|y\|_\infty\le1\), including the
\(\delta=(1,1,1)\) witness. The earlier
\(y=(1/3,1/3,1/3)\) bound (cost \(\ge1\)) is valid but **not
sharp** and is superseded as an optimality statement by the exact
triangle optimum of §12.4.1 (cost \(=3\)); the zero bound on exact
data is unchanged. A dual witness alone certifies a lower bound;
optimality additionally requires a primal repair attaining it, and
*checking* a supplied certificate discovers neither the witness, the
repair, nor the optimum (general existence/discovery is P03 /
`GR002.StrongLPDuality`, not this triangle instance).
Curvature descends through the gauge quotient
\(C^1/\operatorname{im}(d^0)\) (`curvatureBar`, well-defined by
`holonomy_eq_of_gaugeEquiv`), exact data is flat
(`exact_holonomy_zero`), and the kernel of the descended map is
\(H^1=\ker(d^1)/\operatorname{im}(d^0)\): trivial on the filled
triangle (`curvatureBar_eq_zero_iff`: kernel is exactly the zero
class). The negative control is the **unfilled 4-edge cycle**
\(01,12,23,30\) with no 2-cell, so \(C^2=0\), \(d^1=0\), every
1-cochain is flat, the descended kernel is the whole quotient
(`curvatureBarCycle_eq_zero`), and \(\delta=(1,0,0,0)\) is flat but
**not exact** (`flat_not_exact_unfilled_cycle`,
`cycleWitness_class_ne_zero`): exact data has cycle sum \(0\), the
witness has cycle sum \(1\). Flat \(\Rightarrow\) exact therefore
needs the filling 2-cell; exact \(\Rightarrow\) flat holds on both
complexes. `GR090.ReggeGaussBonnet` proves deficit bookkeeping in exact
coefficients of \(\pi\) from declared angles and the closed-surface
counting identity \(\sum_v\mathrm{deficit}_v=2\chi\) from
\(3F=2E\), plus the decoupling witness: additive curvature \(1\)
with declared-angle deficit \(0\) — different data, so R03's identity
needs extra geometric hypotheses that are not supplied.
`GR090.L1CausalLattice` proves the ℓ¹ causal order on \(\mathbb Z^2\)
is a partial order and positive dilation preserves it. For the
diamond, Lean proves only the **recurrence arithmetic** of the
*defined* function `diamondCount n = 2n^2+2n+1`
(`diamondCount_succ`: each step adds \(4(n+1)\)) and its exact ratio
bounds \(2n^2<\mathrm{diamondCount}(n)\le2n^2+3n\); Lean does
**not** prove that this defined function equals the cardinality of
the enumerated diamond \(\{(t,x):|t|+|x|\le n\}\). That
enumeration equality is checked in Python by brute force for
\(n=0,\dots,8\) only (`diamond_count_bruteforce` vs
`diamond_count_formula`). Recurrence, finite enumeration, and a
scaling-limit theorem are three different claims; only the first
(Lean, all \(n\)) and the second (Python, \(n\le8\)) are held, and
neither is a continuum/Lorentz statement. `GR090.ConstraintClosure` proves antisymmetry
forces self-brackets to vanish (in the written-out 3-coordinate
bracket), first-class closure is preserved under linear combinations
given bilinearity as an explicit hypothesis, and that antisymmetry
without Jacobi occurs. Its Dirac-parity content is **only** the
dimension-1 instance (a \(1\times1\) antisymmetric entry is \(0\):
`dirac_1x1_singular`) and the dimension-3 instance (the written-out
\(3\times3\) antisymmetric determinant expression is \(0\):
`dirac_3x3_det_zero`), plus the invertible second-class pair
\(\det[[0,1],[-1,0]]=1\). No general theorem "every odd-dimensional
antisymmetric matrix is singular" is proved in Lean here; Python
additionally checks exact determinants \(=0\) on seeded rational
instances in dimensions \(1,3,5\) (`test_dirac_matrix_parity`),
which is finite instance checking, not the general parity theorem.
`GR090.TensorSign` proves only the **specific coefficient** in the
two-step tensor square: for \(D=d\otimes I+s\,I\otimes d\) the
\(e_1\otimes e_1\) coefficient of \(D^2(e_0\otimes e_0)\) is
\(1+s\), i.e. \(0\) for the graded sign \(s=-1\) and \(2\ne0\)
for the unsigned sign \(s=+1\) in characteristic zero. It does not
prove nilpotency \(D^2=0\) of a general tensor-product differential
(that is the manuscript statement P29, at manuscript scope), nor any
spectral-sequence or monoidal claim.

Python exact tests (11 named mechanism tests; 29 total with adversarial validation, triangle-exact, unfilled-cycle, simplicial-vs-directed, orientation-reversal, two-edge-cycle, compound-vertex-aliasing, primal-dual headline and explicit-check tests): `test_d1_d0_zero_exhaustive_small`, `test_cycle_holonomy_gauge_invariant_random`, `test_exact_iff_residuals_vanish`, `test_dual_witness_certifies_l1_lower_bound`, `test_nonabelian_holonomy_conjugates_under_gauge`, `test_regge_deficit_decoupled_from_cochain_curvature`, `test_l1_causal_lattice_scaling_and_propagation`, `test_constraint_closure_examples_and_counterexample`, `test_dirac_matrix_parity`, `test_tensor_sign_graded_vs_unsigned`, `test_flat_not_exact_unfilled_four_cycle`. They check, with `Fraction` only:
exhaustive small \(d^1d^0=0\), gauge invariance on random rational
data, exactness iff spanning-tree residuals vanish, flat-but-not-exact \(\delta=(1,0,0,0)\) on the unfilled 4-edge cycle (cycle sum \(1\), nonzero residual), dual-witness
certification against integer brute force (invalid certificates
refused, exact data bound \(0\)), nonabelian holonomy conjugation
under gauge **as a finite Python instance only** (one seeded triple of
permutation transports in \(S_4\), `random.Random(35)`, plus the flat
identity loop; no universal nonabelian gauge theorem is proved by
this test — the general Lean owner in this estate is
`WitnessedDifference.NonabelianCurvatureShadow`
(`walkBij_gauge_covariant`, `walkBij_closed_loop_conjugacy`), beside
which the Python check is a regression instance, not a second
framework), Regge deficit/Gauss–Bonnet counting and the R03
decoupling witness, ℓ¹ causal-lattice scaling/propagation/order
properties, constraint-closure examples and a non-Jacobi
counterexample, Dirac parity, and the graded-vs-unsigned tensor sign.

#### 12.4.1 Scope corrections: quotient type, certificate validity, exact triangle optimum

**Quotient type correction (R03 / OBL-R03-02).** Let
\(C^0\xrightarrow{d^0}C^1\xrightarrow{d^1}C^2\) with
\(d^1\circ d^0=0\) and \(\delta\in C^1\). The repair quotient is

\[
C^1/\operatorname{im}(d^0),
\]

because \(\operatorname{im}(d^0)\subseteq C^1\). The curvature
\(d^1\delta\) lies in \(C^2\); it cannot be reduced modulo
\(\operatorname{im}(d^0)\), since \(\operatorname{im}(d^0)\)
is not a subspace of \(C^2\). The historical PO-035 display that did
so (placing the curvature itself in a quotient by
\(\operatorname{im}(d^0)\)) is therefore
**ill-typed as written and is retained only in the archival copies**
under `docs/historical/090_po035/`, marked there and in ledger §10 as
requiring correction; it is not a definition used anywhere in
§§1–12, and the active paper/ledger use only
\(C^1/\operatorname{im}(d^0)\) below. The correctly typed objects are the induced map

\[
\overline{d^1}:C^1/\operatorname{im}(d^0)\longrightarrow C^2,
\qquad \overline{d^1}[\delta]=d^1\delta,
\]

well-defined exactly because \(d^1\circ d^0=0\), with

\[
\operatorname{im}\overline{d^1}=\operatorname{im}(d^1),
\qquad
\ker\overline{d^1}=\ker(d^1)/\operatorname{im}(d^0)=H^1,
\]

i.e. the short exact sequence
\(0\to H^1\to C^1/\operatorname{im}(d^0)\xrightarrow{\overline{d^1}}
\operatorname{im}(d^1)\to0\) of P05 at degrees \(0,1,2\). In
particular a nonzero class in \(C^1/\operatorname{im}(d^0)\) may be
nonclosed (\(d^1\delta\ne0\)) rather than a cohomology class, and
neither object is thereby identified with a metric Regge deficit:
that identification remains OBL-R03-01/03, and R03 remains
`REQUIRES_CORRECTION`. Mechanized instances
(`GR090.CochainHolonomy`): on the filled triangle curvature descends
to `curvatureBar` on the quotient, exact \(\Rightarrow\) flat
(`exact_holonomy_zero`), and \(\ker\overline{d^1}=H^1\) is trivial
(`curvatureBar_eq_zero_iff`); on the unfilled 4-edge cycle
(\(C^2=0\), \(d^1=0\)) the descended kernel is the whole quotient
\(H^1=C^1/\operatorname{im}(d^0)\) (`curvatureBarCycle_eq_zero`),
exact \(\Rightarrow\) flat (`exact_isFlatCycle`), but flat
\(\not\Rightarrow\) exact: \(\delta=(1,0,0,0)\) is flat, not exact,
and a nonzero class (`flat_not_exact_unfilled_cycle`,
`cycleWitness_class_ne_zero`; Python
`test_flat_not_exact_unfilled_four_cycle`). The general
hollow/filled \(H^1\) owner remains `GR002.SimplicialComplex`
(`ring3_h1_nontrivial`, `tri3_h1_trivial`, ledger P07); these are
rational coordinate instances beside it, not a parallel framework.

**Certificate validity versus discovery (R04 / OBL-R04-01).** The
exact checkers here validate a *supplied* certificate: given
\(\delta\), a repair \(\alpha\), and a witness
\(y\in\ker((d^0)^T)\) with \(\|y\|_\infty\le1\), exact rational
arithmetic verifies \(y\cdot\delta\le\|\delta-d^0\alpha\|_1\), and
equality of the two sides certifies optimality of that pair.
Validity checking does not *discover* \(y\), \(\alpha\), or the
optimum, does not solve an LP, and does not establish existence of
an optimal certificate at any generality beyond the stated instance
(existence in general is P03, via imported finite LP duality, with
the general rational Lean owner `GR002.StrongLPDuality`). An invalid
certificate is refused; a valid non-sharp certificate (e.g.
\(y=(1/3,1/3,1/3)\) for \(\delta=(1,1,1)\)) certifies only its own
weaker bound. No halting, friction, or continuation dynamics follows:
OBL-R04-02/03 remain open and R04 remains `REQUIRES_CORRECTION`.

**Exact triangle optimum (theorem claim).** On the oriented triangle
with edges \(01,12,20\) and unit weights, for every
\(\delta\in\mathbb Q^3\) (coordinate form),

\[
\boxed{\;
\min_{\alpha\in\mathbb Q^3}\sum_{e=0}^{2}
\bigl|\delta_e-(d^0\alpha)_e\bigr|
=\bigl|\delta_0+\delta_1+\delta_2\bigr|\;}
\]

the unit-weight case of P04. In particular for
\(\delta=(1,1,1)\) the exact optimum is \(3\), attained at
\(\alpha=0\) and certified by the admissible witness
\(y=(1,1,1)\in\ker((d^0)^T)\); the earlier bound \(\ge1\) from
\(y=(1/3,1/3,1/3)\) is true but not sharp and must not be quoted as
the repair cost. This statement is recorded here as the theorem
claim to be carried by the mechanized slices; its manuscript proof
is P04.

**Ownership and compatibility.** The GR090 modules are finite
instances beside existing canonical owners in this estate, not a new
framework and not a replacement owner: general cochain/cohomology
(`GR002.SimplicialComplex`: `delta_sq`, `class_eq_iff`, `ring3_h1_nontrivial`, `tri3_h1_trivial`), general
quotient/dual-certificate theory (`GR002.QuotientL1Duality`,
`GR002.StrongLPDuality`), and general nonabelian gauge covariance
(`WitnessedDifference.NonabelianCurvatureShadow`) already live
there, with Python counterparts under `code/python/domain/cochain/`
(`holonomy.py`, `dual_certificate.py`, `nonabelian_dfm.py`) whose
per-module exactness is a separate census. `lean4/GR090/` imports
none of these and is imported by none of them; no shim, alias, or
forwarding layer is created, and no declaration is moved. Any future
consolidation must rewire importers to the canonical owner and delete
the duplicate instance, per the no-shims rule; until then GR090
claims are cited only at the finite scope above. Aleph-side owners
for the same concepts exist independently (e.g. certified
holonomy/cochain-boundary and finite-obstruction modules) and DDA
equivalents were not verified from a local mirror in this repair;
no cross-estate identification, import, or compatibility is asserted
here — that census remains a fence, recorded in the crosswalk.


#### 12.4.2 Distinctions that must not be collapsed

The six distinctions below are consolidated here so that no finite
mechanism in §12.4 is read across them. Labels are honest per
existing evidence: **PROVED** = manuscript proof at stated scope,
**CHECKED** = kernel-checked Lean instance and/or exact Python
check at stated finite scope, **OPEN** = bridge not established.
No new physics is added; R01–R04 remain `REQUIRES_CORRECTION`.

**(a) Quotient obstruction vs cohomological obstruction.**
The quotient obstruction is the number
\(\Phi_K(\omega)=\inf_\alpha\|\omega-d_0\alpha\|_1\): the
\(\ell^1\) distance from \(\omega\) to \(\operatorname{im}(d_0)\),
positive iff \([\omega]\ne0\) in \(C^1/\operatorname{im}(d_0)\).
The cohomological obstruction is the class
\([\omega]\in H^1=\ker(d_1)/\operatorname{im}(d_0)\), which is
only defined for closed data (\(d_1\omega=0\)); flat-but-not-exact
is its nonzero case. By P05 (\(0\to H^1\to C^1/\operatorname{im}(d_0)
\xrightarrow{\overline{d_1}}\operatorname{im}(d_1)\to0\), PROVED
in manuscript), a positive \(\Phi_K\) can come from a nonzero
\(H^1\) class **or** from nonclosure (\(d_1\omega\ne0\)); neither
summand is canonically split off, and \(\Phi_K>0\) alone is not a
cohomology class. CHECKED instances: filled triangle
(\(H^1\) trivial, `curvatureBar_eq_zero_iff`) and unfilled 4-cycle
(flat, not exact, `flat_not_exact_unfilled_cycle`).

**(b) Extension vs repair.**
Repair changes the datum inside a fixed complex
(\(\omega\mapsto\omega-d_0\alpha\)); extension changes the
complex (attaching cells, \(i:K\hookrightarrow K'\)). For a
faithful cellular inclusion with **unchanged positive weights** on
old cells and full cellular coboundaries,
\(\Phi_K(i^*\omega')\le\Phi_{K'}(\omega')\) for every extended
datum \(\omega'\) — so if \(i^*\omega'=\omega\), extension
cannot lower the old quotient obstruction (P06, PROVED in
manuscript; **not** a kernel-checked Lean theorem in GR090, and no
Python check of the general inequality is claimed). Extension
**can** change cohomology and the successor test without
eliminating the quotient obstruction: attaching the triangle face
takes \(H^1\cong\mathbb R\) to \(H^1=0\) and exposes
\(d_1\omega\), while \(\Phi\) is unchanged (P07, PROVED example;
adding only cells of dimension \(\ge2\) leaves
\(C^0,C^1,d_0\), hence the degree-one \(\Phi\), exactly
unchanged). Killing a cohomology class by attachment is therefore
not repairing the datum, and a changed \(H^1\) is not evidence
that \(\Phi_K\) fell. Weighted variants with changed weights,
non-cellular extensions, and any continuum reading are OPEN /
outside P06's terms.

**(c) Additive curvature vs nonabelian holonomy.**
Additive curvature here is \(d_1\delta\in C^2\) (and its descent
\(\overline{d_1}[\delta]\)) for rational cochains: commutative
addition, gauge shifts by \(\operatorname{im}(d_0)\), CHECKED on
the triangle/cycle instances. Nonabelian holonomy is an ordered
product of transports around a loop, gauge-covariant by
conjugation, order-sensitive. The only GR090 evidence is a finite
Python instance (one seeded triple of permutation transports in
\(S_4\), CHECKED as an instance, not a universal theorem); the
general Lean owner is
`WitnessedDifference.NonabelianCurvatureShadow`, beside which GR090
is a regression instance. No identification of \(d_1\delta\) with
a nonabelian loop product is made or implied (cross-fiber transport
OBL-R02-02 OPEN).

**(d) Holonomy vs metric Regge deficit.**
Additive holonomy/curvature is computed from cochain data alone;
the Regge deficit \(\epsilon_h=2\pi-\sum\theta\) is computed
from declared metric angles. They are different data: the CHECKED
decoupling witness has additive curvature \(1\) with declared-angle
deficit \(0\) (`curvature_deficit_decoupled`, a trivial existential
— it refutes no coupling theorem and supplies no bridge).
Identifying deficit with quotient holonomy is R03, still
`REQUIRES_CORRECTION` (OBL-R03-01/03 OPEN; the original quotient
display was ill-typed, §12.4.1). \(d_1\circ d_0=0\) identifies
nothing metric. No Regge-from-holonomy claim is made.

**(e) Finite causal order vs Lorentz invariance.**
`GR090.L1CausalLattice` CHECKS that the \(\ell^1\) relation on
\(\mathbb Z^2\) is a partial order and that positive dilation
preserves it (preservation only; reflection is not proved), plus
diamond recurrence arithmetic (enumeration equality Python-checked
for \(n\le8\) only). A finite partial order with a dilation
symmetry is not Lorentz invariance: no boost group, no invariant
cone in a continuum, no velocity scaling or current conservation
is established (R01 `REQUIRES_CORRECTION`, OBL-R01-01…04 and O04
OPEN; P26/P27 finite propagation/anisotropy unchanged). Dilation
preserving a lattice order must not be quoted as scale or Lorentz
symmetry of a physical spacetime.

**(f) Static dual certificates vs dynamical termination/halting.**
A dual witness \(y\in\ker((d_0)^T)\), \(\|y\|_\infty\le1\),
with a primal repair \(\alpha\) attaining the same value,
statically certifies \(\Phi_K(\omega)\) exactly (triangle optimum
\(|\delta_0+\delta_1+\delta_2|\), CHECKED; validity checking of
supplied data only — discovery/existence at generality is P03 /
`GR002.StrongLPDuality`). A positive certified residual is a number
about a fixed datum and fixed repair image; it is not a dynamics,
a friction force, a termination proof, or a halting behaviour of
any process (certificate vs descent: P15/§5). Operational
stickiness/halting is R04, still `REQUIRES_CORRECTION`
(OBL-R04-02/03 OPEN). No halting claim follows from any certificate
in §12.4.

### 12.5 Crosswalk, deletion disposition, and provenance

Every fetched source file (225) is classified integrated / docs /
unported in `docs/gr090_source_crosswalk.md`, with a deletion
disposition per file. Nothing is deleted by this integration and no
forwarding shim is created; the six pre-existing single-import Lean
shims under `lean4/` are listed there as deletion candidates only
after importer rewiring, which this slice does not perform. Existing
`code/python/`, `lean4/GR002/`, `lean4/WitnessedDifference/`, and
`docs/null_cone_*.md` are untouched except for the `GR090` library
registration in `lean4/lakefile.toml`. Unported means exactly that:
not merged, not staged, not endorsed, and not deleted — notably the
090 float code/tests/scripts and the bulk Python/Lean estates, whose
per-module exactness and duplicate-owner census remain separate work.

Provenance: sources fetched from `dbccpage/omega_codex` at observed
main `f05817c5271fe97bb1194ed270530eccadcab4c8`; per-file blob SHAs are
in the crosswalk. Licenses differ per tree and are preserved with the
archival copies: PO-035 text/ledgers CC-BY-4.0 and code/tests
Apache-2.0 (its `pyproject.toml` declares only Apache-2.0 — reconcile
before reuse/redistribution), `lean4/` Apache-2.0, big-bang paper
CC-BY-4.0. A source hash identifies bytes reviewed; it certifies no
mathematics. Archive receipt for this repair: all 22 archival copies
under `docs/historical/` named in the crosswalk were recomputed
locally as git blob SHA-1 (`blob <bytes>\0` + content) and match
their crosswalk blob SHAs and byte counts exactly (22/22, no
mismatch, none missing; `docs/historical/README.md` is the only
historical file that is not itself an archival copy). This does
**not** verify PO-035 deposit custody: the archived
`090_po035/SHA256SUMS` manifest is stale/incomplete against the
archived tree — it does not match the archived `README.md`,
`claim_ledger.md`, or manuscript, and it lists 12 files absent from
the archive (the 11 unported code/tests/scripts/config rows, plus a
`.gitignore` with no crosswalk row). The manifest is retained as
historical provenance only;
regenerating it, or deleting originals on its basis, is not done
here. Separately, `docs/gr090_relocated_archival_sha256sums.txt` is a
new manifest over the relocated archival package as staged
(paths relative to `docs/historical/`; verify with
`sha256sum -c ../gr090_relocated_archival_sha256sums.txt` from
`docs/historical/`): it certifies the current staged bytes only —
not PO-035 deposit custody, not the originals, and not deletion
safety. The original `090_po035/SHA256SUMS` is preserved
byte-identical (3 valid / 3 mismatch / 12 absent against the
archive, as above); the 22/22 claim covers exactly the 22 archival
copies' byte-identity with their crosswalk rows. All 197 unported
source files are retained; deletion status is RED (nothing deleted,
nothing authorized here), and manifest eligibility
A15+B7+C6+D1 is unchanged, execution Jeremy's alone.

## References

- **[R1]** S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004. [Author-hosted book and materials](https://stanford.edu/~boyd/cvxbook/). Used for standard finite convex and linear-programming duality.
- **[R2]** The Stacks Project Authors, *Homological Algebra*, §12.24, “Spectral sequences: filtered complexes,” especially the bounded-filtration convergence statement. [Section](https://stacks.math.columbia.edu/tag/012K); [Lemma 12.24.11](https://stacks.math.columbia.edu/tag/012W).
- **[R3]** T. Regge, “General relativity without coordinates,” *Il Nuovo Cimento* **19** (1961), 558–571. [DOI](https://doi.org/10.1007/BF02733251).
- **[R4]** J. B. Hartle and R. Sorkin, “Boundary Terms in the Action for the Regge Calculus,” *General Relativity and Gravitation* **13** (1981). [Author-hosted paper](https://web.physics.ucsb.edu/~quniverse/papers/boundary_terms_regge84-wSorkin.pdf).
- **[R5]** H. W. Hamber and G. Kagel, “Exact Bianchi Identity in Regge Gravity,” *Classical and Quantum Gravity* **21** (2004), 5915–5948. [arXiv:gr-qc/0107031](https://arxiv.org/abs/gr-qc/0107031).
- **[R6]** B. Bahr and B. Dittrich, “(Broken) Gauge Symmetries and Constraints in Regge Calculus,” *Classical and Quantum Gravity* **26** (2009), 225011. [arXiv:0905.1670](https://arxiv.org/abs/0905.1670).
- **[R7]** J. Roberts, “Classical 6j-symbols and the tetrahedron,” *Geometry & Topology* **3** (1999), 21–66. [arXiv:math-ph/9812013](https://arxiv.org/abs/math-ph/9812013). Used for geometric phase conventions and the scope of the semiclassical comparison.
- **[R8]** V. Chandrasekaran, *An algebraic quantization of gravity from the null cone*, arXiv:2611.34924v1, 2026. [Preprint](https://arxiv.org/abs/2611.34924v1). Section 9.3 follows the attached 83-page edition through its optical clock, state preparation and two-boundary gluing argument.
- **[R9]** A. Chambolle, A. Giacomini, and L. Lussardi, “Continuous limits of discrete perimeters,” *ESAIM: Mathematical Modelling and Numerical Analysis* **44** (2010), 207–230. [arXiv:0902.2313](https://arxiv.org/abs/0902.2313).
- **[R10]** L. C. Brewin and A. P. Gentle, “On the convergence of Regge calculus to general relativity,” *Classical and Quantum Gravity* **18** (2001), 517–526. [arXiv:gr-qc/0006017](https://arxiv.org/abs/gr-qc/0006017).

## Provenance note

This draft consolidates the supplied constraint-closure manuscripts and ledgers, the Regge construction notes, the scaling and spectral-sequence notes, and their historical reviews. The original edition drew on 18 files, individually identified in the claim ledger. Current corrected formulations take precedence over superseded versions in those reviews. Particle-physics and cosmological identifications that lack the required constructions are retained there as withdrawn or open claims, rather than asserted in this paper. Section 9.3 credits Venkatesa Chandrasekaran for the null-cone construction and identifies the reviewers’ and this edition’s finite computations.

The standalone evidence table names the locally tested results, the hypotheses of the cited Lean declarations, and the steps proved in the manuscript. Earlier test totals retain their original source and date. [Statement-level alignment](paper_claim_ledger.md#24-statement-level-alignment)


## Two ships and the limits of reconstruction

Suppose two receivers agree on every round-trip delay. Can they infer that their frames underwent the same transport? The [Two Ships specification](docs/papers_and_derivations.md) separates three tests, and [the ledger §14](paper_claim_ledger.md#14-two-ships-rows) lists each claim with its Rust and Lean checks. Echo data constrain a scalar record. A bearing can distinguish the inertial and twirled paths of OP-07 even when their scalar traces agree. Oriented frame comparison adds a composition law that a bearing alone cannot test.

For the stationary additive comparison, changing each clock origin adds a difference of vertex values to each directed edge. The differences telescope around a closed walk. This explains why the cycle sum survives recalibration and why it belongs in a repair test. An affine clock map also has a slope. A nonzero return delay and a nonidentity frame holonomy answer different questions. The step to special relativity requires the stated inertial, cone and clock terms. The step to metric geometry still needs compatibility and a scale rule. A closed scale form can retain nonzero periods.

The [finite dynamics example](https://github.com/dbccpage/omega_codex/blob/ef9bfca486b25bd94d12c1586eabdc4cde806cf0/atlas/ANA-300-TFQM/docs/dynamics/paper.md) exposes a second loss. Two paths to the same endpoint can have different action. Similarly, a rotation can discard the sign that a later interference experiment reads. In the [quaternion reunion test](https://github.com/dbccpage/omega_codex/blob/ef9bfca486b25bd94d12c1586eabdc4cde806cf0/atlas/ANA-300-TFQM/docs/ir/review.md#two-ship-theorem), independent records must preserve all eight histories per ship when every partner is possible and the identity control is available. That memory cost changes when a coordinator already knows the pair.

A Bell table adds a third test. A table can give positive weight to every local outcome and still violate the bound for a positive joint distribution. No search for forbidden outcomes can detect that example. Likewise the computing controls (`../007_quantum_computing/paper.md`, not in the current tree) distinguish a loop representative, a class, an accessible readout and the cost of acquiring it. Six possible pairs among four terminals give no guarantee that a decoder can process the reports within its schedule. See the [joint account](../ANA-300-TFQM/docs/aleph_physics.md#computing-checks-shared-with-gr).

OP-10 combines transport and phase. A phase offset can repair the phase row while failing the transport row of a fixed flat model. Allow adjustable transport and that exclusion disappears. The [claim crosswalk](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/docs/two_ships/consolidation_crosswalk.md) records the surviving finite tests. A mechanism coupling stress, metric and quantum evolution remains open.

The video experiment of the Two Ships §7 (TS-V-01–TS-V-12) puts the three tests on one reunion. Each ship films the other and runs its half of a Bell trial joined by trial ID. Both films hold the other ship's full count and show the same two Doppler rates. The ship that turned sees the rate switch earlier in its own record. This is proved for the trajectory of every two-leg reunion, and it can be read from the films alone only when the turn falls on integer ticks. The reunion mismatch is a nonzero loop period of the elapsed-tick cochain, which is a different object from the clock-origin cycle sums above. It appears in the supplied Minkowski construction, where frame ratios telescope to `1` because every leg frame is expressed against one reference; that closure follows from the flat terms and does not select them, unlike the metric-induced transports of `metric_induced_loop_sep`. The mismatch scales with trip length, and two reunions with equal enclosed area differ by `1` and `3` ticks. With the join fixed, the Bell table is invariant under reordering and retimestamping and cannot see who aged. Breaking the join can drop `S` from `12/5` to `2` while every local count stays the same. The `η = 3/5` table has a rational quantum realization, `7/8 Φ⁺ + 1/8 Φ⁻` measured in `Z`, `X` against `(3Z ± 4X)/5`, so the whole joint record has one flat realization inside `ℚ`. Its measurement events are null-separated by construction, so this is a flat quantum realization under a supplied channel, not a Bell-locality test. These records therefore force no curvature. The discriminating experiments owed are a contractible loop with metric-induced transport (`metric_induced_loop_sep`), the EXP-09 tidal test, a joint record with a fixed transport class (the limit OP-10 shows), and the RN-026 and VI.5 cross records. Owners are [`TwoShipsVideos.lean`](../../fm/lean/Aleph/TwoShipsVideos.lean) and [`two_ships_videos.rs`](code/rust/src/two_ships_videos.rs).

The Two Ships §8 (TS-C-01–TS-C-12) puts `G` into the reunion. Two clocks with an energy gap dwell near each other, and the four branch energies of a linearized 4D Regge action leave one mixed term, `−4πG ε_A ε_B` times the lattice Green function. The static lattice response is exactly the lattice Laplacian. Under the supplied term that each branch of a superposed source carries its own gravitational phase, half a turn of joint phase gives scores `2√2` and `−2√2` when the ships exchange itineraries. A classical feedback rival reaches `±√2`, and a fixed-background entangling circuit reaches the same scores as gravity, so the scores certify coherence and do not name the carrier. A battery kept beside either clock removes the effect exactly. At one millimetre, strontium clocks would need about `5×10⁴⁴` seconds. Owners are [`TwoShipsClocks.lean`](../../fm/lean/Aleph/TwoShipsClocks.lean) and [`two_ships`](code/rust/src/two_ships/mod.rs).

**The two reunions side by side.** The video reunion uses special relativity and a Bell table, and its whole joint record has one flat realization, so it forces nothing gravitational (TS-V-10). The clock reunion adds `G` through a mixed branch phase, but only after the coherent gravitational response is supplied as a term, and a fixed-background circuit returns the same scores (TS-C-07). Neither experiment therefore selects gravity as the carrier. A joint experiment would need a record that the flat quantum realization and the fixed circuit cannot both reproduce. The candidates named above are a metric-induced contractible loop, a tidal test, and one trial-joined record that holds the clock readings, the transported frame or spin, and the Bell outcomes together. None of these is derived here.


## Finite-control descent interface (ONE–ALEPH–GR, candidate slice)

For a state carrier (S), a deterministic control alphabet (C), action (alpha:C\to(S\to S)), report (q:S\to R), and indexed readouts (d_i:S\to O_i), define the contextual relation

\[
 x\equiv_D y\quad\Longleftrightarrow\quad
 \forall i\,\forall w\in C^*,\;d_i(\alpha_w x)=d_i(\alpha_w y).
\]

The **exact, demand-relative criterion** for a decoder on each *realized* report value to answer every indexed readout after every permitted finite control word is

\[
  \ker(q)\subseteq\equiv_D.
\]

A witnessed same-report pair separated by a readout after some word is a complete obstruction to that decoder. Conversely, when the inclusion holds, representative choice constructs each decoder on the realized report image; the construction makes no assertion about unrealized report values. The Core Lean candidate and its finite countermodels are in [FiniteControlDescent](../../fm/lean/Aleph/FiniteControlDescent.lean); the existing canonical general result is [SemanticQuotient](../../fm/lean/Aleph/SemanticQuotient.lean). These are **operational conditions on supplied controls and demands**, not a reconstruction of the physical controls.

For **SR bearings**, the report must preserve every transported bearing in the declared comparison schedule; neither a common inertial frame nor Lorentz dynamics follows from the criterion. For **GR holonomy**, gauge-compatible closed-walk sums survive a common-origin shift ([RelayGauge](../../fm/lean/Aleph/0.4.1.12.6.RelayGauge.lean)), but identifying that additive record with metric curvature or Einstein dynamics needs additional terms. A nonzero cycle period blocks exact gluing ([CyclePeriod](../../fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean)). **Bell positive extension** asks for more than consistent local report fibers: the full-support finite obstruction lives in the [BellPositiveExtension owner](../../fm/lean/Aleph/1.1.0.0.206.BellPositiveExtension.lean) and is not repaired by merely adding a deterministic decoder. The Q8 sign-loss and H₂ intensity-loss cases are documented in the [joint TFQM bridge](../ANA-300-TFQM/docs/aleph_physics.md). **TOE unification: OPEN.**

## 13. Addendum (2027-01-01): DAG Regge/GR imports and the Regge Walk review

This addendum records a bounded import pass, commissioned by the planning
file `experiments/weekend_cleanup/two_ships.md` (PR #1966) and executed the
same day; the planning file is deleted by the same PR that lands this
addendum. AuthorityEffect: None.

**DAG search.** `dag/derivation_dag.json` (4,802 nodes) was searched with a
strict Regge / GR / GR-QM pass: 64 candidates — 31 DERIVED, 32 OWED,
1 IMAGINED. The OWED and IMAGINED nodes are obligations and planned stages,
not results; none is copied here as a claim. Six DERIVED nodes were already
in this package (DER-12700, DER-12710, DER-16574, DER-15011, DER-13003,
DER-12703) and DER-12800 was already registered at P13; they are not
duplicated.

**Copied into `lean4/`** (source bytes hash-pinned in each file's
provenance block; built by the `Monograph` lib globs
`WitnessedDifference.+` / `Reasoning.+`):

- DER-53 (discrete Gauss–Bonnet, cochain curvature vs Regge deficit split)
  as `lean4/WitnessedDifference/DiscreteGaussBonnet.lean`.
- DER-11301 (corner-frame holonomy; DERIVED_CONDITIONALLY at source) as
  `lean4/WitnessedDifference/CornerHolonomy.lean`.
- TFQ-0682 (discrete Regge Bianchi identity) as
  `lean4/Reasoning/ReggeBianchi.lean`, with TFQ-0608 as
  `lean4/Reasoning/CurvedDerivation.lean` — at that node's qualified
  scope: its one checked theorem assumes `h_cancel`, its own goal after
  unfolding, so it carries no identity on its own (ledger §15.1, P33) —
  and DER-120 (coboundary curvature cochain, the node that carries the
  additive identity) as `lean4/Reasoning/CurvatureCochain.lean`
  (its two local imports rewritten to the Reasoning copies).
- DER-16570 (encounter clocks) as `lean4/Reasoning/EncounterClocks.lean`
  (import rewritten to the atlas `Reasoning.WalkHolonomy`).

**Located, not copied (fences).** DER-9708 and DER-14700 sit on the import
chain ConeIntervalCalibration → ConeDilation → RationalBoostGroup →
RationalLorentzBoost → `Aleph` FiniteHermitianization, which this
core-only package does not carry; DER-16578 imports six `Aleph` modules;
DER-16729 / DER-16745 exist only inside the aggregate
`fm/lean/Aleph/1.1.0.0.201.LggrVIII.lean`. DER-12702 is Rust-only. None of
these is claimed here beyond its DAG status at source.

**Regge Walk review.** All 40 recorded steps of
`experiments/sg0/regge_walk/` (Expedition I RW-001–RW-030, Expedition II
RW-031–RW-040) were reviewed. The mined antibodies and operads, plus ten
new cross-step review antibodies, are kept in
`experiments/sg0/regge_walk/antibodies_and_operads.md`. Seventeen walk
results are not in P01–P29; they are registered in the claim ledger §15 at
REPORTED status — model-reported, host-unverified, none recomputed in this
pass, none mechanized in Lean here. The walk's own fences stand:
holonomy is not curvature, and no walk claim derives GR, Lorentz
invariance, or a continuum limit.

**The second Regge walk.** `experiments/sg0/regge_walk_qm_gr/` (Regge
Walk 2, 31 recorded trials) was reviewed in the same pass and
dispositioned in ledger §15.4: it is a controlled-compression screen on
the Ponzano–Regge spin-2 formula — recall and prompt-compression
measurements, no transfer test, no discovery claimed by its own
report — so it registers no claim here; its process-level yield is in
the kept antibodies file, Part D.

**Two ships.** The combined-record question of the planning file (clock
readings, transported spin, Bell outcomes in one record) is taken up as a
new 30-step Symbol Game Nano scaffold,
`experiments/sg0/two_ships_walk/` — specified, not run: sg0 live transport
is unavailable by design and no spend was authorized for this pass. The
scaffold states the demand exactly: one combined record that neither the
flat-space/fixed-circuit explanations already in §14 (TS-V-10: NOT DERIVED
— a flat realization exists on the §7 terms) nor a classical-carrier
account reproduces, or a proof that the stated terms force no such record.

**Verification (follow-up pass, 2027-01-01).** Both builds owed by the
first pass were run in a fresh clone of PR #1972's branch at head
`9ee0388d`, Lean 4.35.0: `lake build` in this package completed
successfully (75 jobs, including the Monograph library with the six
copies), and `lake build GrQmDagImports` in ANA-300 completed
successfully (4 jobs). The copies compile in their atlas packages;
their claim status remains exactly their DAG status at source.

---

## Two Rules consolidation — 2027-01-01 (TRC)

Source evidence: the 20-round Symbol Game experiment, frozen at
`22e3409a931efa6075da462b3f92f74f60acf1c1`
(`experiments/sg0/the_two_rules/expedition_i/`, PR #1970).
`AuthorityEffect: None` throughout; the experiment did **not**
establish exhaustiveness of the two rules, a third primitive
rule, or the emergence of GR or QM — exhaustiveness of R1/R2
remains **OPEN** (full evidence record in ANA-000-ALEPH).

The shared mathematics is owned by ANA-000-ALEPH (its TRC
section and `fm/lean/Aleph/TwoRulesConsolidation.lean`, with
the pre-existing owners named there). This section records
only this paper's specific consequences.

### Two Ships: the demands D0–D6 as research demands

The research question is unchanged and is now stated in the shared
calculus: let `X` be admissible candidate reconstructions under
explicitly declared terms, `p` the available observations (local
clock counts, local video records, transmitted/received events,
explicitly witnessed event correspondences, comparisons of
comparisons, trial-joined quantum measurements where applicable),
and `d` a requested physical distinction. A pair `x, y` with
`p(x) = p(y)` and `d(x) != d(y)` is a witnessed obstruction: the
current observations do not determine `d` within the declared
model class. No absolute clock, privileged observer, ambient
geometry or universal event identification is introduced silently
(HIDDEN-EVENT-IDENTIFICATION; crosswalk in ANA-000
`operads_and_antibodies.md`).

The demands below are **research demands, not a derivation tower**.
Nothing here derives GR, QM, or their unification.

| Demand | Status after this consolidation |
|---|---|
| D0 Elapsed counts and reunion comparisons | ALREADY ESTABLISHED as insufficient for curvature: unequal reunion counts are permitted by SR; the tick mismatch is a loop period, not curvature (`tick_cochain_not_exact`, TS-V-05/TS-V-10). |
| D1 Event correspondence and scalar clock transport | OPEN (general): correspondence must be explicitly witnessed. The declared leg-split class case is CLOSED on its stated finite terms (TRC-S09): totals and reunion difference do not determine the intermediate clock comparison δ1 — witness pair (6,4,3,5) / (4,6,5,3) at report (10,8,+2) with δ1 = +3 vs −1; the refined report (p, δ1) descends, sign and any single Boolean supplement do not determine δ1 on the class, and the equal-split restriction is retained as a negative control in which the report does determine δ1. A finite joint transport-and-phase separation is also established (OP-10, against fixed flat and flat+drift rivals; not against adjustable flat transport). No general D1 separation witness on declared terms beyond this finite class has been constructed. Negative controls retained (below). |
| D2 Bearing and oriented frame transport | ESTABLISHED (finite case): a checked finite bearing-separation witness already exists — OP-07: inertial and twirled paths share identical scalar comparison records `(r, tau, F_12, F_21)`, and a single bearing measurement distinguishes them (Lean `op07_bearing_distinguishes`, `op07_twirl_accelerates`; Rust `op07_s602_one_bearing_separates_the_twirl`). The general D2 reconstruction question remains open (see D4); the finite separation is established and is not to be rediscovered. |
| D3 Closed-loop composition and holonomy | PARTIAL: gauge-compatible closed-walk sums and nonzero period blocking exact gluing are established (`RelayGauge`, `CyclePeriod`); additive loop periods and oriented holonomy are distinct records and are kept distinct in this paper; a nonzero loop period alone does not establish curvature. |
| D4 Metric reconstruction and curvature | OPEN / NOT DERIVED (`A-30`, `TS-V-12` owed discriminating experiments). The general derivation remains open; the bounded metric and transport results already established in this paper (the OP-07 and OP-10 finite cases and the §7/§14 records) are retained and are not reopened by this consolidation. |
| D5 Joint quantum readout and phase-sensitive comparison | PARTIAL as obstruction theory (Bell positive extension, `TS-C-*`); the flat quantum reunion realization remains a decisive negative control on its stated terms (TS-V-10). |
| D6 Gravitational coupling vs competing fixed-background quantum mechanisms | OPEN: the rivals are distinct and must not be conflated. Classical feedback reaches only the trusted-analyzer bound: separable states give `S ≤ √2` and feedback attains `√2` (TS-C-05). The fixed-background entangling circuit reproduces the tested quantum states (TS-C-07) and reaches the clock-experiment scores `2√2`, which classical feedback does not reproduce. Scores certify coherence, they do not name the carrier. Battery null control `TS-C-10` retained. |

**Preferred next result (unchanged in kind, now precisely
scoped):** the remaining general separation. OP-07 (bearing, D2),
OP-10 (joint transport-and-phase) and TRC-S09 (D1, declared
leg-split class) already supply exact
finite separation witnesses on their stated terms; what
is still owed is a separation on the general declared D1/D2
terms beyond those finite cases — two inequivalent
relational reconstructions reproducing
all supplied records, plus the smallest additional comparison
that distinguishes them — or one precise proof that a proposed
observation cannot distinguish the competing reconstructions.
The flat-quantum-reunion and competing clock-coupling realizations
remain explicit negative controls for any such attempt.

---

## TS-IV — Two Ships Walk IV: Lemma 2.2 and the frame-transport obstruction (2027-01-01)

Source evidence: `experiments/sg0/walks/two_ships_walks/two_ships_walks_iv/`
(original expedition, 10 calls, source ledger SHA-256
`e3056cc5e1e437f66a1ad13b12c401e28cc201246503f5bb5ec99cd565b90623`;
HY4 expedition, 2 calls, both malformed, source ledger SHA-256
`d7ada4c4cb92fea2f2ffce803c75cfd49ffa7b85cb1debc3eafa8668c81658b6`).
`AuthorityEffect: None` throughout. The walk was commissioned by
PR #2004 (`prompt.md`, from PR #1990 review finding R-13) to prove
Lemma 2.2 directly in one chart, with no quotient-manifold assumption.
This section is the consolidation. The canonical home of the result is
here; ANA-300 (`TFQM-93`) and ANA-301 (dependency audit) reference it
and do not restate it.

### TS-IV.1 The t-definition audit — verdict

Lemma 2.2 is stated in the estate in exactly one place: the walk's
`prompt.md` (PR #2004). It defines, in both frames,

- \(t_a := \sum_c f_{ac}{}^c\), the trace of the frame's own structure
  functions (\([v_a,v_b]=\sum_c f_{ab}{}^c v_c\));
- \(D_a := v_a + \tfrac12(\operatorname{div} v_a + t_a)\), with
  \(\operatorname{div}\) against a fixed local volume form;
- \(v'_a := \sum_b \Lambda_a{}^b v_b\) for an arbitrary smooth
  \(\Lambda : U \to GL(m,\mathbb R)\), with \(f', t'\) the structure
  functions and trace **of the primed frame**.

**Verdict: the transformation law \(t' = \Lambda t - \mathfrak O\)
FOLLOWS from that definition. It is not additional structure.**
Contracting the frame-change bracket formula (TS-IV.2) gives
\(t'_a = \sum_b \Lambda_a{}^b t_b + J_a - R_a\) identically, where
\(R_a, J_a\) are as in TS-IV.2. The walk's own TR-001 record contains
this contraction and the correct value \(t'_1 = 2\) on its witness.
What the walk's counterexamples actually test is a *different* primed
operator: every refuting round imposes \(t' = 0\) (or \(t' = \Lambda t\))
in the primed frame, contradicting the definition — for the shear,
the defined value is \(t'_1 = -1\), not \(0\). The consolidation
therefore **reinstates Lemma 2.2 as stated**, with the frame
hypotheses made explicit wherever it is cited: *the frame is smooth,
pointwise linearly independent and involutive, with uniquely defined
structure functions, and \(t\) is the structure-function trace in
both frames* (see the Scope paragraph of TS-IV.2, including the
non-extension to redundant generators and non-involutive
distributions). The review verdict
"the proposed identity is not established by its stated hypotheses"
is **refuted for the lemma as stated in `prompt.md`**; it is correct
only for the ordinary lift (TS-IV.3), which is not the lemma's
operator.

### TS-IV.2 Corrected Lemma 2.2 and the obstruction

Definitions. With \(v'_a = \sum_b \Lambda_a{}^b v_b\),

\[
R_a(\Lambda,v) := \sum_b v_b(\Lambda_a{}^b), \qquad
J_a(\Lambda,v) := v'_a \log|\det\Lambda|
= \sum_{b,c} (\Lambda^{-1})_c{}^b\, v'_a(\Lambda_b{}^c)
\quad\text{(Jacobi)},
\]
\[
\boxed{\ \mathfrak O_a(\Lambda,v) := R_a(\Lambda,v) - J_a(\Lambda,v).\ }
\]

Frame-change brackets (all derivative-of-\(\Lambda\) terms displayed):

\[
f'_{ab}{}^c = \sum_{d,e,g} \Lambda_a{}^d \Lambda_b{}^e f_{de}{}^g
(\Lambda^{-1})_g{}^c
+ \sum_g (\Lambda^{-1})_g{}^c\, v'_a(\Lambda_b{}^g)
- \sum_g (\Lambda^{-1})_g{}^c\, v'_b(\Lambda_a{}^g),
\]

and \(\operatorname{div} v'_a = \sum_b \Lambda_a{}^b
\operatorname{div} v_b + R_a\).

**Lemma 2.2 (reinstated, PROVED as a written proof; CHECKED exactly,
see TS-IV.6).** With \(t, t'\) the structure traces of the two frames,

\[
t'_a = \sum_b \Lambda_a{}^b t_b - \mathfrak O_a, \qquad
\operatorname{div} v'_a + t'_a
= \sum_b \Lambda_a{}^b (\operatorname{div} v_b + t_b)
+ v'_a \log|\det\Lambda|,
\]
\[
D'_a\bigl(|\det\Lambda|^{-1/2}\psi\bigr)
= |\det\Lambda|^{-1/2} \sum_b \Lambda_a{}^b D_b\psi
\quad\text{for every smooth } \psi.
\]

Scope: one coordinate chart; the frame \(v_a\) is smooth,
pointwise linearly independent and **involutive** (closed under the
Lie bracket), so its structure functions \(f_{ab}{}^c\) are uniquely
defined; \(\Lambda = \Lambda(q)\) smooth and invertible;
Schrödinger / half-density presentation; the result does **not**
automatically extend to redundant constraint generators or to
non-involutive distributions, where structure functions of this form
need not exist or be unique; \(|\det\Lambda|\)
(the signed factor \((\det\Lambda)^{-1/2}\) is not a real half-density
when \(\det\Lambda < 0\) — Mutation 1, TS-IV.6). **Not** claimed:
\(\Lambda(q,p)\) or general star products (that is Lemma 2.3, OPEN);
all-orders-in-\(\hbar\) statements; any global or quotient-manifold
statement. Attribution: Ferraro–Henneaux–Puchin (1993), Props. 5 & 7,
for the \(\Lambda(q)\) Schrödinger case; Hájíček–Kuchař is not a
source for this law. No derivation of QM, GR, or spacetime is claimed
from this result.

### TS-IV.3 The ordinary lift: exact defect (the walk's true negative result)

For the ordinary lift \(D_a = v_a + \tfrac12 \operatorname{div} v_a\)
(\(t \equiv 0\) in **both** frames) and \(s = |\det\Lambda|^{-1/2}\),

\[
\boxed{\ D'_a(s\psi) - s \sum_b \Lambda_a{}^b D_b\psi
= \tfrac{s}{2}\, \mathfrak O_a(\Lambda,v)\, \psi.\ }
\]

(PROVED by the product rule; CHECKED exactly.) Hence ordinary
intertwining for every \(\psi\) holds **iff** \(\mathfrak O_a = 0\).
Consequences, each PROVED/CHECKED: constant \(\Lambda\) intertwines
(\(\mathfrak O = 0\)); determinant-one \(\Lambda\) need not — the
shear \(\Lambda = \bigl(\begin{smallmatrix}1 & y\\ 0 &
1\end{smallmatrix}\bigr)\), \(v_1 = \partial_x\), \(v_2 = \partial_y\)
has \(\det\Lambda = 1\), \(\mathfrak O_1 = 1\), and ordinary defect
exactly \(\tfrac12\) at \(\psi = 1\). This counterexample is retained
as a permanent antibody (`SG-W4-01`): it refutes covariance of the
**ordinary** lift only; it does not refute the corrected (structure-
trace) construction of TS-IV.2, for which the same shear has
\(t'_1 = -1\) and intertwines exactly.

For a corrected lift with a *prescribed* \(t̃'\) the residual is
\(\tfrac{s}{2}\bigl[\mathfrak O_a + t̃'_a - \sum_b \Lambda_a{}^b
t_b\bigr]\psi\); hence \(t̃' = \Lambda t - \mathfrak O\) is necessary
and sufficient for intertwining — and by TS-IV.1 that prescribed law
is the one the definition already induces.

### TS-IV.4 Composition law

For successive frame changes \(v \xrightarrow{\Lambda} v'
\xrightarrow{M} v''\),

\[
\boxed{\ \mathfrak O(M\Lambda;\,v)
= \mathfrak O(M;\,\Lambda v) + M\,\mathfrak O(\Lambda;\,v),\ }
\qquad
T_M \circ T_\Lambda = T_{M\Lambda},
\]

where \(T_\Lambda(t) = \Lambda t - \mathfrak O(\Lambda;v)\).
(PROVED algebraically from the product rule for \(R\) and determinant
multiplicativity for \(J\); CHECKED exactly on successive noncommuting
frame changes; the finite algebraic core is drafted in Lean,
`lean4/FrameTransport.lean` — build owed, see TS-IV.6.) The repair is
therefore composition-compatible: the obstruction of a composite
comparison is the transported obstruction of the first plus the
obstruction of the second.

### TS-IV.5 Frame change is not coordinate change

Four notions the papers must not conflate: a **coordinate change**
(induced by a local diffeomorphism; its Jacobian satisfies the
mixed-partial integrability conditions), a **frame change** (an
arbitrary invertible change of local generators \(\Lambda(q)\); no
integrability), a **constraint re-presentation** (a change of
generators of the same constraint system — the present case), and a
**density transformation** (the action on half-densities via
\(|\det\Lambda|^{-1/2}\)). Example (CHECKED): \(\Lambda =
\operatorname{diag}(1, 1+xy)\) cannot be a coordinate Jacobian on any
open set meeting \(y \ne 0\): a putative \(F_2\) would need
\(\partial_x F_2 = 0\) and \(\partial_y F_2 = 1+xy\), whose mixed
partials are \(0\) and \(y\). Lemma 2.2 needs no integrability: it is
a frame-change statement, and importing coordinate geometry into it
is antibody `SG-W4-02`.

### TS-IV.6 Evidence and receipts

- **Checker (delivered, run):** `code/python/frame_transport_check.py`
  — exact SymPy only, no floats; generic \(\psi\) as an unspecified
  symbolic function. **49/49 checks pass, exit 0**, Python 3.12.3,
  SymPy 1.12. Coverage: constant / shear (det 1) / off-diagonal
  (det \(>0\) and det \(<0\)) / diagonal regression / reflection
  (det \(-1\)) frame changes on a noncommuting base frame; the shear
  numbers (\(\mathfrak O_1 = 1\), defect \(\tfrac12\), defined
  \(t'_1 = -1\)); the TR-001 witness replay (\(t_1 = 1\), defined
  \(t'_1 = 2\), ordinary defect \(-\tfrac12\) at \((0,0)\)); the
  TR-006 numbers replay (imposed-\(t'\) residual \(-2\) at \((1,0)\)
  confirmed, and repaired by the defined \(t'_1 = 2\)); composition
  and affine-repair composition; the nonintegrable diagonal;
  Mutation 1 (signed determinant: the reciprocal test of TR-007,
  plus a direct test of the half-density factor itself — at
  \(\det\Lambda = -1\), \(|\det\Lambda|^{-1/2} = 1\) against the
  signed \((\det\Lambda)^{-1/2} = -i\) under the principal complex
  square root; this asserts the real half-density convention, not a
  universal ban on complex factors) and Mutation 2 (dropped
  frame-derivative term, caught).
- **Walk's own checkers:** none were delivered as runnable files.
  The walk's host checks were JSON payload evaluations recorded in
  the rounds' `record.json` files (6 checked, 2 refused, 1 unverified,
  1 not run in the original expedition; both HY4 rounds not run and
  malformed). Their numerical claims were replayed independently in
  the consolidation checker, as itemized above; no authority is
  carried from the payloads themselves.
- **Lean:** `lean4/FrameTransport.lean` — finite algebraic core
  (obstruction composition and affine-repair composition from the two
  named product-rule inputs as explicit hypotheses; shear and TR-001
  rational instances), Lean core only, no `sorry`/`axiom`/`admit`, no
  Mathlib import, not wired into the lakefile. **BUILD OWED — not
  run** (this consolidation was executed on the connector-only route;
  no build receipt exists and none is claimed). Compile
  module-by-module before citing any declaration as Lean-checked.
- **HY4:** both rounds malformed (schema-invalid); their raw
  responses were read. They contain no mathematics beyond the
  original expedition's rounds and repeat the imposed-\(t' = 0\)
  reading; **no authority** is taken from them.

### TS-IV.7 Round disposition (compressed)

| Round | Disposition |
|---|---|
| TR-001 | KEEP — contains the correct \(f'\) formula, the contraction \(t' = \Lambda t + J - R\), and the \(t'_1 = 2\) witness; its "hidden mutation" framing is superseded by TS-IV.1 (the \(t\)-term was in `prompt.md`'s definition of \(D_a\) from the start) |
| TR-002 | KEEP as the ordinary-lift separation \(R_a \ne J_a\) in general (TS-IV.3); its "unstated rule" conclusion is superseded by TS-IV.1 |
| TR-003 | KEEP mathematics (shear + sign fence); host check was refused — replayed in the consolidation checker |
| TR-004 | CONSOLIDATE with TR-002 — its equivalence "\(t' = \Lambda t + J - R\)" is exactly the defined law; the "tautological" charge fails because \(t'\) is defined by \(f'\), not freely assigned |
| TR-005 | KEEP — diagonal regression + nonintegrability (TS-IV.5); its "must appear in \(t'_1\)" term is the defined trace at work |
| TR-006 | KEEP as definition-consistency antibody (`SG-W4-06`): it uses a third reading \(D_a = v_a + t_a\) (no \(\operatorname{div}\), no \(\tfrac12\)), incompatible with both other readings; its arithmetic is confirmed and repaired by the defined \(t'\) |
| TR-007 | KEEP — Mutation 1 regression test (signed determinant) |
| TR-008 | KEEP — Mutation 2 (dropped frame-derivative term); independently implemented in the consolidation checker |
| TR-009 | ARCHIVE — fences and a proposed ledger row only; no authority. Its fences are adopted in TS-IV.2 |
| TR-010 | KEEP as audit — its varying-determinant example tests the plain-derivative reading (no half-density correction at all); the frame/Jacobian distinction it raises is TS-IV.5 |
| HY4-001, HY4-002 | ARCHIVE — malformed; read, no authority (TS-IV.6) |

### TS-IV.8 Downstream dependency audit

- **ANA-200 (this paper):** no pre-existing claim stated Lemma 2.2 or
  depended on the frame-transport law; the PR #1990 finding R-13 was
  a review finding, not a ledger row. TS-IV is the first registration.
- **ANA-300-TFQM:** no claim depends on Lemma 2.2. Its frame changes
  (e.g. `TFQM-86`) are finite, algebraic transports on finite records,
  a different transformation class from the smooth \(\Lambda(q)\) of
  TS-IV; registered as `TFQM-93` in its ledger (cross-reference only).
  The matching one-bullet cross-reference in ANA-300's `paper.md`
  §6.2 is **owed, not in this pass**: open PR #2031 edits that exact
  bullet, and this pass does not push over parallel work.
- **ANA-301:** audited (paper and both ledgers searched for Lemma
  2.2, half-density transport, and frame-change dependence): **no
  dependency found**; CAW-01–CAW-22C are unaffected. The review's
  "audit any dependency on Lemma 2.2" item is discharged with a
  negative result, recorded in ANA-301's ledger.
- **ANA-021-PROJ-OBS** (the review's "ANA-008-PROJ-OBS"; no
  `ANA-008-PROJ-OBS` folder exists in the current tree): the general
  defect/composition content is registered here (TS-IV.3, TS-IV.4);
  a cross-reference row in PO-000's own ledger is **owed, not done** —
  that ledger is under the DAG Sprint 4 census regime and was not
  edited in this pass.
- **Lemma 2.3** (\(\Lambda(q,p)\), general star product): OPEN,
  untouched by this consolidation.
