<div align="center">

# CODA: The Calculus of Obstruction, Descent, and Authority

**A unified account of witnessed difference, finite repair, representation, and scoped evidence**

**Author:** Jeremy H. Carroll

**Version:** 2.0.1 — consolidated research manuscript

**Date:** 2026-09-28

**Manuscript license:** Creative Commons Attribution 4.0 International

</div>

One paper for the whole CODA stack. The overview comes first, then one part per layer in the order of the table below, with the primitive axiomatics in front. Each part keeps its own section numbers and claim IDs.

## CODA Architecture & Layers

CODA stands for the Calculus of Obstruction, Descent, and Authority. It is an exact, finite mathematical apparatus that enforces strict claim discipline by separating linear repairs, transport certificates, and finite descent from ungrounded authority claims. The system comprises eight operational layers governed by a single overarching authority architecture (GTLA).

| Layer | Abbreviation | Layer / Component Name & Scope |
| :---: | :--- | :--- |
| 1 | **FOC** | Finite Obstruction Calculus |
| 2 | **MUR** | Meta & Universal Re-Presentation (what presentations exist) |
| 3 | **CS** | Continuum Shadow (what continuum presentation may descend to a finite calculus system) |
| 4 | **CS_Q** | Continuum Shadow to Continuum Bridge (how continuum presentations descend) |
| 5 | **Q** | The Continuum (continuum presentations via completion and enclosure) |
| 6 | **A** | Anomalon (global residuals not removed and typed instead) |
| 7 | **OR** | Omniversal Re-Presentation (what presentations can transport) |
| 8 | **FDA** | Finite Descent Authority (what presentation may descend to evaluation and authorization) |
| 9 | **GTLA** | Layered Authority Architecture for CODA |

Versions of the papers as they were folded in (2027-01-01):

| Part | Was | Version |
| --- | --- | --- |
| Overview | ANA-100 | 2.0.1 |
| Primitive axiomatics | ANA-110 | 2.10.0 |
| FOC | ANA-108 | 3.2.1 |
| CODA-MUR | ANA-106 | 3.1.1 |
| CODA-CS | ANA-104 | 1.2 |
| CODA-CS-Q | ANA-103 | 3.0.1 |
| CODA-Q | ANA-102 | 3.1.1 |
| CODA-A | ANA-101 | 0.1.0 |
| CODA-OR | ANA-105 | 1.0.1 |
| CODA-FDA | ANA-107 | 0.1.1 |
| CODA-GTLA | ANA-109 | 3.2.1 |

## Contents

- [Overview](#overview)
- [Primitive axiomatics](#part-prim)
- [FOC](#part-foc)
- [CODA-MUR](#part-mur)
- [CODA-CS](#part-cs)
- [CODA-CS-Q](#part-csq)
- [CODA-Q](#part-q)
- [CODA-A](#part-a)
- [CODA-OR](#part-or)
- [CODA-FDA](#part-fda)
- [CODA-GTLA](#part-gtla)

<a id="overview"></a>

## Abstract

CODA studies what a declared representation can preserve, what its admitted
repairs can change, and what evidence supports a subsequent decision. This
paper consolidates the design, foundational manuscript, discipline statement,
and recovery records in one exposition. Its starting point is a witnessed
irreflexive relation; observation, algebra, repair families, costs, and
authorization are additional data. The mathematical core consists of an
image-factorization criterion, collision obstructions, laws for scoped repair
menus, a finite-dimensional repair quotient, and elementary transport and
gluing results. A common interface relates finite obstruction calculus (FOC),
finite descent authority (FDA), re-presentation (MUR and OR), finite shadows
(CS), continuum models (Q), their bridge (CS_Q), and typed residuals (A).
GTLA supplies the proposed architecture for keeping evidence and grants
separate. Exact examples exhibit the three FOC grades, local solutions
without a global section, and identical finite samples with different
integrals. An explicit counterexample prevents promotion of the inherited
point-span construction to a faithful groupoid embedding. The accompanying
ledger distinguishes local Lean results, prose proofs, finite calculations,
policies, historical reports, and open targets. Consolidation provides one
paper and a replayable finite companion; it does not settle the research
programme's open foundation, continuum, or authority questions.

## Mechanism inventory

| Slot | Value / Description |
| --- | --- |
| **Primitive Differences** | Witnessed irreflexive relation $W \subseteq X \times X$ declaring distinguished state pairs |
| **Carriers / Structure** | Finite state spaces $X$, observation fibers $Y$, and finite cochain spaces $C^0, C^1$ |
| **Cochain complex** | Finite complex $0 \to C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ with rational/real coefficients |
| **Coboundary maps** | Coboundary difference map $d_0: C^0 \to C^1$ assigning edge discrepancies $(d_0 s)(e) = s(v) - s(u)$ |
| **ZeroRel** | Invariance under observation fiber equivalence $p(x) = p(y)$; exact cocycle condition $h + d_0 f = 0$ |
| **Licensed repairs** | Subspace of admitted repairs $R \subseteq C^0$ and finite candidate menus $A$ |
| **Quotient / Q1** | First obstruction quotient $Q_1 = C^1 / \text{im}(d_0)$ with quotient norm $\Phi_1([h]) = \inf_{f \in R} \|h + d_0 f\|_1$ |
| **Residuals** | Persistent non-exact quotient class $[h] \in Q_1$ where $\Phi_1([h]) > 0$ |
| **Witnesses** | Primal repair certificate $f \in R$ paired with certified dual witness functional $w \in (C^1)^*$ |
| **Observers / profiles** | Observation map $p: X \to Y$ and finite query profiles evaluating invariant preservation |
| **Anomalons** | `OPEN`: Unrepresented distinctions or unmodeled state transitions exceeding the declared finite repair grammar |
| **CompletionLaw** | Bounded menu exhaustion with tie-breaking, or primal-dual linear programming termination |
| **Terminal / route** | Evaluator terminal routing to exact repair, certified obstruction witness, or typed residual record |
| **AuthorityEffect** | `None`. Evaluators assess declared inputs and emit receipts; they confer zero authority or external grant |

## 1. The question and the scope of the answer

Suppose an investigator records a state, observes only part of it, and tries
to repair a failure. Three questions arise. Does the observation retain the
information required by the query? Do the available repairs actually remove
the failure? Does the resulting evidence satisfy the conditions of a
separately supplied permission to act? A correct answer to one question can
leave the others unresolved. CODA makes the objects and assumptions of each
question explicit.

**Naming convention (CODA-19).** CODA means *Calculus of Obstruction, Descent,
and Authority*, following the author-fixed expansion in the discipline
source. Authorization names the act of granting or checking permission;
it does not change the acronym. Earlier expansions and the alias RCOC remain
withdrawn in the source history. Here *primitive difference* means the
witnessed relation in §2; *residual* means data left by a stated repair or
closure; *defect* means a stated diagnostic of such data. These objects are
not interchangeable.

The central claim of this paper is a conditional one: once the state space,
observation, query, and repair family are declared, explicit mathematical
criteria can separate successful descent, a witnessed obstruction, and an
unresolved search. This is useful even when the choice of those data remains
contestable. The exposition does not infer its extra structure from a bare
distinction.

Claims have stable identifiers. The [claim ledger](paper_claim_ledger.md)
gives assumptions, supporting files, and the scope of mechanization. A
prose proof is a proof of its written statement; a finite calculation checks
its declared instance; a Lean declaration verifies its formal statement and
listed dependencies. None of these descriptions substitutes for another.
The [changelog](paper_change_log.md) records the substantive corrections.

### 1.1 Source basis

The source corpus contains two main expositions: a historical design paper
and a shorter foundational manuscript. It also contains a discipline paper
with code and Lean fragments, six recovery notes, a declaration-location
scan, and fourteen diagrams. The synthesis uses the foundational manuscript
for its mathematical order, the design for its operational interfaces, the
discipline for its naming and withdrawal rules, and the recovery notes for
the component relationships and unresolved evidence obligations.

**Source scope (CODA-20).** The [source manifest](source_manifest.json)
verifies seventeen local historical files from baseline commit
`d435c7f86d2896b1b738d45abd7f47a690dcd388`: fourteen diagrams and three
byte-preserved discipline source transcripts in `docs/source_archive/`.
Each entry records its Git blob, byte count, SHA-256, and immutable retrieval URL.
The active code and Lean files are maintained derivatives, distinct from those
originals. The other twenty-two tracked inputs, including the historical root
manuscripts, ledgers, recovery notes, and scanner, have immutable external
retrieval pointers in the same manifest. They are not claimed as local copies.
Six formerly reported ignored build logs cannot be recovered from that Git
commit and are excluded from the present custody claim.

The active exposition is `paper.md`; its current code, formal sources, and
notebooks have separate release checksums. Historical file-and-line citations
retain their original context and do not certify current builds.

## 2. Witnessed difference and admitted observation

### 2.0 One does not supply the signature

[ANA-666 One](../ANA-666-ONE/paper.md) says that nothing further follows from the saying. In particular it does not supply a carrier \(X\), a relation \(D\), elements \(a\) and \(b\), or a witness \(w:D(a,b)\). The tuple below is separately supplied structure. It is not derived from One, and it is not `Aleph.Obstruction.O`.

Reusable ownership stays in `fm/lean/Aleph`. This paper does not define a second obstruction calculus. The word *obstruction* has several meanings in the series. They are related and not interchangeable.

| Meaning | Mathematical type | Where it is owned |
| --- | --- | --- |
| Witnessed report collision | Relation or certificate: equal report, unequal demand | `Aleph.Obstruction.O` |
| Repair exhaustion | Quantified failure of a supplied repair menu | The repair paper that supplies the menu |
| Linear residual | Quotient class | ANA-108 and ANA-101, on their stated linear terms |
| Raw closure failure | \(d_1x \ne 0\), as in ANA-110 | ANA-110 notation \(\Gamma_2=\lVert d_1 h\rVert_1\) |
| Repaired closure | The next defect can be cancelled by an admitted second-stage repair | ANA-108 \(\Gamma_2([d_1x])=\min_u\lVert d_1x+a_2u\rVert_1\) |
| Operational refusal | Execution outcome | ANA-107 and ANA-109, not a mathematical obstruction type |

### 2.1 A distinction with an actual witness

A **witnessed difference** is a tuple

\[
 W=(X,D,a,b,w),\qquad D\subseteq X\times X,
 \quad (\forall x\in X)\;\neg D(x,x),\quad w:D(a,b).
\]

The relation is irreflexive and a related pair is supplied. Symmetry,
transitivity, decidability, finiteness, and a numerical magnitude are absent
from this definition. Ordinary equality in the ambient mathematics is
already available; a derived observational equivalence below is not a
construction of every possible notion of identity.

**Proposition 2.1 (CODA-01; inhabited distinction).** The supplied elements
satisfy \(a\ne b\).

**Proof.** Substituting \(a=b\) into \(D(a,b)\) gives \(D(a,a)\), contradicting
irreflexivity. The witness also rules out an empty carrier. ∎

Witnessed difference and report obstruction are not the same notion. An arbitrary irreflexive relation need not be symmetric. `Aleph.Obstruction.O` is symmetric (`O_symm`). `directed_not_obstruction_relation` shows that the directed pair on `Bool` is not the obstruction relation of any report and demand. `cert_to_witnessed` sends one obstruction certificate to one witnessed irreflexive relation. That direction starts from a certificate. It does not start from One.

A report \(\pi:X\to R\) and a requirement \(N:X\to Q\) are further supplied maps. The canonical obstruction is \(O_{\pi,N}(a,b)\) if and only if \(\pi(a)=\pi(b)\) and \(N(a)\ne N(b)\). A coarsening \(\pi'=f\circ\pi\) cannot remove an existing obstruction for the same requirement. Forgetting is lawful when the protected requirement still descends, that is when \(\pi(a)=\pi(b)\) implies \(N(a)=N(b)\). The joint report \(J(x)=(\pi(x),N(x))\) is the least refinement that keeps both, as in `Aleph.Refinement.Joint` and `joint_adequate`. It is not thereby the cheapest instrument, and it is not an executable repair when access to \(N\) has not been supplied.

A detector is a different signature. It consists of
\(\delta:X\times X\to V\) and a designated \(0_V\). If
\(\delta(x,x)=0_V\) for every \(x\), and
\(\delta(a,b)\ne0_V\), then \(D_\delta(x,y)\) defined by
\(\delta(x,y)\ne0_V\) supplies a witnessed irreflexive relation. The proof of
\(a\ne b\) is the same substitution argument. Symmetry requires another
law. A quotient by \(\delta(x,y)=0_V\) requires that zero relation to be an
equivalence relation. Neither a zero diagonal nor a nonzero pair supplies
all those laws.

This distinction reconciles two objects called “primitive difference” in
the sources: the detector-and-quotient primer and the witnessed relation.
The former is an admitted evaluation model. The latter is the starting
signature adopted here. Their conditional bridge does not identify them.

### 2.2 Observation and the query it must preserve

Add an observation \(p:X\to P\). Define
\(x\sim_p y\) when \(p(x)=p(y)\). Equality in \(P\) makes this relation
reflexive, symmetric, and transitive. Those laws come from the observation
model, not from the irreflexive relation \(D\).

Add a query \(q:X\to Y\). Let \(I=p(X)\) be the **realized image**, considered
as a subset of \(P\). Query descent asks for a map
\(\bar q:I\to Y\) satisfying \(\bar q(p(x))=q(x)\).

**Theorem 2.2 (CODA-02; descent on the image).** A unique image factor
\(\bar q\) exists if and only if the query is constant on every observation
fiber:

\[
 p(x)=p(y)\quad\Longrightarrow\quad q(x)=q(y).
\]

**Proof.** A factor sends equal observations to equal answers. Conversely,
for each realized \(z\), choose an \(x\) with \(p(x)=z\) and put
\(\bar q(z)=q(x)\). Fiber constancy makes this definition independent of
the representative. Any other factor agrees at \(z\), since \(z\) has a
representative. If \(X\) is empty, so is its image, and the empty function
is the unique factor. ∎

The local Lean implementation uses classical selection for the image
factor; its uniqueness proof reports `Quot.sound`. These are explicit
dependencies, not a claim of an executable inverse on an arbitrary infinite
space. On a supplied finite domain the Python routine constructs the factor
by enumerating fibers and uses no such infinite selection procedure.

A map on all of \(P\) is a stronger request. The theorem ensures no value
off the image. If \(X=\varnothing\), \(P\) is a singleton, and
\(Y=\varnothing\), the image factor exists but no map \(P\to Y\) does.
Even when an extension exists, off-image values need not be unique.

### 2.3 Collisions and the limits of post-processing

A **collision witness** is a pair \(x,y\) with the same observation and
different query answers. On \(X=\{0,1\}^2\), the observation
\(p(u,v)=u\) cannot recover \(q(u,v)=v\), as \((0,0)\) and \((0,1)\)
witness. It does recover \(q(u,v)=2u\). Adequacy is query-relative.

**Proposition 2.3 (CODA-03; collision persistence and repair).** A collision
rules out a factor through \(p\) and through every coarsening \(c\circ p\).
Any new observation \(p'\) through which the same query factors must
separate that pair.

**Proof.** Equality \(p(x)=p(y)\) remains equality after applying \(c\).
A factor would then imply \(q(x)=q(y)\), a contradiction. Applying the same
argument to \(p'\) establishes the second assertion. ∎

The last conclusion is necessary, not sufficient: separating one exhibited
pair can leave another collision. Bundling an informative additional
observation can help; repeating or relabeling the same collapsed observation
cannot. A detector that displays the same value for every state is adequate
only for queries constant on that whole domain.

## 3. Repair families, search budgets, and extension

A repair problem supplies a set \(A\) of admitted moves and a predicate
\(R(a)\) saying that move \(a\) meets the protected requirement. A protected
requirement might preserve a query, maintain a distinction, or satisfy a
constraint. Its choice is part of the problem. Define

\[
 \operatorname{Exhausted}(A,R)
 \quad:\Longleftrightarrow\quad
 (\forall a\in A)\;\neg R(a).
\]

An obstruction is this scoped assertion or a proved criterion for it.
A search log that stops after checking part of \(A\) does not establish it.
An empty menu is vacuously exhausted; this is not evidence about any larger
class of possible repairs.

**Proposition 3.1 (CODA-04; exhaustion and ties).** A working member of \(A\)
refutes exhaustion. If \(B\subseteq A\), exhaustion of \(A\) implies
exhaustion of \(B\); the reverse implication fails. If a cost
\(c:A\to V\) takes values in a preorder and \(c(a)=c(b)\), every attained
minimum property of \(a\) is also a minimum property of \(b\).

**Proof.** Instantiate the exhaustion assertion at the working member.
Restricting the exhaustive condition establishes the submenu implication. For its
failed converse, take \(A=\{0,1\}\), \(B=\{0\}\), and \(R(a)\) meaning
\(a=1\). For ties, substitute \(c(b)=c(a)\) into
\(c(a)\le c(x)\) for every candidate \(x\). ∎

No minimum-existence theorem follows solely from a preorder. A finite
nonempty successful menu with rational costs does attain its least cost;
the companion enumerator returns **all** tied minimizers. During a partial
search it may report working witnesses, but withholds a minimum claim
because an unchecked candidate may be cheaper.

The source phrase “remove the obstruction or construct structure” is used
here as a workflow rule. A **repair** uses already declared operations. An
**extension** changes the observation, carrier, operations, or requirements
and therefore creates a new problem whose relationship to the old one
must be stated. Failure of all current repairs does not prove that a
successful extension exists or select one. Refusal records a reason to stop
an attempt. It can coexist with a residual and an open extension question.

The cost measure and any choice among tied candidates are separate
declarations. Ties may be identified only under an explicitly justified
equivalence that preserves the relevant success and cost properties.
Counting one class after such a quotient is a statement about that quotient.

## 4. Finite obstruction calculus: a declared algebraic extension

### 4.1 The packet and its quotient values

FOC adds finite-dimensional real vector spaces and linear maps

\[
 C^0\xrightarrow{d_0}C^1\xrightarrow{d_1}C^2,
 \qquad U^2\xrightarrow{a_2}C^2,
 \qquad d_1d_0=0.
\]

Choose coordinates and strictly positive weights \(w_i\), defining
\(\|v\|_{1,w}=\sum_i w_i|v_i|\). The full declared linear repair
subspaces are \(M_1=\operatorname{im}d_0\) and
\(M_2=\operatorname{im}a_2\). “Admitted” here means belonging to the
mathematical repair class; it does not mean institutionally authorized.

For \(x\in C^1\), define

\[
 \Phi_1([x])=\min_f\|x+d_0f\|_{1,w_1},\qquad
 \Gamma_2([d_1x])=\min_u\|d_1x+a_2u\|_{1,w_2}.
\]

**Theorem 4.1 (CODA-05; quotient diagnostics and trichotomy).** These minima
are attained, depend only on the displayed quotient classes, and vanish
exactly when their arguments belong to the respective repair subspaces.
Exactly one of the following grades holds:

| Grade | Condition | Meaning within this packet |
|---|---|---|
| `ExactRepair` | \(\Phi_1=0\) | A declared stage-one repair removes the vector. |
| `CoherentResidual` | \(\Phi_1>0,\ \Gamma_2=0\) | The first class remains; its next defect is stage-two repairable. |
| `NonclosedDefect` | \(\Phi_1>0,\ \Gamma_2>0\) | Both stated repair quotients detect a remaining class. |

**Proof.** Each repair set is an affine translate of a finite-dimensional
linear subspace and is closed. A sequence whose norms approach the infimum
can be chosen bounded. In finite dimension it has a convergent subsequence;
the limit remains in the affine subspace and attains the infimum. Strictly
positive weights make zero norm equivalent to the zero vector. Thus zero
minimum is equivalent to membership in the repair subspace. Translating a
representative by an element of that subspace leaves the affine repair set
unchanged. Finally, \(d_1d_0=0\) ensures that changing the first
representative does not change \(d_1x\), and that \(\Phi_1=0\) implies
\(\Gamma_2=0\). Nonnegativity then gives the three disjoint cases. ∎

This theorem has a prose proof here. The companion code implements the
explicit packet below, not a general optimizer, and the local Lean library
does not mechanize the finite-dimensional compactness argument.
With zero weights, a nonzero vector can have zero score. With nonlinear,
incompletely enumerated, or nonclosed repair sets, the proof needs different
hypotheses. A failed packet validation precedes classification.

### 4.2 A certificate that can be checked independently

**Proposition 4.2 (CODA-06; a matching dual bound).** Suppose
\(r=x+d_0f\), a covector \(y\) satisfies \(y d_0=0\) and
\(|y_i|\le w_i\), and \(y(x)=\|r\|_{1,w}\). Then \(f\) is an optimal
repair and that common value equals \(\Phi_1([x])\).

**Proof.** For every \(g\), annihilation gives
\(y(x+d_0g)=y(x)\), while the coordinate bounds give
\(y(x+d_0g)\le\|x+d_0g\|_{1,w}\). The supplied repair attains this lower
bound. ∎

The proposition checks a supplied certificate; it does not assert that a
particular solver always finds one. A stored certificate should identify the
packet, weights, and query it concerns. The example JSON records its exact
input, and the package manifest binds its bytes to the implementation.

Take \(C^1=\mathbb R^3\), \(d_0(t)=(t,0,0)\),
\(d_1(a,b,c)=c\), and \(a_2=0\), with unit weights. Then

\[
 f=-a,\quad r=(0,b,c),\quad
 \Phi_1=|b|+|c|,\quad\Gamma_2=|c|,
 \quad y=(0,\operatorname{sgn}b,\operatorname{sgn}c).
\]

The covector supplies the matching lower bound even though infinitely many
real repairs were available. The exact rational examples are:

| Input | Repair | Residual | \(\Phi_1\) | \(\Gamma_2\) | Grade |
|---|---|---|---:|---:|---|
| \((2,0,0)\) | \(-2\) | \((0,0,0)\) | 0 | 0 | `ExactRepair` |
| \((2,3,0)\) | \(-2\) | \((0,3,0)\) | 3 | 0 | `CoherentResidual` |
| \((2,3,5)\) | \(-2\) | \((0,3,5)\) | 8 | 5 | `NonclosedDefect` |

![Two diagnostics distinguish three outcomes under the same declared repair maps. The numbers are finite example values, not measured physical quantities.](images/coda_foc_outcomes.png)

“Coherent” describes the next quotient in this packet. It does not establish
stability under every extension, a global mathematical object, or authority.

## 5. Representation transport and local-to-global obstruction

### 5.1 MUR: what a transport certificate establishes

A representation transport consists of maps \(F:X\to X'\) and
\(f:P\to P'\), observations \(p,p'\), and a commuting-square obligation

\[
 p'\circ F=f\circ p.
\]

**Proposition 5.1 (CODA-07; transported query factor).** If
\(q'=\bar q'\circ p'\), then
\(q'\circ F=\bar q'\circ f\circ p\).

**Proof.** Substitute the square identity into
\(q'(F(x))=\bar q'(p'(F(x)))\). ∎

This statement transfers a particular query. It does not make \(F\)
injective, supply an inverse, preserve every other query, or supply a grant.
For FOC packets, compatible linear transports satisfy
\(T_1d_0=d'_0T_0\), \(T_2d_1=d'_1T_1\), and
\(T_2a_2=a'_2S_2\). These laws preserve the relevant algebraic relations.
Quantitative norm preservation additionally needs a bound or isometry law.

MUR contributes a **loss ledger**: which protected distinctions were erased,
identified, approximated, or left unresolved by a transport. These are
reports about the named map. A field called “lossless” cannot replace a
proof that a protected query is preserved. Subtraction of two transported
objects is meaningful only after an additive comparison object has been
chosen; a general commuting-square failure is first a failed equality.

### 5.2 OR: local solvability is insufficient for a global section

Comparison among several presentations adds overlap and compatibility data.
Let three vertices carry values \(s_0,s_1,s_2\in\mathbb F_2\). Impose

\[
 s_0+s_1=0,\qquad s_1+s_2=0,\qquad s_2+s_0=1.
\]

**Proposition 5.2 (CODA-08; an explicit gluing obstruction).** Each edge
equation has solutions, but the three equations have no common solution.

**Proof.** An equality edge admits \((0,0)\); the unequal edge admits
\((0,1)\). The first two global equations imply \(s_0=s_1=s_2\), contradicting
the third. Equivalently, summing the three equations in \(\mathbb F_2\)
gives \(0=1\). ∎

There are four assignments on the three-vertex carrier satisfying any
single edge equation and zero satisfying all three. The local Lean proof
uses Boolean equality and inequality for the same pattern. This is a
local-solvability counterexample: it does not supply a compatible family of
local sections and then refute a sheaf gluing axiom. The missing condition
is precisely compatible choices on shared vertices.

Averaging the three edge verdicts does not repair the contradictory system.
One must change a constraint, extend the representation with an explicit
translation, or retain the obstruction. Each action changes the stated
problem and belongs in the loss and change records.

## 6. Finite shadows, continuum models, and query descent

### 6.1 The roles of CS, Q, and CS_Q

A finite shadow is a declared observation \(p_\lambda:X\to P_\lambda\).
A family may have refinement maps and compatibility laws. Calling its
index set a scale does not itself supply an order, a topology, cofinality,
an inverse limit, or a convergence theorem. Q concerns continuum models
when their required metric, topological, analytic, or completion data are
admitted. CS_Q asks whether a particular continuum query factors through
the relevant shadow or family of shadows.

The image-factor theorem answers the exact descent question. It does not
construct the continuum domain, prove continuity, or turn infinitely many
conditions into a finite verifier. Approximate descent instead needs a
declared error notion and a bound; exact and approximate questions should
not share an unqualified success label.

### 6.2 Finite samples do not determine an arbitrary continuous integral

**Proposition 6.1 (CODA-09; the sampling collision).** On a nondegenerate
compact real interval, a finite set of point samples does not determine
the integral of every continuous function.

**Proof.** For sample nodes \(x_1,\ldots,x_k\), set
\(h(x)=\prod_i(x-x_i)^2\); for no nodes take \(h=1\). This polynomial
vanishes at every node, is nonnegative everywhere, and is positive on some
subinterval because a finite set does not fill the interval. Its integral
is strictly positive. Thus \(f\) and \(f+h\) have identical samples but
different integrals, giving a collision for the integral query. ∎

The proof is analytic prose, not a theorem in the local Lean package.
An exact polynomial instance is replayed in Python. On \([0,10]\), use
samples at \(0,5,10\), put \(u=x/10\), and choose

\[
 f(x)=x,\qquad h(x)=[u(u-\tfrac12)(u-1)]^2.
\]

Direct polynomial integration gives
\(\int_0^{10}h(x)\,dx=1/84\). The common samples are \((0,5,10)\),
but the integrals are \(50\) and \(50+1/84=4201/84\).
If the admissible class is instead affine functions, distinct endpoint
samples determine the function and its integral. That is a narrower domain
with an explicit reconstruction law.

### 6.3 A worked calculation with all boundaries visible

**Proposition 6.2 (CODA-10; affine quadrature).** For \(f(x)=x\) on
\([0,10]\), an equal partition with \(N\ge1\) panels gives

\[
 L_N=50-\frac{50}{N},\qquad
 R_N=50+\frac{50}{N},\qquad
 T_N=\frac{L_N+R_N}{2}=50=\int_0^{10}x\,dx.
\]

**Proof.** With \(\Delta x=10/N\), the left sum is
\((100/N^2)\sum_{i=0}^{N-1}i\), and the right sum replaces the index range
by \(1,\ldots,N\). The two arithmetic-sum formulas give the displayed
values. Their average is 50; direct integration gives the same value. ∎

![The trapezoid value is exact for the admitted affine function. The plotted finite panel counts and errors do not reconstruct arbitrary continuous functions or establish a new continuum theory.](images/coda_quadrature.png)

At \(N=10\), the three values are 45, 55, and 50. Their relationship has
a proof; it is not a vote for the middle answer. The scalar error \(50/N\)
is a diagnostic relative to this quadrature and this query. If a full
repair family contains the exact trapezoid replacement, the residual after
optimal repair is zero. Calling the pre-repair quadrature error a surviving
FOC obstruction would be incorrect.

The continuum interval and ordinary integral were admitted before this
calculation. The finite calculation evaluates a query about them. It neither
derives their existence from witnessed difference nor authorizes an action.

## 7. FDA and GTLA: evidence, standing, and permission

FDA organizes the movement from a proposal to a finite packet, verifier
result, and scoped decision grade. GTLA is used here for the architecture
that records how evidence and separately supplied grants relate. A proposed
admission record identifies the proposal, its scope, the supporting evidence,
and its grant. Verifier soundness and the grantor's standing are assumptions
whose justification must be supplied outside a mere status flag.

**Policy and proposition 7.1 (CODA-11).** In the declared logical model
\(\operatorname{Standing}(E,G):=E\land G\), standing implies a grant,
whereas evidence alone does not imply standing.

**Proof.** A conjunction supplies its second component. The valuation
\(E=\mathrm{True}\), \(G=\mathrm{False}\) has evidence and lacks standing. ∎

The theorem is elementary because the policy is explicit. It establishes a
property of that model. It does not authenticate a grantor, enforce roles,
provide a cryptographic signature, or assert that every possible institution
must use this policy. An authorization system may use automated rules, but
the rules and their authority must then be admitted and justified as data
of that system. Mathematical evaluation does not supply them solely by
returning a low defect.

The historical sources sometimes put “authority” inside a terminal type or
inside a conjunction of successful checks. Here a terminal reports the
evaluation outcome; an admission record separately records a grant. Solely
renaming a Boolean conjunction as a dependent record does not authenticate
its contents. Conversely, a typed residual and a valid grant for some other
scope may coexist on one object. There is no assertion that every residual
forbids every kind of permission.

Typical outcomes include a successful repair witness, a negative result
over the declared menu, a retained tie, `BudgetUnknown`, a typed refusal,
and an open extension obligation. A refusal can accompany a calculation;
it is not represented by a large numerical defect. “No rule in this menu”
does not become “false globally.” A receipt supports a statement about a
particular run only to the extent that its inputs, computation, and verifier
are actually checked.

## 8. Typed residuals and the unified research architecture

### 8.1 A: the remainder of a declared closure attempt

Let a closure discipline \(\Lambda\) specify an attempted construction,
its comparison, and the target class of acceptable results. A residual is
what remains under that declared attempt. A categorical cofiber residual
requires a category and a cofiber construction; it is not another name for
every numerical error. A decomposition of a residual requires actual
decomposition data and a subsequent classification of its pieces.

The A sources contribute the rule that unsuccessful closure is recorded
as absorption where proved, a typed remainder, a refusal, or an unresolved
attempt. An unverified claim that every repair was tried is insufficient
to call a remainder permanent. An observer that collapses the distinction
of interest can also hide the remainder. A “surviving anomalon” therefore
requires explicit closure, observer, and nonvanishing hypotheses. No
existence axiom for anomalons is used by the local proofs in this package.

### 8.2 Eight components and one authority architecture

**Definition 8.1 (CODA-13; organizational interfaces).** The eight component
names designate the responsibilities below. GTLA is the overarching
authority architecture rather than an additional necessary mathematical
layer. This arrangement is an editorial and research organization, not a
theorem that exactly these components must exist.

| Component | Admitted input | Main question or output | Boundary |
|---|---|---|---|
| FOC — Finite Obstruction Calculus | Complex, full repair subspaces, positive weights | Quotient class, diagnostic, checked certificate | Low defect does not supply permission. |
| FDA — Finite Descent Authority | Proposal, packet, verifier, grant conditions | Scoped evaluation and admission conditions | Soundness and grantor legitimacy remain assumptions. |
| MUR — Meta-Unifying Re-Presentation | Representations and a declared family of maps | Commuting comparisons and loss records | Transport need not be invertible or norm preserving. |
| OR — Omniversal Re-Presentation | A declared diagram and compatibility data | Global section or gluing obstruction | Local solvability alone is insufficient. |
| CS — Continuum Shadow | Observation family and declared refinement laws | Query-relative finite information | A family name supplies no limit theorem. |
| Q — Continuum | Explicit analytic or completion data | Continuum model and scoped queries | No quantum or ontology theorem follows from the name. |
| CS_Q — Continuum Shadow–Continuum Bridge | Profile map and query | Factor on the realized image, or a collision | An image factor is not a total inverse. |
| A — Anomalon | Closure discipline, observer, typed remainder | Residual classification and next obligation | A remainder supplies neither its own origin nor authority. |

The inherited names “MUR” and “OR” in component titles do not
quantify over every representation or every world. Every theorem still
names its actual domain. FOC's linear model and Q's analytic models are
extensions of the foundational language; neither is inferred from it.

### 8.3 One operational loop, with its status stated

**Declared workflow (CODA-14).** A proposed run records the following stages:

1. Supply a proposal or datum and record its source.
2. Declare the state space, observation, protected query or constraint,
   repair menu, cost, budget, and verifier before the relevant evaluation.
3. Evaluate and return a witness, obstruction, tie, unresolved result, or
   refusal with its scope.
4. Seek or check a grant when an actual admission requires one under the
   chosen policy.
5. Apply the admitted change, replay its evidence, and record remaining
   obligations and losses.

Within this proposed interface, supply presents information without itself
changing the admitted mathematical state. An admission is the designated
state-changing operation. This is an interface choice here, not a claim
that all software or reasoning changes state in this way.

| Operation | Required record | What the record alone does not establish |
|---|---|---|
| Supply | Source and content | Admission |
| Admission | Named change, scope, grant when required | Grantor legitimacy |
| Observation | Domain, map, query | Adequacy for every query |
| Obstruction | Witness or quantified repair exclusion | Global impossibility |
| Menu | Enumerated domain or a justified quantifier | Exhaustion from a timeout |
| Cost | Measure and comparison rule | A uniquely preferred measure |
| Ties | All retained minimizers or justified classes | A selected representative |
| License | Grant object and scope | Permission outside that scope |
| Repair | Move and preserved requirements | Existence of an extension |
| Result | Typed payload and diagnostic | A grant |
| Terminal | Stop condition and extent of evaluation | Truth outside that extent |
| Refusal | Reason and affected operation | A numerical residual |
| Replay | Inputs, implementation, command, output | Semantic correctness by hashing alone |
| Leftover | Open question, blocker, proposed next test | A result already obtained |
| Order | Event sequence or commit relationship | A physical or intrinsic clock |

A research run, a chain of runs, and a library entry may each be organized
with these records. Their similarity is a design analogy. Encoding and
replaying a real research run inside the sealed kernel remains a separate
open research obligation.

### 8.4 The six foundational authority boundaries and invariant enforcements

To prevent epistemic conflation across proposal generation, evidence verification, and normative authorization, CODA integrates six foundational invariant boundaries formulated as declared policies (Papers 004, 005, 027, 028, 029, and 030).

**Policy 8.3 (CODA-21; Coproduct Separation Invariant).** In the declared evaluation-authority interface, the evidence type \(\mathbb{E}\) and the authority terminal \(\mathbb{T}\) are strictly separated into a coproduct:
\[
 \mathbb{T} := \mathbb{T}_{\mathsf{auth}} \amalg \mathbb{T}_{\mathrm{res}} \amalg \mathbb{F}_{\mathrm{term}},
\]
where \(\mathbb{T}_{\mathsf{auth}}\) denotes an authorized grant, \(\mathbb{T}_{\mathrm{res}}\) denotes a typed residual with explicit unresolved debt, and \(\mathbb{F}_{\mathrm{term}}\) denotes a terminal refusal. The declared policy requires guards appropriate to each branch. For admission into the authorizing terminal \(\mathbb{T}_{\mathsf{auth}}\), all seven FDA guards must hold, including g₃ `zero_residual_mass` and g₇ `no_refusal`, with the guards derived from an evidence record and an external grant supplied separately (Paper 027). For non-authorizing terminals (\(\mathbb{T}_{\mathrm{res}}\) and \(\mathbb{F}_{\mathrm{term}}\)), admission does not assert zero residual mass or absence of refusal; rather, \(\mathbb{T}_{\mathrm{res}}\) records positive residual mass under valid determinism and structure preservation, while \(\mathbb{F}_{\mathrm{term}}\) routes a terminal refusal upon detecting an obstruction or scope violation. The FDA guard identifiers are g₁ `accepted`, g₂ `deterministic`, g₃ `zero_residual_mass`, g₄ `skeleton_preserving`, g₅ `exhaustive`, g₆ `no_pending_lift`, and g₇ `no_refusal`. These names refer to `coda_fda_core.derive_guards` in the separate FDA package. The finite CODA application uses a different seven-check firewall and does not construct this FDA standing witness. Aleph `SevenGuards` in `fm/lean/Aleph/0.8.6.0.3.AuthorityFirewall.lean` is a third record: `replayHash`, `matchingReplay`, `terminalizer`, `exhaustive`, `zeroDefect`, `descentWitness`, and `fresh`. Sharing the number seven does not identify these records. `asserted_guards_not_evidence` and `no_guard_truth_decoder` say that an all-green guard record is not evidence and is not a decoder of claim truth.

**Policy 8.4 (CODA-22; Role Non-Impersonation Invariant).** The proposal category \(\mathcal{P}\), evaluation category \(\mathcal{E}\), and authorization category \(\mathcal{A}\) have disjoint morphism classes. In particular, no morphism in \(\mathcal{P}\) or \(\mathcal{E}\) can be cast or type-pushed into \(\mathcal{A}\). The policy requires an automated solver, heuristic searcher, or reasoning system to act within \(\mathcal{P}\) without issuing its own verification receipt or execution grant (Paper 004). This is a design requirement; this section supplies no proof that an implementation enforces it.

**Policy 8.5 (CODA-23; Authority Gap Invariant).** Epistemic verification does not entail normative authorization:
\[
 \operatorname{eval}(x) = \mathrm{valid} \;\nRightarrow\; \operatorname{grant}(x) = \mathrm{authorized}.
\]
A vanishing mathematical residual (\(\|\Omega\| = 0\)) or valid dual witness certificate confirms mathematical consistency; it does not supply administrative or operational entitlement to execute state changes (Paper 005).

**Policy 8.6 (CODA-24; Reasoning Authority Non-Generation Invariant).** Under the assumption that each evaluation step preserves the evaluation domain (\(\operatorname{step}(\mathcal{E}) \subseteq \mathcal{E}\)), finite computation cycles, deductive steps, and heuristic tree searches cannot synthesize authority tokens:
\[
 \forall n \in \mathbb{N},\quad \operatorname{step}^n(\mathcal{E}) \subseteq \mathcal{E}.
\]
Every reasoning loop is **required** to run under a finite budget that can interrupt it (\(T < T_{\max}\)); a check made only between steps does not satisfy this (see change log regarding the 2026-09-23 withdrawal of implementation claims). If the budget is exhausted without terminal certificate generation, the system returns `BudgetUnknown` or a typed refusal, rather than an unearned pass (Paper 028).

**Policy 8.7 (CODA-25; historical register commitment).** The formula \(\mathrm{Real}_0 = \text{Diff} \cup \text{Struct}\), and the same shape in ANA-101 as A-T8, is a historical commitment. It is not a theorem, not a consequence of One, and not an active foundational partition. Primitive Difference in that formula already names a nonzero obstruction posterior to a declared evaluation. The scoped policy that remains (Paper 029; see change log) is narrower: a class whose exact \(\ell^1\) quotient distance (the FOC-T2 optimum, not a feasible dual pairing) is positive is retained, not smoothed, averaged or suppressed, in an append-only register whose fingerprint covers the shape-qualified defect data. The finite CODA application implements this with a JSONL file in which the first registration of a fingerprint wins. The file is persistent, not immutable: whoever controls the file system can delete it. Retention is a declared policy. It does not create authority.

**Policy 8.8 (CODA-26; Verification Limits Invariant).** A finite formal verifier operating over finite states cannot decide arbitrary undecidable authorization envelopes, nor evaluate self-referential authorization envelopes lacking an admitted grounded carrier or stratified fixed point. Self-reference alone does not establish undecidability without a demonstrated diagonal obstruction. When evidence identifies such a scope limitation, the policy requires the system to halt closed into \(\mathbb{F}_{\mathrm{term}}(\text{refusal})\) with explicit scope documentation, rather than defaulting to an open execution license (Paper 030). The condition must be derived from the envelope; an unbound caller assertion does not establish it. This policy does not supply a general decision procedure for undecidable envelopes.

## 9. A failed construction and the faithful-functor target

The discipline source proposes a category of finite presentations modulo
span isomorphism, an intensional trace category, an erasure functor, and a
faithful functor from each finite groupoid. Its accompanying implementation
does not establish that target.

**Proposition 9.1 (CODA-12; the inherited point-span collision).** The
inherited construction is not faithful on the one-object groupoid
\(\mathbb Z_2\).

**Proof.** The distinct arrows \(e\) and \(g\) both map to the same span
\(1\leftarrow1\to1\), with the same leg maps and zero cost. Their images
are equal even before passing to span-isomorphism classes. Thus the map
on that hom-set is not injective. ∎

The Python method `check_faithfulness()` checks uniqueness of dictionary
keys, so it returns true for these two distinct names despite the collision
of their represented values. The included audit runs the actual preserved
source and records this contradiction. The inherited Lean construction
also ignores its arrow argument in `groupoidArrowSpan`; its seven stated
theorems concern costs and erasure, not injectivity. The new local Lean
theorem establishes the general obstruction for a constant map on two Boolean
inputs, while the source audit binds that pattern to the Python example.

**Open target (CODA-17).** Construct the proposed presentation and trace
categories, establish identity and associativity on the declared morphism
classes, and formalize a faithful functor with the advertised transport
structure. A repair must distinguish parallel arrows in the represented
hom-set; unique source names are insufficient. Extensional cost must be
well defined on the quotient, while intensional work belongs to traces.
Inverse round trips can have identity as their erased morphism and positive
declared trace work, but a cost calculation alone establishes no functor law.

The counterexample refutes this candidate, not the existence of every
possible faithful construction. The target remains open in this package.
No subsumption of homotopy type theory, higher category theory, or any
other foundation is asserted.

## 10. Evidence status, historical custody, and limitations

### 10.1 Current local evidence

The companion [Python core](code/coda_core.py) implements finite image
factorization, bounded menu evaluation, the coordinate FOC packet and an
independent certificate checker, binary constraint enumeration, and exact
quadrature and polynomial examples. It rejects floating-point and Boolean
values at its rational arithmetic boundary. Its calculations exercise the
written statements; exhaustive Boolean tests concern the enumerated domains.

The [Lean root](lean4/README.md) builds `Foundations.lean` and
`Boundaries.lean` with Lean 4.33.0 and `Std` only. The twenty audited
declarations cover witnessed distinction, image descent, collision laws,
repair-menu scope, ties, a transport identity, the triangle example, and
two elementary non-inference examples. General norm optimization,
continuous integration, a faithful groupoid functor, the whole component
architecture, and deployment authorization are not mechanized there.

The [worked notebook](jupyter_notebooks/01_coda_walkthrough.ipynb) follows
the paper's examples. Figures are generated from those exact example values;
rendering converts them to floating-point display coordinates only. Current
commands and results are recorded in [validation](docs/validation.md).

### 10.2 What the older records establish

**Historical report (CODA-15).** The recovery note describes a 2026-09-01
survey of 865 Lean files, 773 distinct contents, 92 duplicates, 261 Mathlib
importers, and 262 cited names. Its recorded scan classified 250 names as
declarations, five as mentions, and seven as missing. The note also reports
builds from scratch copies whose source copies and six ignored logs were not
committed. Those logs are unavailable in the current package; their earlier
reported outcomes are summarized with this limitation in
[historical build records](docs/historical_build_logs.md). The source manifest
pins the original recovery note, scanner and scan output externally. The scan
locates declaration names; it does not establish semantic correspondence or a
successful current build. No local custody or replay claim is made for the
missing logs or scratch sources.

The source ledgers identify missing or placeholder theorem homes, conflicting
status tables, and a declared `anomalon_exists` axiom. The consolidation
neither upgrades those claims nor declares that their evidence must still
be missing in every later checkout. Their current disposition is historical
or open until individually re-established. The original claim IDs remain
mapped in the unified ledger; the proof of a narrower statement does not
discharge a broader historical claim.

**External boundary (CODA-16).** The sealed derivation is cited only as
[`sealed-derivation-v1`, commit `3100c4e`](https://github.com/dbccpage/19L57G1/tree/3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a).
Its recorded mechanical stopping conditions are not a verdict on all
mathematical interpretations. No sealed source or gate implementation is
imported into this package. The local elementary proofs were written on
the CODA side from the stated definitions. Later research references in
the externally pinned design retain their immutable commits and historical status;
they are not recertified by this consolidation.

### 10.3 The remaining programme

**Open programme (CODA-18).** The source design's N1–N10 and D1–D9 targets
remain a dated research agenda, available in its externally pinned §§7–8. The
consolidated package makes no new completion claim for them. Their central
obligations can be stated as follows:

| Obligation | Evidence needed to advance it |
|---|---|
| Lost or mismatched proof homes | Exact source, build root, theorem statement, axiom report, and claim comparison |
| A successful faithful representation | The category construction and hom-set injectivity required in §9 |
| Self-hosting and a running instance | An actual encoded run with replayed events and terminal correspondence |
| Endogenous demand, stake, and selection | A theorem or countermodel in a stated grammar and candidate class |
| Removal and unprompted transitions | A new event grammar and rechecked preservation laws |
| Multiple observers | Declared observation maps and query/repair comparisons on a common domain |
| Limits and continuum structure | Stage maps, topology or metric, existence, compatibility, and relevant convergence proofs |
| Costs and conserved quantities | Explicit measures with invariant, monotonicity, or transformation laws |
| General mathematical comparisons | A sound interpretation or other precisely stated model construction |
| Publication or catalog admission | The applicable author, producer, metadata, and release decisions |

This package does not derive Hilbert space, the Born rule, a physical clock,
an exhaustive classification of mathematical structures, or an unconditional
authorization rule. It does not close the sealed derivation's residual
register, establish an intrinsic origin of every new question, or turn
finite agreement into semantic closure.

## 11. Conclusion

CODA's unified contribution here is a sequence of explicit obligations.
A supplied distinction precedes an observation; a query descends exactly
when it is constant on the observation fibers; a repair result is quantified
over its declared family; a transport or global section needs its own
compatibility laws; an action needs the permission required by its stated
policy. The examples show where each implication succeeds and where it
fails. The claim ledger preserves the difference between these results,
their implementations, and the programme's open constructions.

## Source references and reading map

| Key | Source | Role in this paper |
|---|---|---|
| S-DES | Historical design (v1.1) | Operational loop, component census, proposed notation, dated research targets |
| S-FDN | Foundational manuscript | Witnessed difference, image factorization, menu scope, and shared interfaces |
| S-DIS | Discipline statement | Author-fixed name, declaration pricing, withdrawals, and faithful-functor target |
| R-A | A-series recovery | Beginning, observer failures, residual typing, and conditional anomalon claims |
| R-CS | CS-series recovery | Finite shadows, detector adequacy, image-reverse limits, and bridge evidence |
| R-F | FDA, FOC, NSA recovery | Repair quotients, verifier and authority boundaries, and nonselection scope |
| R-M | MUR, OR, discipline recovery | Transport, loss, compatibility, integral example, and target construction |
| R-Q | Q-series recovery | Quarantined questions, collision barriers, and finite/continuum non-inference |
| R-L | Lean recovery | Dated source census and limits of historical build custody |
| P-004 | Paper 004 | Role Non-Impersonation and Authority Preservation |
| P-005 | Paper 005 | The Authority Gap (Verification != Authorization) |
| P-027 | Paper 027 | The Authority Firewall: Machine-Checked Separation of Evidence from Authority |
| P-028 | Paper 028 | Finite Authority and Non-Terminal Computation |
| P-029 | Paper 029 | The Anomalon Boundary: Difference and Structure |
| P-030 | Paper 030 | Authority Firewall and Verification Limits |

Historical file-and-line references inside these notes may point to an
earlier estate. The original changelog records the custody object
`dbccpage/CODA@4c5c8dc5b3d974841aa47ac9789733b6834cbd66:coda_atlas/F004_papers/000_coda/`.
The source manifest distinguishes seventeen byte-verified local sources from
twenty-two externally pinned tracked inputs. It does not independently recover
every external object cited by those inputs.

<a id="part-prim"></a>

## Primitive axiomatics (was ANA-110)

## Primitive Axiomatics of Finite Obstruction Calculus

### Subtitle

Evaluation Preorders, Quotient Residuals, Closure Charge, and Observer-Selected Geometry

**Author:** Jeremy H. Carroll

**Date:** 2026-09-21

**Version:** v2.10.0 Pre-Print

**Lexicon Root Typing:** In the canonical CODA two-root ontology, Root W designates the Genesis admission kernel $K = (X, R, \operatorname{Irr}(R))$ with designated witness $d = (a, b, w : R(a, b))$, capturing primitive difference as an admitted, unentailed non-identification. In strict contrast, Paper A's cochain complex and defect spaces are typed exclusively as **Root P** (the evaluation kernel and quotient defect $Q^1 = C^1 / \operatorname{im}(d_0)$). Root P evaluates inconsistency across local comparisons; it is an evaluation readout, not the admission origin, and Root P is never conflated with Root W.
**Status:** candidate republication v2.10.0 (v2.10 release remediation: S6 morphism invariant audit and 432 retraction, quantum principal minors PSD and Schatten-1 trace distance remediation, concrete 6-vertex RP^2 torsion witness deposit, Lean-backed scope alignment)
**Publication note:** This version is a corrected finite axiomatics republication. The finite degree-1 core is EMBED-strength and Lean-backed; Conditional Reflection remains conjectural pending the initiality-to-reflection lemma.
**Authority:** none conferred by the obstruction diagnostics (Φ₁, Γ₂, R_cl) alone; this document supplies foundational vocabulary, not authority (see §0.2 A9, §2.3, §2.4, and the Boundary fences in [paper_claim_ledger.md](paper_claim_ledger.md))
**Branch material:** quarantined into supplementary notes
**Main claim:** obstruction is quotient residual; closure failure is d₁-charge; measured magnitude is observer-selected

### Abstract

For a finite directed evaluation carrier with a chosen 2-truncated cochain complex and a scalar observer gauge, every observed edge inconsistency carries a quotient residual class, a closure charge, and a bounded obstruction signature $(\Phi_1,\Gamma_2,R_{cl})$. This paper states the primitive axiomatics for finite obstruction calculus and separates proved structure from observer-dependent assumptions. Local comparison is modeled by an evaluation relation whose reflexive-transitive closure is an **Evaluation Preorder**. Pairwise inconsistency over a chosen simplicial carrier gives a finite cochain complex, quotient residual space, and descended closure map. The core diagnostic is the obstruction signature $(\Phi_1,\Gamma_2,R_{cl})$: $\Phi_1$ measures quotient residual mass, $\Gamma_2$ measures $d_1$ closure charge, and $R_{cl}$ records their ratio. Metric magnitude is not universal; it is selected by the observer's scalar gauges, aggregation law, and compatible transformation monoid. The primary foundation (§1.0–§1.10) is developed for finite scalar carriers, while Section 2 develops exact finite extensions: higher-degree cochains (§2.0), discrete gauge physics (§2.1), and finite quantum obstruction calculus (§2.2).

---

### Why a researcher should care

Finite evaluation systems often produce local comparisons that cannot be globally reconciled — constraint solvers, distributed logs, model-evaluation traces, sensor networks, proof-search attempts, and multi-agent review pipelines all have this shape. This paper gives a finite diagnostic for that failure: the quotient $Q^1=C^1/\operatorname{im}(d_0)$ separates inconsistency removable by local reference changes from irreducible residual obstruction, while $\kappa^1([h])=d_1h$ separates closed residual obstruction from active closure failure. The payoff is a replayable three-way classification of any observed inconsistency — removable gauge, closed obstruction, or non-closed rupture. (The full boundary of what is *not* claimed is detailed in §2.3, Adversarial Boundary Adjudication, and §2.4, Summary of Claims.)

### §0.0 — Related Work and Positioning

This paper sits closest to six existing bodies of work; the references below are background anchors, not claims of direct dependence unless explicitly stated:

1. **Classical cohomology and obstruction theory** (Hatcher; Mac Lane) supply the standard cochain, coboundary, quotient, and cohomology background. This paper differs by using only a declared finite $(0,1,2)$-truncated carrier and by treating the quotient residual as an evaluation diagnostic rather than a full topological classification.
2. **Convex duality and finite linear programming** (Rockafellar) underlie the finite $\ell^1/\ell^\infty$ primal–dual certificate; here the dual witness is attached to obstruction detection over a finite evaluation graph.
3. **Functional-equation / aggregation theory** (Aczél) constrains associative aggregation laws; this paper uses those constraints only to type *when* additive $\ell^1$ aggregation is justified, never to claim $\ell^1$ universally.
4. **Sheaf-theoretic contextuality** (Abramsky & Brandenburger) is a near neighbor: both study local data that may fail to glue globally. This paper differs by focusing on scalar observer gauges, quotient-residual magnitude, and $d_1$-closure charge on a chosen finite carrier.
5. **Persistent homology / topological data analysis** (Edelsbrunner & Harer) likewise extracts finite algebraic signatures from combinatorial carriers; this paper diagnoses evaluation inconsistency through $C^1/\operatorname{im}(d_0)$ and $d_1$-closure rather than tracking homology across a filtration.
6. **Matroid rank** (Oxley) grounds the witness-rank language, used here only for finite families of exposed context residuals, not as a replacement for the quotient obstruction theory.

---

### §0.1 — Canonical Gap Disposition for Papers 000-020

This paper is the finite obstruction foundation. It does not claim to contain
the full transport, authority, continuum, or multi-agent composition tower. The
seven cross-paper gaps are therefore disposed as follows.

| Gap | Paper 000 disposition |
| --- | --- |
| Functorial transport coherence | Out of scope for Paper 000; belongs to CODA-MUR/GTLA transport. Paper 000 does not certify multi-step representation changes without $\chi$-coherence. |
| Bounded nerve / Dold-Kan | In scope as a correction: Paper 000 uses a chosen finite nerve/simplicial thickening and its 2-truncated cochain carrier, not a direct identification of $N(P)$ with $\mathsf{DK}(A_\bullet)$. |
| Evaluator gluing defect $\Delta_E$ | Out of scope for Paper 000; belongs to Paper 020 and the higher-degree $Q^2/H^2$ composition layer. |
| Higher-degree obstructions $Q^n$ | Core sections (§1.0–§1.10) define the degree-1 foundation. Section 2.0 develops finite higher-degree cochain extensions ($Q^k, H^k$) on declared finite simplicial complexes, while dynamic higher composition towers belong to companion papers. |
| Infinite-dimensional Banach duality | In scope as a boundary: finite LP duality gives a maximum; Banach/continuum regimes require separated quotients, suprema, and $\varepsilon$-witnesses. |
| Grammar cardinality / observer resolution | In scope as an observer bound; added below as a finite grammar resolution theorem. |
| Role non-impersonation / global coordination | Out of scope for Paper 000; belongs to GTLA. Paper 000 produces obstruction evidence, not authority or role-coordination guarantees. |

Thus Paper 000's narrow claim is:

```text
finite chosen carrier + cochain boundary + separated quotient + observer gauge
=> degree-1 quotient residual and closure-charge diagnostics.
```

Everything requiring transport pentagons, Kleisli authority, role
non-impersonation, continuum finite shadows, or composition-level gluing
cohomology is imported only by later tower papers.

### Falsifiability

A proposed application of this calculus fails if it cannot specify: a finite carrier; declared $d_0, d_1$ with $d_1 d_0 = 0$; a scalar observer gauge or separated quotient norm; and a replayable computation of $(\Phi_1, \Gamma_2, R_{cl})$. Furthermore, two implementations using the *same* declared carrier and gauge must return the *same* signature; any divergence falsifies an implementation or an undeclared assumption.

### Notation

| Symbol | Meaning |
| --- | --- |
| $P=(V,E)$ | finite directed evaluation carrier |
| $C^0, C^1, C^2$ | finite cochain spaces (degrees 0,1,2) |
| $d_0, d_1$ | declared coboundary maps, with $d_1 d_0 = 0$ |
| $Q^1$ | quotient residual space $C^1/\operatorname{im}(d_0)$ |
| $H^1$ | $\ker(\kappa^1)$ — closed residual (cohomology) |
| $\kappa^1$ | descended closure map $[h]\mapsto d_1 h$ |
| $\Phi_1$ | quotient residual mass $\inf_\alpha\lVert h+d_0\alpha\rVert_1$ |
| $\Gamma_2$ | closure-failure mass $\lVert d_1 h\rVert_1$ |
| $R_{cl}$ | closure ratio $\Gamma_2/\Phi_1$ |
| $\mathcal O$ | an observer quotient map on $Q^1$ |
| $\mathfrak O$ | a declared finite observer family |
| $K=(V,\Sigma)$ | finite abstract simplicial complex |
| $C_k(K), C^k(K)$ | finite chain and cochain spaces of degree $k$ |
| $\partial_k, \delta^k$ | simplicial boundary and coboundary operators |
| $Q^k, \kappa^k$ | degree-$k$ quotient residual space and descended closure map |
| $(\Phi_k,\Gamma_{k+1},R_{cl}^{(k)})$ | degree-$k$ obstruction signature and closure ratio |
| $d_0^*$ | discrete divergence adjoint operator |
| $\mathcal{M}_{\text{gauge}}$ | physical gauge orbit space $C^1/\operatorname{im}(d_0)$ |
| $\mathcal{A}_v, \mathcal{S}(\mathcal{H}_v)$ | local matrix algebra $M_{d_v}(\mathbb{C})$ and density state space |
| $[\omega] \in H^2(G; U(1))$ | quantum phase 2-cocycle obstruction to linear lifting |
| $\|\cdot\|_1$ | Schatten-1 (trace) norm $\operatorname{Tr}\lvert A\rvert$ on matrix algebras |
| $P_\rho^{\|\cdot\|_1}(L)$ | trace-norm oblique projection |
| $W$ | dual witness certificate matrix in $\partial\|\cdot\|_1(Q)$ |
| $\mathcal{E}$ | completely positive trace-preserving (CPTP) quantum channel |

The deposited $\Gamma_2$ in this table is raw closure, $\lVert d_1 h\rVert_1$. ANA-108 uses the same printed symbol for repaired closure, $\min_u\lVert d_1 x+a_2 u\rVert_1$. Zero repaired closure means an admitted second-stage repair cancels the next defect. It does not mean $d_1 x=0$. The two quantities are not renamed to one symbol. On $C^0=0$, $C^1=C^2=\mathbb Q$, $d_0=0$, $d_1=I$, $a_2=I$, and $x=1$, the first-stage residual is $1$, raw closure is $1$, and repaired closure is $0$. This paper's label for raw closure $1$ is ActiveClosureFailure. ANA-108's label for the same terms is CoherentResidual. `Aleph.ResidualDistance.gammaRepair_le_gammaRaw` is an integer-list comparison under its hypotheses. It is not an identification of the two closure diagnostics. The deposited PDF and TeX are unchanged.

---

### §0.2 — Standing Assumptions and Scope (Reader's Map)

This section consolidates, near the front, the hypotheses and scope boundaries that the rest of the paper develops in place. It introduces no new commitment: each assumption is established where cited, and the per-result status of every theorem is tabulated in the **Claim-Type Ledger** (§2.4), with the full boundary of non-claims in **Adversarial Boundary Adjudication** (§2.3) and `the Boundary fences in [paper_claim_ledger.md](paper_claim_ledger.md)`.

GTOC implementation role:
Paper 000 supplies the finite degree-1 obstruction window once a regime declares:
(C⁰,C¹,C²,d₀,d₁), d₁d₀=0, a quotient relation, and an observer gauge.

It implements:

* exact repair: [h]=0 in Q¹;
* closed survivor: [h]≠0 and d₁h=0;
* active closure failure: d₁h≠0;
* quotient mass: Φ₁;
* closure mass: Γ₂;
* closure ratio: R_cl when defined.

It does not implement:

* degree-shift invariance GTOC-2;
* per-defect multi-claim routing GTOC-6;
* DDA operation legality GTOC-4;
* lift-license policy GTOC-3;
* terminal-policy and human-promotion separation GTOC-5;
* Q/continuum admission.

GTLA implementation boundary:
Paper 000 can supply obstruction evidence to a GTLA packet. It does not supply ContractAuthority by itself.

For any bounded authority-bearing decision, the checked packet still requires:

* specification identity;
* detector/profile adequacy;
* replayable parser/realizer;
* terminal-policy checker;
* evidence ceiling;
* exact replay or typed refusal;
* IsAuth guard.
* an external authenticated human decision scoped to those checked receipts.

A zero quotient class is evidence for exactness inside the declared obstruction regime. It is not semantic truth or authority. Checked terminal routing remains non-authoritative, and any bounded authority promotion requires a separate authenticated human decision over the checked receipts.

Detector adequacy warning:
A replayable detector/profile is not automatically adequate for a claim. A collapsing detector can make every profile exact. Any authority-bearing GTLA use of this paper must supply a DetectorAdequacy certificate naming the protected distinctions, adversarial cases, and known blind spots for the declared claim scope.

**What this paper establishes in this finite setting (narrowest statement).** For a declared finite 2-truncated cochain carrier $C^0\xrightarrow{d_0}C^1\xrightarrow{d_1}C^2$ with $d_1 d_0 = 0$ and a separated, observer-selected quotient norm, an observed inconsistency $h\in C^1$ determines a quotient residual class $[h]\in Q^1=C^1/\operatorname{im}(d_0)$, a descended closure charge $\kappa^1([h])=d_1 h$, and a diagnostic signature $(\Phi_1,\Gamma_2,R_{cl})$: $\Phi_1$ measures distance from exact repair, $\Gamma_2$ measures non-closure, and $R_{cl}$ records closure charge per unit residual mass (defined for nonzero residual classes, $\Phi_1>0$). Additive $\ell^1$ aggregation and dual $\ell^\infty$ witnesses are valid only under declared finite observer assumptions, not universally.

**Public status sentence.** This paper's finite degree-1 core is EMBED-strength and Lean-backed. The compiled Lean files formalize the triangle replay, $\kappa^1$ well-definedness, the exact-sequence sector split, closure-ratio bound, observer passivity, finite observer-family order, and grammar cardinality bound. No derived-category, ISO, EQUIV, ADJOINT, higher-cohomology, Gromov-seminorm, or cup-product upgrade is claimed here.

**What this paper does not claim.** It does not select a universal norm, derive physics/quantum mechanics/authority, or extend to infinite-dimensional or multi-step composition regimes without the separately declared hypotheses. See §2.3 and the Boundary fences in [paper_claim_ledger.md](paper_claim_ledger.md) for the complete list.

**Primitive Difference and Evaluation Kernel Contract (pre-physical vocabulary).** In the CODA two-root architecture, "primitive difference" strictly designates Root W: the admitted irreflexive relation $K = (X, R, \operatorname{Irr}(R))$ with designated witness $d = (a, b, w : R(a, b))$, representing an unentailed admission boundary. In contrast, Paper A's cochain calculus operates strictly as Root P: the evaluation kernel and quotient defect $Q^1 = C^1 / \operatorname{im}(d_0)$ diagnosing local comparisons on declared carriers. Root P is an evaluation readout, not the admission origin. A symbol such as $D(x,y)=y-x$ or $d_0\alpha$ is admissible only after declaring: the carrier or site set being compared; the orientation/comparison maps; the codomain or edge stalk; the admissible repair class; the closure witness $d_1d_0=0$ when quotient closure is used; the observer gauge/norm that turns a residual into a number; and the terminal-policy boundary that checks any non-authoritative routing label. Root P and Root W are never conflated.

**Formal-core certification boundary.** The run_004 synthesis establishes the finite directed-graph corpus into a 2-truncated degree-1 cochain carrier at EMBED strength, with Lean-backed kernel lemmas for the listed finite results. It does not establish a derived-category equivalence, ISO/EQUIV/ADJOINT upgrade, universal norm, higher-cohomology tower, cup product, Gromov-seminorm structure, global transport coherence, or authority functor. Those are higher-layer obligations, not hidden assumptions of the finite core.

**Standing Assumptions for the core results.** Unless a result explicitly relaxes one, the degree-1 diagnostics are stated under:

| | Assumption | Established in |
| --- | --- | --- |
| A0 | The carrier is finite. | front matter; §0.1 falsifiability |
| A1 | A coefficient field/ring $R$ is declared. | §1.2 (simplicial route) |
| A2 | A 2-truncated cochain carrier $C^0\to C^1\to C^2$ is declared. | §1.2–§1.3 |
| A3 | $d_1 d_0 = 0$ holds — by construction in the simplicial route, or as a required certificate for an arbitrary declared carrier. | §1.3 |
| A4 | $Q^1$ is finite-dimensional or its quotient is separated. | §1.3 quotient-norm convention |
| A5 | The norm/gauge used for $\Phi_1$ is declared (observer gauge $J$). | §1.3 |
| A6 | $\Gamma_2$ uses the fixed $\ell^1$ norm on $C^2$ (the $(J\to1)$ operator-norm convention of Theorem E); the paper does not provide a selectable $C^2$ gauge family. | §1.3 |
| A7 | A minimizer $f^*$ is used only when attainment is proved; otherwise the object is the infimum. | §1.3; §1.6 |
| A8 | Observer maps are repair-compatible quotient maps of $Q^1$. | §1.7 |
| A9 | No authority follows from $\Phi_1$, $\Gamma_2$, or $R_{cl}$ alone. | front matter; §0.1 |

---

### 1.0 — Carrier-General Defect Systems

#### Definitions

The primitive scalar base model defines the local defect between two scalar observations as $D(x, y) := y - x$. In this paper, that formula is the scalar instance of **primitive difference**: a typed, oriented, edge-local comparison under declared carrier, comparison, repair, gauge, and terminal-policy boundaries. It is not a universal metaphysical primitive, not a metric until a gauge is declared, and not an authority signal.

The calculus generalizes beyond this scalar base to a wider class of carriers.

A generic evaluative network is modeled by a **Carrier-General Defect System**:

* A carrier space $K$ assigning local state spaces $\mathcal{F}(v)$
* Evaluative mapping comparisons $r_{b,a} : \mathcal{F}(b) \to \mathcal{F}(a)$
* An edge-local defect datum $\delta_e(s) \in D_e$
* A faithful local measurement gauge $j_e : D_e \to \mathbb{R}_{\ge 0}$

The primitive scalar baseline is recovered when the following restrictions are imposed:

1. **Antisymmetry:** $D(x,y) = -D(y,x)$
2. **Linearity:** $D(x,y) + D(y,z) = D(x,z)$
3. **Faithfulness:** $D(x,y) = 0 \iff x=y$
4. **Scalar measurement:** the measurement gauge is scalar-valued in $\mathbb{R}$.

> **Correction:** The theory is carrier-general at the level of defects, but **scalar-valued** at the level of measurement ($j_e : D_e \to \mathbb{R}_{\ge 0}$). Without the scalar evaluation metric, the magnitude quotient metric $\Phi_1$ is undefined.

> **Status:** CONDITIONAL GENERALIZATION. The exact-sequence formalism extends to any compatible carrier with edge-local defects and scalar-valued gauges. The scalar $\mathbb{R}$ model is the base example, not a proof that all physical or computational carriers reduce to scalar differences.
>
> **[PROVEN, CONDITIONAL] Proposition — Scalar Specialization of the Carrier-General Defect System.** Under the scalar specialization of the carrier-general system, we recover the primitive scalar defect system $D(x, y) = y - x$ as a special case.
>
> *Proof.* Let the stalks be $\mathcal F(v) = \mathbb R$ and comparison maps be the identity $r_{b,a} = \operatorname{id}_{\mathbb R}$. Then for any edge $e = (a \to b)$, the general edge defect formula:
> $$\delta_e(s) = r_{b,a}(s_b) - s_a$$
> specializes exactly to the scalar defect:
> $$\delta_e(s) = s_b - s_a = D(s_a, s_b).$$
> The properties of subtraction in $\mathbb R$ guarantee:
>
> 1. *Antisymmetry:* $D(x,y) = y - x = -(x - y) = -D(y,x)$.
> 2. *Linearity:* $D(x,y) + D(y,z) = (y-x) + (z-y) = z - x = D(x,z)$.
> 3. *Faithfulness:* $D(x,y) = 0 \iff y - x = 0 \iff x = y$.
> Thus, the scalar system is a valid instantiation of the carrier-general defect system. $\square$

---

### §1.1 — The Trace Instrumentation Bridge

Abstract categorical undecidability generating a discrete paradox (producing $\bot$) is disconnected from a continuous scalar defect. We do not claim a full "Ghost Functor" mapping abstract undecidability globally into metric coefficients. Instead, we establish a **Trace Instrumentation Bridge** mapping finitely accumulated partial evaluation histories into directed metric obstruction boundaries.

1. **Finite Trace Extraction:** Let $\tau$ be a finitely recorded trace of partial evaluation attempts defined by evaluation states $V$, traversed dependency edges $E$, and an **externally defined** cost signal scoring success/failure: $\omega_\tau(x \to y) = \text{cost}(\text{eval}(y) \text{ rel } \text{eval}(x))$. Note carefully that the functional cost scoring structure sits as an injected boundary explicit relation outside the generated derived geometry.
2. **Trace Instrumentation Map:** The map $\mathcal{L}_{\text{trace}}(\tau) = (P_\tau, \omega_\tau)$ constructs the graph representing what the evaluator attempted.
3. **[PROVEN, CONDITIONAL] Lemma (Positive Residual for a Non-Exact Finite Trace):** Given a finite observed trace $\tau$ containing a closed dependency loop whose edge costs cannot be exactly resolved ($\omega_\tau \notin \text{im}(d_0)$) in a finite/separated quotient with faithful norm, the induced obstruction carrier certifies an isolated positive defect $\Phi_1(P_\tau, \omega_\tau) > 0$.
4. **[INTERPRETIVE] Bridge (Trace Instrumentation):** Finite traces of partial self-evaluation can be encoded as directed obstruction carriers. The "Lawvere shadow" naming is an instrumentation analogy, not a derivation of metric obstruction from categorical undecidability.

The metric does not score "the truth value of a paradox". Rather, when a system generates an evaluative loop incapable of syntactic exact closure, evaluating the trace network measures the *structural trace inconsistency*.

> **Status:** PROVEN LEMMA & INSTRUMENTATION BRIDGE. The linear-algebra fact is provable; the trace instrumentation bridge is an interpretive model choice. Finite traces of partial self-evaluation can be encoded as directed obstruction carriers. When such traces record non-exact cyclic inconsistency, the quotient norm $\Phi_1$ captures the irreducible residual. Thus $\Phi_1$ measures the metric shadow of a recorded evaluation failure, not abstract undecidability itself.

---

### 1.2 — Evaluation Preorder Emergence

#### Forcing Chain

Observation is local. Not all pairs of states are directly comparable. Modeling observed comparability as a relation and closing under identity and composable paths gives:

```text
localization of observation
    → dependency relation 
    → reflexivity + transitivity 
    → Evaluation Preorder (after reflexive-transitive closure)
    → finite directed graph P = (V, E)
```

**Correction on Poset Strictness:**
These cyclic boundaries evaluate to positive residual $\Phi_1 > 0$ and represent stable irreducible residuals, rather than a contradiction of the graph grammar.

**[STANDARD; proved for self-containment] Proposition — Evaluation Preorder Construction.** Local directed comparability induces a reflexive-transitive evaluation preorder.

*Proof.* Let $V$ be the set of observation states, and let $R \subseteq V \times V$ be the relation of directly observed comparison. Define $R^*$ to be the reflexive-transitive closure of $R$.

1. *Reflexivity:* For every state $x \in V$, the closure operation ensures $(x, x) \in R^*$ by appending the identity relation. Hence, $x R^* x$.
2. *Transitivity:* Suppose $x R^* y$ and $y R^* z$. By definition of reflexive-transitive closure, there exist finite sequences of transitions $(x_0, x_1, \dots, x_k)$ and $(y_0, y_1, \dots, y_m)$ in $R  \cup \Delta_V$ such that $x_0 = x, x_k = y_0 = y,$ and $y_m = z$. Concatenating these sequences yields a finite sequence from $x$ to $z$, certifying that $x R^* z$.
Hence, $(V, R^*)$ is a preorder. $\square$

#### Simplicial Bridge

The preorder graph $P$ does not by itself equal a cochain complex, and its nerve
is not a Dold-Kan object. A finite preorder first supplies a simplicial set
$N(P)$ whose $n$-simplices are chains

```text
v0 <= v1 <= ... <= vn.
```

To obtain the cochain carrier used in this paper, one must declare the
finite route:

```text
P -> N(P) -> R[N(P)] -> normalized chains -> dual cochains -> 2-truncation
```

where $R$ is the declared coefficient ring or field. This paper uses only the
degree-$0,1,2$ truncation of that route:

```text
0-simplices = vertices V        (observation sites)
1-simplices = edges E            (pairwise comparisons)
2-simplices = triangles S₂(P)   (triple consistency tests)
n-simplices = Sₙ(P)             (n+1-fold consistency)
```

The selected 2-truncated simplicial carrier produces the cochain spaces of
§1.3:

```text
C⁰(P) := ℝ^V     (local state assignments)
C¹(P) := ℝ^E     (pairwise inconsistencies)
C²(P) := ℝ^{S₂}  (triple obstruction)
```

If a Dold-Kan comparison is later required, it applies to the degree-reversed
chain complex

```text
A₂ := C⁰,   A₁ := C¹,   A₀ := C²
∂₂ := d₀,   ∂₁ := d₁,
```

not directly to the simplicial set $N(P)$. The resulting simplicial
$R$-module $\mathsf{DK}(A_\bullet)$ represents the declared homological
2-truncation, not the original nerve itself.

> **Status:** MODEL-DERIVED WITH TRUNCATION BOUNDARY. Local directed observation gives a relation. Passing to its reflexive-transitive closure gives a preorder; choosing a nerve/simplicial thickening and then a finite 2-truncated cochain carrier gives the cochain domains. Without that closure, thickening, coefficient, and truncation choice, a directed graph alone does not canonically supply all higher cochains.

---

### 1.3 — Cohomological Split

#### Coboundary Operator

The graph P = (V, E) induces the degree-0 coboundary:

$$
d_0 : C^0(P) \to C^1(P)
(d_0f)_e = f(b) - f(a)     \text{ for } e = (a \to b)
$$

Here $\delta\in C^1$ is the declared observed Primitive Difference datum, while $d_0:C^0\to C^1$ generates admissible exact repairs or local reference changes.

State explicitly:

$$
\delta\sim_{\mathrm{ZeroRel}}\delta' \iff \delta-\delta'\in\operatorname{im}(d_0),
$$

and

$$
\operatorname{Zero}(\delta) \iff \delta\in\operatorname{im}(d_0).
$$

The quotient is then:

$$
Q^1=C^1/{\sim_{\mathrm{ZeroRel}}}.
$$

When 2-simplices S₂(P) are defined, the degree-1 coboundary:

$$
d₁ : C¹(P) → C²(P)
$$

satisfies the structural law:

$$
d₁ ∘ d₀ = 0
$$

In the simplicial cochain construction this is not an extra assumption — it follows from the simplicial identities ($\partial^2 = 0$) together with the antisymmetry of $D$. For an arbitrary declared carrier with hand-chosen $(d_0, d_1)$, $d_1 d_0 = 0$ is not automatic: it is then a required certificate that must be verified.

#### Quotient Magnitude (The "Optimization" Reframe)

Given an observed inconsistency signal δ ∈ C¹(P), we define Gauge Equivalence: two fields are equivalent $[\delta] = [\delta']$ if they differ only by a trivial internal reference shift $\delta - \delta' \in \text{im}(d_0)$.

The magnitude of this class is the distance to the exact subspace. In Banach spaces, the norm of a quotient class is the infimum distance:

$$
Φ₁ := ||[\delta]||_{C^1/\text{im}(d_0)} = inf_{f∈C⁰} ||δ - d₀f||_J
h₁ := δ - d₀f*
$$

**Interpretation:**
There is no extra variational principle beyond the quotient norm. However, $\Phi_1$ is not primitive: it is induced by the prior choice of observer gauge $J$. In finite-dimensional settings, or whenever the exact subspace is closed and the infimum is attained, one may write a minimizer $f^*$ and residual $h_1=\delta-d_0f^*$. In general Banach settings the correct object is the infimum unless attainment has been proved.
The components map as:

```text
d₀f*  = removable inconsistency (gauge / exact component)
h₁    = irreducible inconsistency (obstruction / residual)
Φ₁    = ||h₁||₁ = total irreducible obstruction
```

#### Residual Quotient Obstruction (Non-closed Algebra)

The always-defined algebraic object mathematically modeling the irreducible residual is the Residual Quotient space:

```text
Q¹(P) := C¹(P) / im(d₀)
```

The closure map descends to the quotient:

```text
κ¹ : Q¹(P) → C²(P)
κ¹([h]) := d₁h
```

This map is well-defined because if $h' = h + d_0 \alpha$, then $d_1 h' = d_1 h + d_1 d_0 \alpha = d_1 h$. Therefore, the condition $d_1 h_1 \ne 0$ is not a failure of the quotient mechanism itself. It measures the **closure charge** ($d_1 h$) of the residual class.

##### The Core Sector Split

Inside the total state evaluation $Q^1(P)$, the structure partitions into two sectors:

```text
closed sector (cohomology):
ZQ¹(P) := ker(κ¹) = H¹(P)

open sector (non-closed residual / closure-charge image):
im(κ¹) = d₁(C¹(P)) =: Curv¹(P) ⊂ C²(P)
```

Here `Curv¹(P)` is an interpretive label for the closure-charge image $\operatorname{im}(d_1)$; the name records an analogy with curvature and does not assert a differential-geometric connection or curvature object.

This implies that, instead of a single scale, each residual class carries three associated diagnostics:

```text
quotient mass:      Φ₁([h]) = inf_{α} ||h + d₀α||₁
closure charge:     Ω₂([h]) = d₁h
closure mass:       Γ₂([h]) = ||d₁h||₁
```

##### The Exact Sequence

The relation between closed and non-closed residuals is recorded by the exact sequence:

```text
0 → H¹(P) → Q¹(P) --κ¹--> im(d₁) → 0
```

Where:

* $Q^1(P)$ contains all irreducible residuals modulo local potential repair.
* $H^1(P)$ contains the globally closed residuals.
* $\text{im}(d_1)$ records the non-closure (closure-charge) defects.

**Interpretation Constraints:**
Every $h_1$ defines a **quotient obstruction class** $[h_1]$. The closed configurations ($[h_1] \in \ker(\kappa^1)$) are the **cohomology classes**; any non-closed $[h_1]$ has nonzero closure charge $\kappa^1([h_1]) = d_1 h_1$. The sequence is an extension, not a canonical direct sum: a splitting $Q^1(P) \cong H^1(P) \oplus \text{im}(d_1)$ requires a chosen section map and is not canonical.

Degree-1 GTOC diagnostic class:
For a declared finite window $C^0\xrightarrow{d_0}C^1\xrightarrow{d_1}C^2$ with $d_1d_0=0$, quotient $Q^1$, and observer gauge:

* $[h]=0$: ExactClass.
* $[h]\ne0$ and $\Gamma_2([h])=0$: ClosedResidual.
* $\Gamma_2([h])>0$: ActiveClosureFailure.
* Missing or ill-typed carrier, gauge, quotient, closure test, or $d_1d_0$ witness: NoRule.

These are mathematical diagnostic classes. They do not imply authority.

Checked terminal routing:
A separate policy checker consumes the diagnostic class plus operation, witness,
budget, stabilization/repair, and policy receipts. Only that checked boundary
may produce a `GtocTerminal` such as `ExactRepair`,
`StabilizedSurvivor`, `OpenObstruction`, `OracleNeeded`, `Refused`, or
`Invalid`.
`ExactClass` is not itself `ExactRepair`, and `ClosedResidual` cannot
produce `StabilizedSurvivor` without an independently checked stabilization
receipt. No diagnostic or terminal route constructs authority.

A nonzero closed residual is not automatically stabilized. Stabilization additionally requires evidence that no admissible repair remains, or that the observer supplies no witness capable of supporting a lift request for that anomaly.

#### The Two-Axis Obstruction Signature (Φ₁ and Γ₂)

Instead of collapsing all residual diagnostics into a single $\Phi_1$, we treat the pair $(\Phi_1, \Gamma_2)$ as a **two-axis obstruction signature**.

##### Additional Definitions

```text
Φ₁([h]) := inf_α ||h + d₀α||₁      (irreducible quotient mass)
Γ₂([h]) := ||d₁h||₁                  (closure-failure mass)
Ω₂([h]) := d₁h                       (signed closure charge)
```

These two metrics separate the closed-obstruction regime from the non-closure regime.

**Quotient-norm convention.** Whenever this paper treats $\Phi_1([h])=0$ as equivalent to $[h]=0$, the cochain complex is finite-dimensional, $\operatorname{im}(d_0)$ is closed, or the quotient has been separated by replacing $\operatorname{im}(d_0)$ with its closure. In a non-separated Banach quotient, $\Phi_1([h])=0$ means $h$ lies in the closure of exact repairs, not necessarily that $[h]$ is literally zero in the algebraic quotient. Infimum attainment is likewise asserted only in finite dimensions or under declared closedness/proximinality conditions.

##### Closure Efficiency of a Lift

For any dynamic discrete lift step $P \to P'$ structurally modifying the evaluation network, we evaluate the resulting defect differences:
$E_\Phi := \Phi_1(\text{before}) - \Phi_1(\text{after})$
$E_\Gamma := \Gamma_2(\text{before}) - \Gamma_2(\text{after})$

Those quantities are not automatically comparable. A GTOC/GTLA-compliant version must either restrict to same-carrier operations (fixed carrier, observer, gauge, $d_0/d_1$, and licensed DDA operation) or require a licensed transport:
$$
\chi: C^\bullet(P) \to C^\bullet(P')
$$
with cochain compatibility, gauge-comparison bounds, quotient compatibility, closure compatibility, declared loss ledger, and replay witness. Without that transport certificate, the result is `LiftLicenseNeeded` or `NoRule`, not a numeric repair comparison.

Valid geometric repairs inside a same-carrier framework functionally classify safely according to this signature profile:

* **Quotient repair:** $E_\Phi > 0$, $E_\Gamma \approx 0$
* **Closure repair:** $E_\Gamma > 0$, $E_\Phi$ stable
* **True structural repair:** $E_\Phi > 0$ and $E_\Gamma > 0$
* **Bad lift:** $E_\Phi < 0$ or $\Gamma_2$ actively increases.

> **[PROVEN, CONDITIONAL] Theorem E — ΦΓ Obstruction Signature Bounds**
> For every isolated residual quotient class $[h] \in Q^1(P)$, the signature $\text{Sig}([h]) := (\Phi_1([h]), \Gamma_2([h]))$ satisfies:
>
> 1. $\Phi_1([h]) \ge 0$ and $\Gamma_2([h]) \ge 0$.
> 2. Under the finite/separated quotient convention, $\Phi_1([h]) = 0 \iff [h] = 0$ in $Q^1(P)$.
> 3. $\Gamma_2([h]) = 0 \iff [h] \in H^1(P)$ (the closed residual classes).
> 4. $\Gamma_2([h]) \le \|d_1\|_{J\to1} \Phi_1([h])$.
> 5. **No valid universal positive lower bound** $\Gamma_2 \ge c \cdot \Phi_1$ exists on all $Q^1(P)$ whenever $H^1(P) \ne 0$.
> 6. Restricted to the quotient $Q^1(P)/H^1(P)$ (modding out the closed sector), $\Gamma_2$ is norm-equivalent to the quotient distance to $H^1(P)$.
>
> *Proof.* We verify each point of the signature bound:
>
> 1. By definition, $\Phi_1([h])$ is the infimum of non-negative norms, and $\Gamma_2([h])$ is the sum of non-negative norms. Hence, $\Phi_1([h]) \ge 0$ and $\Gamma_2([h]) \ge 0$.
> 2. In finite dimensions, or whenever $\operatorname{im}(d_0)$ is closed, the quotient space $Q^1(P)=C^1(P)/\operatorname{im}(d_0)$ is separated and its quotient norm is faithful. Hence $\|[h]\|_{Q^1}=0 \iff [h]=0$. Since $\Phi_1([h])=\|[h]\|_{Q^1}$, the claim holds. If the image is not closed, the same statement holds only after passing to the separated quotient $C^1(P)/\overline{\operatorname{im}(d_0)}$.
> 3. By definition, $\Gamma_2([h]) = \|d_1 h\|_1 = 0 \iff d_1 h = 0 \iff h \in \ker(d_1)$. Under the quotient projection, this holds if and only if $[h] \in \ker(\kappa^1) = H^1(P)$.
> 4. Since $d_1 d_0 = 0$, we have $d_1(h + d_0 \alpha) = d_1 h$ for all $\alpha \in C^0(P)$. Applying the operator norm definition:
>    $$\Gamma_2([h]) = \|d_1(h + d_0 \alpha)\|_1 \le \|d_1\|_{J\to1} \|h + d_0 \alpha\|_J.$$
>    Taking the infimum over all $\alpha \in C^0(P)$ on the right-hand side yields the bound $\Gamma_2([h]) \le \|d_1\|_{J\to1} \Phi_1([h])$.
> 5. If $H^1(P) \ne 0$, we can choose a non-zero cohomology class $[h] \in H^1(P)$. Then $\Phi_1([h]) > 0$ but $\Gamma_2([h]) = 0$, so no positive lower bound $c > 0$ can satisfy $\Gamma_2 \ge c \Phi_1$ globally on $Q^1(P)$.
> 6. On the quotient space $Q^1(P)/H^1(P)$, the descent map $\kappa^1([h]) = d_1 h$ is injective. In finite dimensions, any injective linear map between normed spaces has a bounded below inverse on its image. Thus, the norm $\|\kappa^1([h])\|_1 = \Gamma_2([h])$ is equivalent to the quotient norm on $Q^1(P)/H^1(P)$, which measures the distance of the class to the closed subspace $H^1(P)$. $\square$

The signature separates two failure modes that tracking $\Phi_1$ alone conflates: closed irreducible obstruction ($\Phi_1 > 0, \Gamma_2 = 0$) and non-closed obstruction ($\Phi_1 > 0, \Gamma_2 > 0$).

##### Closure Ratio Invariant

Because $\Gamma_2 \le \|d_1\|_{1 \to 1} \Phi_1$, the obstruction character can be summarized by a bounded gauge-relative ratio.

For any nonzero residual quotient class $[h] \in Q^1(P)$ (where $\Phi_1 > 0$), define the *Closure Ratio*:
$$
R_{cl}([h]) := \Gamma_2([h]) / \Phi_1([h]) = \|d_1 h\|_1 / \inf_\alpha \|h + d_0 \alpha\|_1
$$

> **[PROVEN, CONDITIONAL] Corollary — Closure Ratio Bound** (of Theorem E)
> $0 \le R_{cl}([h]) \le \|d_1\|_{J\to1}$
>
> *Proof.* By definition, $R_{cl}([h]) = \Gamma_2([h]) / \Phi_1([h])$. Since $[h] \neq 0$ is a non-zero class in the finite/separated quotient $Q^1(P)$, its quotient norm is strictly positive: $\Phi_1([h]) > 0$.
> Because $\Gamma_2([h]) \ge 0$, we have $R_{cl}([h]) \ge 0$.
> From Theorem E, we have the inequality $\Gamma_2([h]) \le \|d_1\|_{J\to1} \Phi_1([h])$. Dividing both sides by the positive scalar $\Phi_1([h])$ yields the upper bound:
> $$R_{cl}([h]) \le \|d_1\|_{J\to1}.$$
> This establishes the claim. $\square$

This isolates the obstruction character:

* **$R_{cl} = 0$:** closed obstruction class ($[h] \in H^1(P)$).
* **$0 < R_{cl} \ll 1$:** dominated by quotient residual mass, with minor closure charge.
* **$R_{cl} \approx \|d_1\|$:** strongly non-closed: the residual is dominated by closure charge ($d_1$-charge).

Identify $r_{cl}$ as the normalized dimensionless diagnostic under compatible norm conventions:
$$r_{cl}([h]) := R_{cl}([h]) / \|d_1\|_{J\to1},$$
which is defined only when $\|d_1\|_{J\to1} > 0$. If $d_1 = 0$ then $\Gamma_2 = 0$ for every class and $\|d_1\|_{J\to1} = 0$, so $R_{cl} = 0$ while the normalized ratio $r_{cl}$ is degenerate ($0/0$); in that case all residuals are closed and the normalized closure-ratio diagnostic does not apply.

##### $R_{cl}$-Guarded Repair Policy

> **Framework, not foundational axiom.** The descent rules below are an engineering/framework layer built on the diagnostics, not part of the primitive axiomatics. They are useful as a repair policy; nothing in §1.0–§1.2 or the degree-1 diagnostics depends on them.

Define **$R_{cl}$-guarded repair policy** as the rule that obstruction descent must not trade global repair for uncontrolled closure rupture.

**Transition Principle**
Given a state $X := (P, \omega, [h])$ with invariants:
$\Phi := \Phi_1([h])$
$\Gamma := \Gamma_2([h])$
$R := R_{cl}([h]) = \frac{\Gamma}{\Phi}$

For $\Phi > 0$, a candidate transition $T : X \to X'$ is admissible only if it satisfies:
$\Phi' < \Phi$ \quad AND \quad $R' \le R_{\text{max}}$
where $0 \le R_{\text{max}} \le \|d_1\|_{(1\to1)}$.
So the primary transition criterion minimizes $\Phi_1$ subject to bounded $R_{cl}$.

**Stronger Rule: Monotone Closure-Ratio Descent**
Accept $T$ iff: $\Phi' < \Phi$ and $R' \le R$. This prevents repairs that reduce total obstruction while making the remaining obstruction more closure-broken.

**Lexicographic $\Phi\Gamma R$ transition ordering**
Use this hierarchy:

1. Prefer $\Phi$ descent.
2. Reject $\Phi$ descent if $R_{cl}$ exceeds bound.
3. If $\Phi$ is unchanged, prefer $\Gamma$ descent.
4. When $\Phi$ and $\Gamma$ are unchanged, Paper 000 supplies no further ordering. A separately declared tie-break observer may be imported under its own evidence and transport contract.

Formally, accept $T$ iff:
A. $\Phi' < \Phi$ and $R' \le R_{\text{max}}$
OR B. $\Phi' = \Phi$ and $\Gamma' < \Gamma$

**Adaptive Damage Budget**
Allow some closure-ratio increase only if quotient repair is large enough:
$R' \le R + \lambda \frac{\Phi - \Phi'}{\Phi}$ \quad ($\lambda \ge 0$)
Equivalent interpretation: closure-ratio damage must be paid for by quotient descent.

### Transition Types Classification

* **stable repair:** $\Phi$ decreases, $R$ decreases
* **quotient-only repair:** $\Phi$ decreases, $R$ stable
* **dangerous repair:** $\Phi$ decreases, $R$ increases
* **closure repair:** $\Phi$ stable, $\Gamma$ decreases
* **bad transition:** $\Phi$ increases

> **[PROVEN, CONDITIONAL] Theorem — $R_{cl}$ Guarded Descent**
> Let $\{X_t\}_{t \ge 0}$ be an accepted transition sequence — finite or infinite — with initial bound $R_0 \le R_{\text{max}}$ and satisfying for each step $t \ge 0$:
> $\Phi_{t+1} < \Phi_t$ and $R_{t+1} \le R_{\text{max}}$.
> Then:
>
> 1. $\Phi_t$ is strictly decreasing along the sequence.
> 2. $\Gamma_t \le R_{\text{max}} \Phi_t$ for every $t \ge 0$.
> 3. **(Infinite case only)** If the sequence is infinite and $\Phi_t \to 0$, then $\Gamma_t \to 0$.
> 4. Consequently, no infinite accepted run can drive quotient obstruction to zero while leaving closure rupture bounded below by some $\epsilon > 0$.
>
> *Proof.*
>
> 1. The acceptance rule requires $\Phi_{t+1} < \Phi_t$ for each step $t \ge 0$, so $\Phi_t$ is strictly decreasing along the sequence.
> 2. By definition of the closure ratio, $\Gamma_t = R_t \Phi_t$. With $R_0 \le R_{\text{max}}$ given initially and $R_{t+1} \le R_{\text{max}}$ guaranteed at each accepted transition, $R_t \le R_{\text{max}}$ holds for all $t \ge 0$, yielding $\Gamma_t \le R_{\text{max}} \Phi_t$ for all $t \ge 0$.
> 3. The limit statement requires infinitely many terms. If the sequence is infinite and $\Phi_t \to 0$, then $0 \le \Gamma_t \le R_{\text{max}} \Phi_t$ forces $\Gamma_t \to 0$ by the squeeze theorem. (A finite sequence has no nontrivial limit; for it, only the per-step bound in (2) applies.)
> 4. If an infinite accepted run had $\Phi_t \to 0$ but $\Gamma_t \ge \epsilon > 0$ for infinitely many $t$, it would contradict the squeeze limit in (3). Hence no such run exists. $\square$

**Why it matters:**
Without $R_{cl}$ control, a system can fake repair: $\Phi$ decreases but $\Gamma$ explodes. That means the system reduced quotient mass by converting it into closure-breaking inconsistency. With $R_{cl}$ control, repair must reduce obstruction without creating a worse type of obstruction.

**Status:** DERIVED. The closure ratio $R_{cl}$ supplies a dynamical guardrail on obstruction descent. A valid repair flow minimizes quotient obstruction $\Phi_1$ while maintaining bounded closure ratio. This prevents a transition from appearing successful solely because it lowers total residual mass while converting the remaining residual into a highly non-closed residual. Under $R_{cl}$-guarded descent, $\Gamma_2$ remains bounded by $R_{\text{max}} \Phi_1$, so any convergent repair sequence driving $\Phi_1$ to zero necessarily drives closure failure to zero as well. Thus $R_{cl}$ turns the $\Phi\Gamma$ signature from a static diagnostic into a stability law for obstruction dynamics.

---

### 1.4 — Disjoint Observer Consistency Proof (Resolving L1)

Prior versions assumed `v(k) = Sum |k_e|` as a baseline axiom. We transition to **Conditional Rigidity** by deriving the aggregation rule structurally without hiding additivity inside Refinement Consistency laws.

If a diagnostic $J$ assesses continuous defect values over disconnected sub-domains, we may impose independence constraints. Replica Extensivity alone does not uniquely determine $\ell^1$ aggregation.
Aczél-type representation theorems reduce admissible continuous associative aggregation laws, under their standard regularity and monotonicity hypotheses, to the form
$$ J_E(x)=g^{-1}\left(\sum_e g(j_e(x_e))\right). $$
Replica Extensivity plus these standard hypotheses (continuity, strict monotonicity, associativity, identity normalization, and validity over arbitrary finite disjoint unions) requires $g$ to be linear, hence additive at the scalar level.
**However, $\ell^1$ aggregation over edges follows only when combined with edge decomposability**, which excludes cross-edge coupling and lifts scalar additivity to coordinatewise summation:
$$ J_E(x)=\sum_e j_e(x_e). $$
Thus $\ell^1$ is uniquely determined **conditionally** under Replica Extensivity, decomposability, symmetry, and gauge structure.

#### The Observer Triple

An observer is not solely a scalar functional. It is a triple capturing evaluation constraints:
$\mathcal{O} := (\mathcal{A}, \mathcal{M}, \mathcal{J})$
where:

* $\mathcal{A}$ = aggregation law mapping multisets of local defect magnitudes to $\mathbb{R}_{\ge 0}$.
* $\mathcal{M} = \{M_e \subset \text{End}(D_e)\}_e$ = admissible transformation monoid family restricting allowable gauge actions.
* $\mathcal{J} = \{j_e : D_e \to \mathbb{R}_{\ge 0}\}_e$ = compatible local gauge family obeying $M_e$.

The total observation is defined as $\text{Obs}_{\mathcal{O}}(\delta) := \mathcal{A}( \{j_e(\delta_e)\}_e )$.

An observer is **Replica-Extensive (RE)** if and only if $\text{Obs}_{\mathcal{O}}(\delta \sqcup \dots \sqcup \delta) = N \text{Obs}_{\mathcal{O}}(\delta)$.

> **[PROVEN, CONDITIONAL] Theorem 003-A — Conditional $\ell^1$ Aggregation from Arbitrary Disjoint-Component Additivity**
> RE selects $\ell^1$ only under explicit structural assumptions. Specifically, if the aggregation functional satisfies:
>
> 1. **Edge decomposability** (dependence only on local stalk magnitudes).
> 2. **Permutation invariance** (label independence).
> 3. **Positive homogeneity** and **convexity** (gauge structure).
> 4. **Additivity over disjoint replicas** (the RE boundary).
> 5. **Aggregator Nondegeneracy / Faithfulness**: $A_{\{e\}}(1) > 0$ (excluding the trivial zero functional $\mathcal{A} \equiv 0$).
>
> Then $\mathcal{A}(\{a_e\}) = c \sum_e a_e, c > 0$; unweighted $\sum_e a_e$ only after singleton normalization ($c = 1$). Uniform scalar $\ell^1$ is therefore obtained only under conditional RE aggregation, maximal scalar symmetry $M_e = \text{End}_b(\mathbb{R})$, scalar stalks, aggregator faithfulness, and edge normalization. Without decomposability, homogeneity, convexity, and nondegeneracy bounds, generic RE constraints permit non-linear Orlicz or $\ell^p$-like aggregators to survive.
>
> *Proof.* Let $E$ be the set of edges. Since $E$ is finite, we partition it as a disjoint union of singletons: $E = \bigsqcup_{e \in E} \{e\}$.
>
> 1. By edge decomposability and disjoint additivity, the aggregation functional $\mathcal{A}$ over $E$ can be decomposed as a sum over singletons:
>    $$\mathcal{A}(\{a_e\}_{e \in E}) = \sum_{e \in E} A_{\{e\}}(a_e).$$
> 2. By positive homogeneity on each singleton $\{e\}$, we have $A_{\{e\}}(a_e) = a_e A_{\{e\}}(1)$.
> 3. Define the edge-specific weight $c_e := A_{\{e\}}(1)$. Under aggregator faithfulness $A_{\{e\}}(1) > 0$, we have $c_e > 0$ (whereas the unfaithful zero aggregator $\mathcal{A} \equiv 0$ satisfies axioms 1–4 with $c = 0$), giving the positive weighted sum:
>    $$\mathcal{A}(\{a_e\}) = \sum_{e \in E} c_e a_e.$$
> 4. Under permutation invariance (label independence), the weight $c_e$ must be constant across all edges: $c_e = c > 0$ for all $e$. Under singleton normalization, we set $c = 1$, yielding:
>    $$\mathcal{A}(\{a_e\}) = \sum_{e \in E} a_e.$$
> This selects the unweighted $\ell^1$ sum. $\square$
> **Companion dependency.** The $\ell^1$-selection result above is developed and generalized in companion papers: Paper 002 (Theorem 4.2, $M$-compatible Banach coboundaries) and Paper 004 (Theorem 1, coordinate-wise additivity selecting $\ell^1$). Those papers are load-bearing for the general aggregation claim; §1.4 states the finite scalar case.

#### Observer Class Taxonomy (The Mathematical Boundaries of RE)

Replica Extensivity encodes an **operational stance**: independent defects count independently. Classifying which observer geometries satisfy it isolates where global $\ell^1$ comes from. An observer is not just a scalar functional. It is a structured triple $\mathcal{O}=(\mathcal{A},\mathcal{M},\mathcal{J})$: an aggregation law $\mathcal{A}$, an admissible transformation monoid family $\mathcal{M}$, and a compatible local gauge family $\mathcal{J}$. The aggregation law determines whether the observer is replica-extensive; the monoid determines which local gauges survive; and the gauge family supplies the edge-level measurement. Scalar $\ell^1$ appears only for the replica-extensive, maximal-symmetry, scalar-stalk observer. Other observers are lawful but belong to different obstruction geometries.

| Observer Class | Disjoint Aggregation Math Limit ($\mathcal{A}$) | Satisfies Replica Extensivity? |
| --- | --- | --- |
| **$\mathcal{O}_{\text{RE}}$ (Additive)** | $\mathcal{A} = \text{sum}$ | **YES** |
| **$\mathcal{O}_{\text{max}}$ (Bottleneck)** | $\mathcal{A} = \max$ | **NO** |
| **$\mathcal{O}_{\text{avg}}$ (Density)** | $\mathcal{A} = \text{mean}$ | **NO** |
| **$\mathcal{O}_{\text{sat}}$ (Saturating)** | $\mathcal{A} = \text{capped sum}$ | **NO** |
| **$\mathcal{O}_{\text{corr}}$ (Correlated)** | $\mathcal{A}$ includes cross terms | **NO** |
| **Sub-Additive $\ell^p$ ($\mathcal{O}_{\text{mixed}}, p > 1$)** | Compressive scaling | **NO** |

> **[PROVEN forward; PROVEN, CONDITIONAL converse + component-independence axiom (Aczél 1966 §5.1.1)] Theorem F — Disjoint Additivity Characterization**
> Let $J$ be continuous, positively homogeneous, monotone, decomposable over independent components, and defined on all finite disjoint unions. If $J$ is additive over arbitrary disjoint unions, then Replica Extensivity holds. Conversely, under the Component-Independence Axiom, Range Richness of evaluation systems, and Aczél's general associativity theorem (1966, §5.1.1), Replica Extensivity for identical replicas implies arbitrary disjoint additivity.
>
> **Axiom (Component Independence for Disjoint Systems — S5 / PL-000-2):**  
> Let $\mathcal{S}$ be the class of finite evaluation systems. There exists a continuous, strictly increasing binary operation $\oplus: \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ such that for any two disjoint systems $S_1, S_2 \in \mathcal{S}$:
> $$J(S_1 \sqcup S_2) = J(S_1) \oplus J(S_2).$$
> Furthermore, disjoint system union is associative: $(S_1 \sqcup S_2) \sqcup S_3 \cong S_1 \sqcup (S_2 \sqcup S_3)$, implying $(u \oplus v) \oplus w = u \oplus (v \oplus w)$ for all $u, v, w \in \mathbb{R}_{\ge 0}$.
>
> **Hypothesis (Range Richness):**  
> The set of attained evaluation values $\operatorname{Ran}(J) = \{J(S) \mid S \in \mathcal{S}\}$ is dense in $\mathbb{R}_{\ge 0}$ (guaranteed under scalar defect scaling $c \cdot S$).
>
> *Proof.*
>
> 1. ($\implies$) Assume $J$ is additive over arbitrary disjoint unions. If we replicate a system $S$ identical to itself $N$ times to form $S^{\sqcup N} = \bigsqcup_{i=1}^N S$, disjoint additivity requires:
>    $$J(S^{\sqcup N}) = \sum_{i=1}^N J(S) = N J(S).$$
>    This is exactly the condition for Replica Extensivity.
> 2. ($\impliedby$) Assume Replica Extensivity holds for identical replicas, $J(S^{\sqcup N}) = N J(S)$, and assume the Component-Independence Axiom and Range Richness.
>    * By the classical theorem of János Aczél (*Lectures on Functional Equations and Their Applications*, Academic Press, 1966, §5.1.1, "The General Associativity Equation on Real Intervals", pages 236–243, Theorems 1 and 2), any continuous, strictly monotonic, associative binary operation $\oplus$ on real intervals admits a representation:
>      $$u \oplus v = g^{-1}(g(u) + g(v))$$
>      for some continuous, strictly increasing function $g: \mathbb{R}_{\ge 0} \to \mathbb{R}$ with $g(0) = 0$, unique up to a non-zero multiplicative scaling $u \mapsto a u$.
>    * For $N$ identical replicas $S^{\sqcup N}$, repeated application of $\oplus$ yields:
>      $$J(S^{\sqcup N}) = g^{-1}(N \cdot g(J(S))).$$
>    * By Replica Extensivity, $J(S^{\sqcup N}) = N J(S)$. Setting $x = J(S)$ yields $g^{-1}(N \cdot g(x)) = N x$, which implies the Cauchy power scaling $g(N x) = N g(x)$ for all $N \in \mathbb{N}$ on the attained set $x \in \operatorname{Ran}(J)$.
>    * By Range Richness, $\operatorname{Ran}(J)$ is dense in $\mathbb{R}_{\ge 0}$. Extending by standard rational homogeneity $g(q x) = q g(x)$ for $q \in \mathbb{Q}_{>0}$ and continuity of $g$ yields $g(c x) = c g(x)$ for all real $c \ge 0$ and all $x \in \mathbb{R}_{\ge 0}$.
>    * This forces $g(x) = c_0 x$ for some positive constant $c_0 > 0$.
>    * Inverting $g$ reveals the operation $\oplus$:
>      $$u \oplus v = \frac{1}{c_0}(c_0 u + c_0 v) = u + v.$$
>    * Therefore, $J(S_1 \sqcup S_2) = J(S_1) + J(S_2)$ holds for all heterogeneous disjoint systems $S_1, S_2 \in \mathcal{S}$. $\square$
>
> *Epistemic Disposition of S5 (PL-000-2):* The converse of Theorem F was historically registered as open obligation S5. By isolating the precise external literature dependency (Aczél 1966 §5.1.1) and formulating the Component-Independence Axiom and Range Richness hypothesis explicitly, S5 is rigorously discharged as conditional on these isolated assumptions.

Replica Extensivity characterizes the observers that scale linearly under independent replication.

#### Pragmatic Operational Classification

Replica Extensivity governs measurement frameworks that require accumulative burden accounting. It fits systems enforcing:

* **Total Resource/Energy Loads** (e.g., aggregate fuel accounting, distributed compute burn)
* **Discrete Error Budgeting Limits** (e.g., decoupled constraint violations, software failure logs)
* **Defect Manufacturing Isolation** (ten broken units carry 10× the burden of one defect)

Conversely, other operational and statistical regimes do not satisfy RE:

* **Critical Risk Bounds** measure worst-case bottleneck saturation, ignoring multiple minor faults ($\ell^\infty$/max-norms).
* **Signal Processing / RMS** uses energy-density profiles that attenuate sparse measurements ($\ell^2$).
* **Wave Interference Formulations** depend on coupled relative phase angles (nonlocal geometry).
* **Probabilistic Inference** measures against statistical density geometries rather than scalar magnitude sums (e.g., KL divergence / variational structures).

Non-additive geometries violate Replica Extensivity by compressing, capping, normalizing, or correlating independent configurations instead of summing them.

> **Status:** CONDITIONAL. Additive aggregation is not a universal generic structure. It is selected for observers that require independent defects to compose by disjoint addition. Under that observer choice, and under compatible local gauges, the global edge aggregation is $\ell^1$ over edges. Highly interacting, bottleneck, normalized, or statistical observer regimes are outside this conclusion.

---

### 1.5 — M-Compatible Obstruction Theory Classification

The measured magnitude is not universal; it is selected by the admissible transformation monoid $M_e \subseteq \operatorname{End}_b(V_e)$ acting on each edge stalk $V_e = F(a_e)$. A local gauge $j_e : V_e \to \mathbb{R}_{\ge 0}$ is **$M$-compatible** iff it is faithful, absolutely homogeneous, subadditive, and contractive under $M_e$:
$$j_e(Tx) \le \|T\|\, j_e(x)\quad (\forall\, T \in M_e), \qquad j_e(x) = 0 \iff x = 0 .$$
The global diagnostic is the edge sum $J_M(\delta) = \sum_e j_e(\delta_e)$. The classification is **antitone**: a larger $M_e$ admits fewer gauges; the maximal monoid $\operatorname{End}_b(V_e)$ forces $j_e = c_e\|\cdot\|$ (hence weighted $\ell^1$), while the trivial monoid $\{I\}$ admits any faithful gauge. This is a framework/classification layer, not a foundational axiom of the degree-1 calculus.

> **Canonical home: Paper 002.** The full $M$-compatible gauge classification is proven, in greater (Banach-presheaf) generality, in **Paper 002** — "M-Compatible Gauge Classification on Banach Presheaf Coboundaries with the L1 Maximal-Symmetry Endpoint" — which Paper 000 treats as canonical and does **not** re-prove. The finite-scalar statements earlier drafts carried inline here (Theorems A, B, C, D-1, D-2, D-3) are exactly the special cases tabulated below; each has its canonical proof in Paper 002, so the move loses no result.

| Symmetry monoid $M_e$ | Selected gauge / global theory | Canonical proof in Paper 002 |
| --- | --- | --- |
| larger $M$ (antitone law) | smaller gauge class ($\subseteq$) | §2.4 Corollary 1 (Order Reversal) — *was* Thm A |
| all bounded linear $\operatorname{End}_b V$ | native norm $\Rightarrow$ weighted $\ell^1$ | §2.4 Cor 2 / Thm 4.2 — *was* Thm B |
| general $M \subseteq \operatorname{End}_b V$ | $M$-contractive convex body | Thm 2.2 (gauge $\leftrightarrow$ convex-body correspondence) |
| edge-transitive | uniform $\ell^1$ | Prop 7.1 — *was* Thm C |
| graph-/poset-automorphism orbits | orbit-weighted $\ell^1$ | §5 Stage 3, §6 — *was* Thm D-1 |
| signed permutations | symmetric unconditional norms ($\ell^1,\ell^2,\ell^\infty$) | §3.2 — *was* Thm D-2 |
| diagonal contractions | coordinatewise-monotone gauges ($\ell^p$/Orlicz) | §3.3 — *was* Thm D-3 |
| $\mathrm{SO}(k)$ | Euclidean $\ell^1(E;\ell^2)$ | §3.1 (also Paper 003) |
| unitary / CPTP | Schatten / trace-norm boundary | §3.5, §3.6 (also Paper 005) |
| trivial $\{I\}$ | any faithful gauge | §3.7 |

What Paper 000 keeps is the abstract rule below: weakening the symmetry monoid does not destroy obstruction theory; it replaces scalar $\ell^1$ with the lawful gauge geometry the monoid selects.

---

### 1.6 — Dual Observability and ℓ¹–ℓ∞ Correspondence

#### [STANDARD; PROVEN finite application] Theorem (Dual Observability)

Let $\delta \in C^1(P)$ be the observed inconsistency. In the finite-dimensional scalar setting, define:

$$
Φ([δ]) := inf_{f ∈ C⁰} ||δ - d₀f||₁
$$

When the infimum is attained, this may be written as a minimum.

Then:

$$
Φ([δ]) = max_{φ ∈ C¹}  { ⟨φ, δ⟩  :  ||φ||∞ ≤ 1,  d₀*φ = 0 }
$$

**[STANDARD; PROVEN finite application] Theorem (Primal-Dual Cohomological Duality).** The primal quotient obstruction $\Phi([\delta]) = \inf_{f \in C^0} \|\delta - d_0 f\|_1$ is exactly equal to the dual maximization over divergence-free cochains bounded by the $\ell^\infty$ dual norm:
$$\Phi([\delta]) = \max_{\phi \in C^1} \{\langle \phi, \delta \rangle : \|\phi\|_\infty \le 1, d_0^* \phi = 0\}.$$

*Proof.* We apply Fenchel duality to the primal minimization problem on the finite-dimensional real cochain complex.

1. The primal problem is:
   $$\inf_{f \in C^0} \|d_0 f - \delta\|_1.$$
   Define the linear operator $A: C^0 \to C^1$ by $A f = d_0 f$. Let $g: C^1 \to \mathbb{R}$ be the $\ell^1$ norm shifted by $\delta$: $g(y) = \|y - \delta\|_1$. The primal problem is $\inf_{f \in C^0} g(A f)$.

2. By Fenchel strong duality, since $g$ is convex and continuous on a finite-dimensional space, we have:
   $$\inf_{f \in C^0} g(A f) = \max_{\phi \in C^1} \{-g^*(\phi) : A^* \phi = 0\}.$$

3. The adjoint operator $A^*: C^1 \to C^0$ is the coboundary adjoint $d_0^*$, so the constraint $A^* \phi = 0$ is $d_0^* \phi = 0$.
4. The Fenchel conjugate of $g(y) = \|y - \delta\|_1$ is:
   $$g^*(\phi) = \sup_{y \in C^1} (\langle \phi, y \rangle - \|y - \delta\|_1).$$
   Substituting $u = y - \delta$, we get:
   $$g^*(\phi) = \sup_{u \in C^1} (\langle \phi, u + \delta \rangle - \|u\|_1) = \langle \phi, \delta \rangle + \sup_{u \in C^1} (\langle \phi, u \rangle - \|u\|_1).$$
   The supremum over $u$ is the conjugate of the $\ell^1$ norm, which is the indicator of the $\ell^\infty$ unit ball:
   $$(\|\cdot\|_1)^*(\phi) = \begin{cases} 0 & \|\phi\|_\infty \le 1 \\ +\infty & \text{otherwise} \end{cases}$$
   Therefore:
   $$g^*(\phi) = \begin{cases} \langle \phi, \delta \rangle & \|\phi\|_\infty \le 1 \\ +\infty & \text{otherwise} \end{cases}$$

5. Negating $g^*(\phi)$ in the dual maximization initially produces:
   $$\sup_{\phi \in C^1} \{-\langle \phi, \delta \rangle : \|\phi\|_\infty \le 1, d_0^* \phi = 0\}.$$
   The desired positive form follows by substituting $\psi = -\phi$. Since the feasible set is symmetric, this yields:
   $$\max_{\psi \in C^1} \{\langle \psi, \delta \rangle : \|\psi\|_\infty \le 1, d_0^* \psi = 0\}.$$
Strong duality holds, which establishes the result. $\square$

#### Other Definitions

**Dual pairing:**

$$
⟨φ, δ⟩ := Σ_{e∈E} φ_e · δ_e
$$

**ℓ∞ constraint:**

$$
||φ||∞ := max_{e∈E} |φ_e| ≤ 1
$$

**Divergence-free condition:** The adjoint d₀* : C¹ → C⁰ is defined by:

$$
(d₀*φ)_v = Σ_{e=(u→v)} φ_e  −  Σ_{e=(v→w)} φ_e
$$

The constraint d₀*φ = 0 imposes flow conservation at every node. Elements of ker(d₀*) are divergence-free circulations.

#### Interpretation

```text
primal: minimize over gauge (remove what can be fixed)
dual:   maximize observable inconsistency (detect what cannot)
```

The irreducible obstruction Φ is simultaneously:

* the minimum ℓ¹ residual after gauge removal (primal)
* the maximal bounded divergence-free response (dual)

#### Concise Statement

```text
You cannot remove obstruction without detecting it.
You cannot detect obstruction without bounding the detector.

ℓ¹ defines the obstruction.
ℓ∞ defines the detector.
```

> **Status:** DERIVED (from LP strong duality on finite graphs).
>
> **Continuum boundary:** In Banach or continuum shadow regimes, replace
> $Q^1=C^1/\operatorname{im}(d_0)$ by the separated quotient
> $X/\overline{\operatorname{im}(d_0)}$. The dual expression becomes a
> supremum over $\ker(d_0^*)$ in $X^*$, not necessarily an attained maximum.
> Exact dual witnesses are therefore finite-carrier certificates unless
> compactness, reflexivity, or attainment is separately proved. Continuum
> certificates must be stated as declared $\varepsilon$-approximate witnesses.

---

### Worked Example — Filled Triangle With One Non-Closing Edge Field

A concrete finite instance exercising $\Phi_1$, $\Gamma_2$, $R_{cl}$, and the dual certificate together.

Carrier: vertices $V=\{0,1,2\}$, directed edges $e_{01}, e_{12}, e_{02}$, one oriented 2-simplex $(0,1,2)$. The coboundaries are
$$(d_0 f)_{01}=f_1-f_0,\quad (d_0 f)_{12}=f_2-f_1,\quad (d_0 f)_{02}=f_2-f_0,$$
$$d_1\delta=\delta_{01}+\delta_{12}-\delta_{02},$$
and one checks $d_1 d_0=0$. Take the observed edge field $\delta=(\delta_{01},\delta_{12},\delta_{02})=(1,1,0)$.

**Closure charge.** $d_1\delta=1+1-0=2$, so $\Gamma_2=\lVert d_1\delta\rVert_1=2$.

**Quotient mass (primal bound).** With $f=(f_0,f_1,f_2)=(0,1,0)$, $d_0 f=(1,-1,0)$, hence $\delta-d_0 f=(0,2,0)$ and $\Phi_1\le 2$.

**Quotient mass (dual certificate).** Take $\varphi=(1,1,-1)$. Then $\lVert\varphi\rVert_\infty=1$ and $d_0^*\varphi=0$ (a divergence-free circulation), so $\langle\varphi,\delta\rangle=1+1+0=2$, and finite $\ell^1/\ell^\infty$ duality gives $\Phi_1\ge 2$. Combining the two bounds, $\Phi_1=2$.

**Signature.** $\Phi_1=2,\ \Gamma_2=2,\ R_{cl}=1$. Since $\lVert d_1\rVert_{1\to1}=1$ (the maximum absolute column sum of the single boundary row), this example *saturates* the bound $R_{cl}\le\lVert d_1\rVert_{1\to1}$ from Theorem E.

Compact inline replay (reproducible from the block below; no external repository certificate is claimed in this version):

```python
delta = (1, 1, 0)          # observed edge field
phi   = (1, 1, -1)         # dual witness: |phi|_inf = 1, d0* phi = 0
gamma = abs(delta[0] + delta[1] - delta[2])     # Gamma_2 = 2
dual  = sum(a*b for a, b in zip(phi, delta))    # dual lower bound for Phi_1 = 2
print(gamma, dual, gamma / 2)   # -> 2 2 1.0
```

This is the smallest instance in which a non-closing triangle yields a positive, dually-certified obstruction with the closure ratio at its maximum.

---

### 1.7 — Observer Passivity and Epistemic Quotients

An observer is a finite, deterministic, repair-compatible quotient map $\mathcal O: Q^1 \to Q^1_{\mathcal O}$. A finite observer family is $\mathfrak O = \{\mathcal O_1, \dots, \mathcal O_k\}$.

#### [PROVEN, CONDITIONAL] Lemma O1 — Observer Passivity / No-Creation

Equip the observer quotient with the induced norm $\Phi_{\mathcal O}(y) = \inf_{\mathcal O(r)=y} \Phi(r)$. Then $\mathcal O$ is nonexpansive:
$$\Phi_{\mathcal O}(\mathcal O(q)) \le \Phi(q).$$
Therefore $\Phi_{\mathcal O}(\mathcal O(q)) > 0 \implies \Phi(q) > 0$. Observers can erase or identify obstruction, but they cannot create it.

*Proof.* Let $q \in Q^1$ be any cochain representing a core obstruction class.

1. The definition of the induced quotient norm on the quotient space $Q^1_{\mathcal O}$ is:
   $$\Phi_{\mathcal O}(y) = \inf \{ \Phi(r) : r \in Q^1 \text{ and } \mathcal O(r) = y \}.$$

2. Setting $y = \mathcal O(q)$, we observe that $q$ belongs to the set $\{ r \in Q^1 : \mathcal O(r) = \mathcal O(q) \}$.
3. Since the infimum of a set is less than or equal to any element in the set, we must have:
   $$\Phi_{\mathcal O}(\mathcal O(q)) \le \Phi(q).$$

4. If $\Phi_{\mathcal O}(\mathcal O(q)) > 0$, the inequality $\Phi(q) \ge \Phi_{\mathcal O}(\mathcal O(q))$ immediately forces $\Phi(q) > 0$. Thus, an observer cannot create a non-zero obstruction class from a zero obstruction class. $\square$

**Corollary (exact classes stay exact).** $\Phi(q) = 0 \implies \Phi_{\mathcal O}(\mathcal O(q)) = 0$. If a proposed observer map satisfies $\Phi_{\mathcal O}(\mathcal O(q)) > \Phi(q)$ for some $q$, it is not a passive observer quotient.

#### [PROVEN, CONDITIONAL] Lemma O2 — Witness Erasure Bounds

Let $w = (x,y,c)$ be a core context witness with exposed residual $q_w = p(\rho(c)x) - p(\rho(c)y) \neq 0$. For an observer quotient $\mathcal O: Q^1 \twoheadrightarrow Q^1_{\mathcal O}$ (a surjective linear map between the declared finite-dimensional normed quotient spaces), if $\mathcal O(q_w) = 0$, then $w$ is not a context witness relative to $\mathcal O$. The observer supplies no witness capable of supporting a lift request for that anomaly.

*Proof.* Since $p(x)=p(y)$, applying $\mathcal O$ yields $p_{\mathcal O}(x) = p_{\mathcal O}(y)$. The hypothesis $\mathcal O(q_w) = 0$ gives $p_{\mathcal O}(\rho(c)x) = p_{\mathcal O}(\rho(c)y)$. So the observer sees no context-visible non-congruence. $\square$

#### [PROVEN, CONDITIONAL] Proposition O3 — Observer Reconciliation / Pullback

Let $\mathcal O_A, \mathcal O_B: Q^1 \to Q^1_A, Q^1_B$ be passive observer quotients. Given observer anomaly reports $(q_A, q_B)$, define the core reconciliation fiber $P(q_A, q_B) = \mathcal O_A^{-1}(q_A) \cap \mathcal O_B^{-1}(q_B)$. The reports are **core-compatible** iff $\exists q \in P(q_A, q_B)$ with $\Phi(q) > 0$; they identify a **unique** shared core event only when this positive fiber contains exactly one admissible class. If $P = \varnothing$, there is no shared core preimage.

*Proof.*

1. ($\implies$) If the reports $(q_A, q_B)$ are core-compatible, there must exist at least one cochain $q \in Q^1$ representing a defect configuration in the core consistent with both reports.
   Since the observers are quotients, their reported observations must be the projections of the core state: $\mathcal O_A(q) = q_A$ and $\mathcal O_B(q) = q_B$.
   This implies $q \in \mathcal O_A^{-1}(q_A)$ and $q \in \mathcal O_B^{-1}(q_B)$, so $q \in P(q_A, q_B)$. Furthermore, since it is a real anomaly, it must carry positive core obstruction: $\Phi(q) > 0$.

2. ($\impliedby$) Conversely, if there exists $q \in P(q_A, q_B)$ with $\Phi(q) > 0$, then $q$ serves as a valid core anomaly configuration that projects to both $q_A$ and $q_B$, certifying that both observers are reporting different perspectives of the same core event.
3. If $P(q_A, q_B) = \varnothing$, there is no cochain $q$ that satisfies both $\mathcal O_A(q) = q_A$ and $\mathcal O_B(q) = q_B$, meaning the reports are logically incompatible and cannot have a shared core preimage. $\square$

#### [PROVEN, CONDITIONAL] Theorem O4 — Observer Poset / Resolution Bound

Fix the **declared finite observer family** $\mathfrak O = \{\mathcal O_1,\dots,\mathcal O_k\}$ of §1.7 and order it by coarse-graining: $\mathcal O \preceq \mathcal P \iff \ker(\mathcal O) \subseteq \ker(\mathcal P)$. Then $\mathfrak O$, modulo identical kernels, is a finite poset, with the identity observer $\mathrm{id}_{Q^1}$ (when present) the unique finest element and the zero observer $0: Q^1 \to 0$ (when present) the unique coarsest.

> **Caveat (no finiteness over all observers).** Over a finite-dimensional $Q^1$ the set of *all* observer quotients is generally infinite: $Q^1$ has infinitely many distinct subspaces and hence infinitely many admissible kernels. Finiteness of the poset is therefore a property of the *declared finite family* $\mathfrak O$, not of $\mathsf{Obs}(Q^1)$ as a whole.

*Proof.* The family $\mathfrak O$ is finite, so $\preceq$ on its kernel-equivalence classes is a finite reflexive, transitive, antisymmetric order — a finite poset. Kernel inclusion is reflexive and transitive; quotienting by equal kernels makes it antisymmetric. The identity kernel $\{0\}$ is contained in every kernel and the full-space kernel contains every kernel, giving the unique finest/coarsest elements when those observers are included. No observer can have a kernel strictly smaller than $\{0\}$, so none exceeds the resolution of the certified core $Q^1$. $\square$

#### [PROVEN, CONDITIONAL / DEFINITIONAL] Lemma O5 — No Finer Repair-Compatible Quotient Observer

Every observer is a coarse-graining of the core. No observer can distinguish states identified by the core profile map. No observer can generate obstruction from an exact core class. Therefore, no observer — recalling that an observer is a repair-compatible quotient of the core $Q^1$ (§1.7) — can possess higher certified resolution than the core $Q^1$.

If $p(x) = p(y)$, then $\forall \mathcal O$, $x \sim_{\mathcal O} y$. If the core does not certify a distinction, no observer quotient can recover it. (An agent with access to raw data not represented in $Q^1$ is not an observer in this sense and is outside the lemma's scope.)

*Proof.* Let $\mathcal O: Q^1 \to Q^1_{\mathcal O}$ be any observer quotient map.

1. By definition of a quotient, if two states $x, y$ are identified by the core profile map $p$, we have $p(x) = p(y)$, which implies the core cochain difference $\delta = p(x) - p(y) = 0$.
2. The observer quotient map $\mathcal O$ is linear, so $\mathcal O(\delta) = \mathcal O(p(x) - p(y)) = \mathcal O(p(x)) - \mathcal O(p(y)) = 0$. Hence, $\mathcal O(p(x)) = \mathcal O(p(y))$, meaning the observer must also identify the two states. Thus, the observer cannot distinguish states identified by the core.
3. If a class $[h] \in Q^1$ is exact at the core, then $\Phi([h]) = 0$. By Lemma O1, we have $\Phi_{\mathcal O}(\mathcal O([h])) \le \Phi([h]) = 0$. Since the quotient norm is non-negative, this requires $\Phi_{\mathcal O}(\mathcal O([h])) = 0$, meaning the observer cannot generate positive obstruction from an exact core class.
4. Hence, no observer can possess higher certified resolution or resolve finer anomalies than the core. $\square$

> **Status:** DERIVED. O1–O5 follow from the definition of observer as a repair-compatible quotient map and the induced quotient norm construction. No additional axioms beyond finite dimensionality are required.

#### [PROVEN] Proposition O6 — Grammar Cardinality / Observer Resolution Bound

Let $\mathcal G$ be a finite report grammar and let

$$
r : Q^1 \to \mathcal G
$$

be the observer's deterministic report map. Define the grammar-visible
equivalence relation

$$
q \sim_{\mathcal G} q' \iff r(q)=r(q')
$$

and the visible quotient

$$
Q^1_{\mathcal G} := Q^1 / {\sim_{\mathcal G}}.
$$

Then:

$$
|Q^1_{\mathcal G}| \le |\operatorname{im}(r)| \le |\mathcal G|.
$$

If reports are bounded-length strings of length at most $L$ over alphabet
$\Sigma$, then:

$$
|Q^1_{\mathcal G}| \le \sum_{\ell=0}^{L}|\Sigma|^\ell.
$$

Therefore a finite grammar can expose at most finitely many obstruction
distinctions. If the declared core quotient has more distinguishable classes
than the report capacity, any grammar-valued observer must identify at least
two core classes.

*Proof.* The visible quotient classes are exactly fibers of $r$. The number of
fibers is the cardinality of $\operatorname{im}(r)$, which is bounded by the
codomain cardinality $|\mathcal G|$. For bounded-length strings over $\Sigma$,
the number of syntactically available reports is
$\sum_{\ell=0}^{L}|\Sigma|^\ell$. If the core has more classes than this bound,
the pigeonhole principle forces two distinct core classes to share one report.
$\square$

> **Status:** DERIVED. Grammar design is an observer-resolution constraint. A
> grammar may hide distinctions by quotienting them, but it cannot resolve more
> obstruction classes than its finite report capacity permits.

---

### 1.8 — Contextual Congruence and Witness-Rank

The lift trigger in the obstruction calculus is not obstruction mass alone. It is **context-visible non-congruence**.

#### Definition — Contextual Congruence

Let $p: \mathrm{Ob}(\mathcal T) \to Q^1$ be the quotient profile map. Define
$$x \sim y \iff p(x) = p(y).$$
The equivalence $\sim$ is a **contextual congruence** if
$$x \sim y \implies \rho(c)x \sim \rho(c)y \quad \forall c \in \mathrm{Ob}(\mathcal C).$$

A **critical context witness** is $w = (x,y,c)$ with $x \sim y$ but $\rho(c)x \not\sim \rho(c)y$. Equivalently, $p(x) - p(y) = 0$ but $p(\rho(c)x) - p(\rho(c)y) \neq 0$. This is the lift trigger.

$$\boxed{\text{Obstruction alone does not force lift; context-visible non-congruence does.}}$$

#### [PROVEN, CONDITIONAL] Theorem — Witness-Rank Invariance

For an admissible finite contextual system $S$, define the canonical witness vectorization
$$\nu(x,y,c) = p(\rho(c)x) - p(\rho(c)y) \in Q^1(S).$$
The finite set of nonzero vectors $\nu(\mathsf{Wit}(S))$ defines a vector matroid $\mathcal M_{\mathsf{Wit}}(S)$. The witness rank $\mathrm{wrank}(S) = \mathrm{rank}\, \mathcal M_{\mathsf{Wit}}(S) = \dim \mathrm{span}\, \nu(\mathsf{Wit}(S))$ is invariant under quotient-coordinate changes and under admissible system isomorphism.

*Proof.* Any coordinate change is a linear isomorphism preserving linear independence. Any admissible isomorphism $f: S \to S'$ induces a linear isomorphism $\bar f_1: Q^1(S) \to Q^1(S')$ with $\nu(f_* w) = \bar f_1(\nu(w))$, preserving span dimension. $\square$

> **Status:** DERIVED. The witness rank is the matroid rank of exposed context residuals in $Q^1$. It is presentation-independent.

#### §1.8.1 — Homotopy of Contexts

Let $N(\mathcal C)$ be the nerve of the finite context category. For context paths $a,b$ with common endpoints, a declared homotopy relation $a \simeq b$ gives a required path-invariance test
$$p(\rho(a)x) = p(\rho(b)x).$$

The **homotopy obstruction** is
$$\Theta(x; a,b) = p(\rho(a)x) - p(\rho(b)x) \in Q^1.$$

If $\Theta(x; a,b) \in H^1 \setminus \{0\}$, the path defect is closed and non-exact. If $\kappa^1(\Theta(x; a,b)) \neq 0$, the path defect is open.

**[PROVEN, CONDITIONAL / DEFINITIONAL] Proposition — Homotopy Path Defect Classification.** Since $\Theta(x;a,b)\in Q^1=C^1/\operatorname{im}(d_0)$, exact representatives are already quotiented to zero. The defect is *closed non-exact* iff $\Theta\in\ker\kappa^1\setminus\{0\}=H^1\setminus\{0\}$, and *open* iff $\kappa^1(\Theta)\neq 0$.

*Proof.*

1. By definition, $\Theta(x;a,b)\in Q^1$ is a quotient class; "exactness" at the cochain level (membership in $\operatorname{im}(d_0)$) corresponds precisely to $\Theta=0$ in $Q^1$. So a nonzero $\Theta$ is already non-exact.
2. The closed sector is $\ker\kappa^1$, where $\kappa^1([h])=d_1 h$ is the descended closure map. Hence $\Theta$ is closed non-exact iff $\Theta\in\ker\kappa^1\setminus\{0\}$, which is $H^1\setminus\{0\}$ by the definition $H^1:=\ker\kappa^1$.
3. If $\kappa^1(\Theta)\neq 0$, the class has nonzero descended closure charge on 2-cells, so the path defect is open. $\square$

Homotopy fillers are finite cells added by licensed extension, not assumed automatically. This extends contextual congruence from single-context witnesses to path-composition witnesses.

> **Status:** DERIVED. The homotopy obstruction is a quotient class in $Q^1$ computed from the context action and profile map.

---

### 1.9 — Reflective Congruence Completion (Conditional)

> **CODA-OR / completion bridge material, not Paper 000 core.** This section is the paper's most fragile material and is not part of the foundational finite degree-1 spine. Its main statement is a labeled **conjecture** (Conditional Reflection), pending the open obligation Lemma S6 (§2.4). Nothing in §1.0–§1.8 depends on it; it is retained as conjectural bridge material, not as an established result.

The categorical form of completion is a conditional reflection. A raw contextual system is completed by mapping it to the closest certified congruence-complete system, when finite admissibility hypotheses make that construction exist.

#### Admissibility Hypotheses

The reflection exists only on the admissible subcategory $\mathsf{Raw}^{adm}$ where:

* **(H1)** Finite witness enumeration: critical context witnesses are finitely enumerable at each stage.
* **(H2)** Finite admissible generator search class: candidate repair families belong to a finite declared class.
* **(H3)** Termination: the repair procedure is well-founded.
* **(H4)** Deterministic minimality certificates: the selected increment is minimal under a declared finite preorder and carries a replayable minimality certificate.
* **(H5)** Preservation discipline: later steps may not silently erase or identify earlier certified distinctions.

#### [CONJECTURE, CONDITIONAL] Conditional Reflection

Assume H1–H5, and assume these hypotheses are stable under morphisms. Then the inclusion $I: \mathsf{Cong}^{adm} \hookrightarrow \mathsf{Raw}^{adm}$ admits a left adjoint $F^{\mathrm{ref}} \dashv I$:
$$\mathrm{Hom}_{\mathsf{Cong}^{adm}}(F^{\mathrm{ref}}(S), M) \cong \mathrm{Hom}_{\mathsf{Raw}^{adm}}(S, I(M)).$$

*Proof sketch / required obligation (pending Lemma S6).*

1. Let $S \in \mathsf{Raw}^{adm}$. We construct the congruence completion $F^{\mathrm{ref}}(S)$ via an inductive sequence of licensed lifts.
2. At step $n$, let $S_n$ be the current system (starting with $S_0 = S$). If $S_n$ contains no context witnesses violating congruence, then $S_n \in \mathsf{Cong}^{adm}$ and we set $F^{\mathrm{ref}}(S) = S_n$.
3. If $S_n$ contains a witness $w$, H1 ensures that the set of witnesses is finitely enumerable. H2 and H4 assert there exists a candidate minimal constructor increment $\Lambda_n$ resolving $w$.
4. Applying the lift contract yields a morphism $\eta_n: S_n \to S_{n+1}$. H5 ensures that this step preserves and refines all existing certified distinctions without silent erasure.
5. The sequence of systems must terminate by H3 because the well-founded repair signature strictly decreases at each step. Thus, we reach a terminal system $S_N$ in finitely many steps, which has no remaining witnesses and is therefore congruence-complete.
6. To show the universal property, let $M \in \mathsf{Cong}^{adm}$ and let $f: S \to I(M)$ be a morphism. Since $M$ has no witnesses, each minimal lift step $\eta_n: S_n \to S_{n+1}$ must factor uniquely through $f_n: S_n \to I(M)$ because the increment is initial among those resolving the witness. By induction, we obtain a unique morphism $\bar f: F^{\mathrm{ref}}(S) \to M$ such that $I(\bar f) \circ \eta = f$, where $\eta = \eta_{N-1} \circ \dots \circ \eta_0$.
   This establishes the natural bijection of hom-sets:
   $$\mathrm{Hom}_{\mathsf{Cong}^{adm}}(F^{\mathrm{ref}}(S), M) \cong \mathrm{Hom}_{\mathsf{Raw}^{adm}}(S, I(M)).$$
Thus $F^{\mathrm{ref}}$ **would be** a left adjoint to the inclusion functor $I$ — *once the initiality obligation is discharged.* Step 6 above assumes, rather than proves, that each minimal lift increment is initial among the increments resolving its witness; that assumption is exactly **Lemma S6 (PL-000-1)**, which is not established here. Until S6 is proven, this is a proof sketch, not a theorem.

#### Formalization of Open Lemma S6 (PL-000-1)

To isolate the exact mathematical gap in Step 6, we state the minimal open lemma with full category-theoretic precision:

> **Definition (Minimal Constructor Increment).**  
> Let $S = (V, C, \rho, p) \in \mathsf{Raw}^{adm}$ and let $w = (x, y, c) \in \mathsf{Wit}(S)$ be a critical context witness ($p(x) = p(y)$ but $p(\rho(c)x) \ne p(\rho(c)y)$). A licensed lift increment $\eta: S \to S'$ resolving $w$ is a morphism in $\mathsf{Raw}^{adm}$ such that $p'(\rho'(c)\eta(x)) = p'(\rho'(c)\eta(y))$ or $p'(\eta(x)) \ne p'(\eta(y))$. It is *certified minimal* relative to a declared well-founded linear order $\le_{\mathrm{cert}}$ on candidate increment certificates if $\mathrm{cert}(\eta) \le_{\mathrm{cert}} \mathrm{cert}(\eta')$ for all admissible increments $\eta'$ resolving $w$.
>
> **[OPEN] Open Problem — Lemma S6: Minimal Increment Initiality (PL-000-1)**  
> Let $S \in \mathsf{Raw}^{adm}$, let $w \in \mathsf{Wit}(S)$, and let $\eta: S \to S'$ be the unique certified minimal constructor increment resolving $w$. Prove or refute that for every congruence-complete system $M \in \mathsf{Cong}^{adm}$ and every morphism $f \in \operatorname{Hom}_{\mathsf{Raw}^{adm}}(S, I(M))$, there exists a unique morphism $\bar f \in \operatorname{Hom}_{\mathsf{Cong}^{adm}}(S', M)$ making the following diagram commute:
> $$I(\bar f) \circ \eta = f.$$

#### Finite Countermodel Search on Small Contextual Systems

To evaluate whether Lemma S6 holds generally or encounters non-isomorphic completion branches, an exhaustive algorithmic countermodel search was implemented in `code/prim/search_s6_countermodel.py` and tested in `code/prim/test_l000_replay.py`:

```text
+-----------------------------------------------------------------------------------+
|                        FINITE COUNTERMODEL SEARCH ARCHITECTURE                    |
+-----------------------------------------------------------------------------------+
|  Carrier Set:       V = {0, 1, 2} (3 vertices)                                    |
|  Profile Map:       p: V -> {0, 1} with non-trivial profile fibres                |
|  Contexts:          C = {c_A, c_B} acting as permutations / endomorphisms on V    |
|  Critical Witness:  w = (x, y, c) where p(x) = p(y), but p(c(x)) != p(c(y))      |
|                                                                                   |
|  Candidate Increments Resolving w:                                                 |
|    - Increment Lambda_1 (Base Split): splits fiber p^-1(p(x)) into distinct values|
|    - Increment Lambda_2 (Action Merge): merges c-trajectories on x and y          |
|                                                                                   |
|  Target Complete Model M:                                                         |
|    - Congruence-complete system (Wit(M) = empty)                                  |
|                                                                                   |
|  Failure Mode Tested:                                                             |
|    Exists f: S -> M such that no morphism f_bar: S' -> M satisfies f_bar . eta = f|
+-----------------------------------------------------------------------------------+
```

**Computational Results & Morphism Invariant Audit:**

1. Across 216 contextual systems on 3 vertices with 2 context permutations and binary profiles, 192 systems admit critical context witnesses.
2. Under rigorous morphism verification (`find_morphisms(S, S')`), naive candidate lift increments generated by identity vertex maps ($\eta = \mathrm{id}$) fail the morphism criteria of $\mathsf{Raw}^{adm}$: Type A (profile separation) violates congruence preservation $p(x) = p(y) \implies p'(\eta(x)) = p'(\eta(y))$, while Type B (action modification) violates action intertwining $\eta(\rho(c)v) = \rho'(c)\eta(v)$.
3. Consequently, the naive candidate increment family produces 0 valid morphisms in $\mathsf{Raw}^{adm}$ and 0 morphisms are tested in the factorization loop. This naive search is therefore strictly inconclusive: it provides neither refutation nor empirical confirmation of stability, and Lemma S6 remains an open conjecture (PL-000-1).
4. **Strict Scoping:** Conjecture K2 is strictly preserved as `[CONJECTURE, CONDITIONAL]` pending Lemma S6 and cannot be promoted to a theorem without formal proof of initiality or an explicit subcategory restriction.

#### Idempotent Closure Operator

*Conditional on the reflection $F^{\mathrm{ref}}\dashv I$ above (hence on Lemma S6),* define $T = I \circ F^{\mathrm{ref}}: \mathsf{Raw}^{adm} \to \mathsf{Raw}^{adm}$. Because $I$ is fully faithful, the counit is an isomorphism, making the monad idempotent: $T \circ T \cong T$. The fixed points of $T$ are exactly the congruence-complete systems:
$$S \text{ is } T\text{-closed} \iff \text{there is no certified context witness } w = (x,y,c).$$

> **Status:** CONJECTURE, CONDITIONAL (pending Lemma S6). The reflection — and hence the idempotent monad — is established only if the initiality obligation S6 is discharged, and only under H1–H5. Outside $\mathsf{Raw}^{adm}$, the completion is not defined. S6 remains an open problem, preserving K2 as a strictly conditional conjecture.

#### §1.9.1 — Well-Founded Descent (Instantiation of H3)

The termination hypothesis H3 is instantiated by a finite certified signature
$$\mu(q) = (\Phi\text{-regime}, \Gamma\text{-regime}, \kappa\text{-regime}, \eta)$$
ordered by a finite well-founded relation. Every accepted same-level transition satisfies $\mu(q') \prec \mu(q)$ strictly.

**[PROVEN, CONDITIONAL] Theorem (Finite-Budget Stopping).** Any repair procedure bounded by a finite budget $B$ halts after at most $B$ admitted steps.

**[PROVEN, CONDITIONAL] Theorem (Strict-Descent Termination).** Under finite carriers, finite admissible transitions, and finite well-founded signatures, every accepted strict-descent sequence has a finite length.

**[PROVEN, CONDITIONAL] Theorem (Terminal-Routing Exhaustiveness).** Conditional on a total, verified terminal-policy checker, every stopped run returns exactly one non-authoritative value from this closed type:

```rust
enum GtocTerminal {
    ExactRepair,
    StabilizedSurvivor,
    OpenObstruction,
    OracleNeeded,
    LiftLicenseNeeded,
    Refused,
    Invalid,
    InfrastructureFailure,
}
```

*Proof.*

1. Finite-Budget Stopping follows directly from the declared step bound constraint.
2. Strict-Descent Termination follows because each accepted transition/lift step $\eta_n: S_n \to S_{n+1}$ is guaranteed by the lift contract to strictly decrease the signature: $\mu(S_{n+1}) \prec \mu(S_n)$. A basic property of well-founded posets is that every strictly decreasing chain must be finite. Since the poset of signatures is finite, any descending chain has a finite maximal length.
3. Terminal-Routing Exhaustiveness follows from applying the total terminal-policy boundary to the stopped state. $\square$

> **Status:** DERIVED. The descent signature $\mu$ provides the explicit instantiation of H3. The terminal classification is exhaustive under the stated finiteness assumptions.

---

### 1.10 — Licensed Lift Contracts

A lift is a finite extension $F: \mathcal M_n \to \mathcal M_{n+1}$ with a forgetful comparison $U: \mathcal M_{n+1} \to \mathcal M_n$. A lift contract is $\Lambda = (w, E, m, F, U, \iota, \pi)$, where $w$ is the context witness, $E$ is the exhaustion certificate, $m$ is the minimality certificate, $F$ is the extension, $U$ is the forgetful comparison, and $\iota, \pi$ are the inclusion/projection maps.

A valid lift contract satisfies: (V1) witness validity; (V2) lift morphism validity; (V3) context compatibility; (V4) terminal tag from $\{\mathsf{Resolved}, \mathsf{Refined}, \mathsf{Refused}\}$; (V5) no silent mutation of old certified data; (V6) replayability.

#### [PROVEN, CONDITIONAL / DEFINITIONAL] Lemma — Lift Contract Soundness

Let $\Lambda$ be a valid lift contract. Then exactly one of the following holds (principally establishing tag and proof-object exhaustiveness, not full lift soundness without verified semantics):

```rust
enum LiftOutcome {
    Resolved {
        residual_before: ResidualId,
        exact_after: ExactWitness,
        replay: ReplayReceipt,
    },
    Refined {
        residual_before: ResidualId,
        successor_carrier: CarrierHash,
        residual_transport: TransportWitness,
        preservation: PreservationWitness,
    },
    Refused {
        residual_before: ResidualId,
        reason: RefusalCode,
        blocked_obligation: ObligationId,
    },
}
```

1. **Resolved:** the witness is resolved in the lifted system, carrying a specific exact repair proof object.
2. **Refined:** the premise is explicitly split, or the residual witness is explicitly recorded, carrying a structural partition proof object.
3. **Refused:** the contract returns typed refusal without claiming lift authority, carrying a failure certificate proof object.

Therefore a valid lift contract cannot silently leave the original witnessed non-congruence unresolved and uncertified.

*Proof.* Let $\Lambda$ be a valid lift contract for a witness $w$ in system $S$.

1. By the definition of contract validity, the contract must return a tagged result from the set $\{\mathsf{Resolved}, \mathsf{Refined}, \mathsf{Refused}\}$, each demanding a corresponding tag-specific proof object.
2. If the tag is $\mathsf{Resolved}$, the lift morphism maps the witness to an exact or resolved relation, meaning the anomaly is resolved. The returned proof object certifies this exactness.
3. If the tag is $\mathsf{Refined}$, the system structure is updated to explicitly partition the context or register the residual witness, certifying the remaining obstruction. The returned proof object certifies the partition.
4. If the tag is $\mathsf{Refused}$, the contract explicitly refuses to assert lift authority, returning a typed refusal signature with a failure certificate.
5. Since these tags partition the possible outcomes of a valid contract execution, and none of these outcomes allow the witness to remain in the active system without being either resolved, refined, or explicitly refused, the contract cannot leave the non-congruence unresolved and uncertified. $\square$

> **Status:** DERIVED. The soundness follows from the terminal tag requirement and the replayability condition.

---

### 2.0 — Extended Cohomology of Finite Simplicial and Cell Complexes

While Part 1 established the finite obstruction calculus for degree-1 residuals on a 2-truncated carrier $(C^0, C^1, C^2)$, the combinatorial structure of inconsistency generalizes naturally to arbitrary finite simplicial complexes $K = (V, \Sigma)$ and regular cell complexes.

#### [DEFINITION] Finite Simplicial Complex and Free Cochain Spaces (Claim L1)

Let $V = \{v_0, v_1, \dots, v_n\}$ be a finite set of vertices equipped with a fixed total ordering $v_0 < v_1 < \dots < v_n$. An **abstract simplicial complex** $K = (V, \Sigma)$ is a collection of non-empty subsets $\Sigma \subseteq \mathcal{P}(V)$ such that:

1. For every $v \in V$, $\{v\} \in \Sigma$.
2. If $\sigma \in \Sigma$ and $\tau \subseteq \sigma$ with $\tau \ne \emptyset$, then $\tau \in \Sigma$.

A simplex $\sigma \in \Sigma$ containing $k+1$ vertices is called a $k$-simplex, denoted $\sigma = [v_{i_0}, v_{i_1}, \dots, v_{i_k}]$ with $v_{i_0} < v_{i_1} < \dots < v_{i_k}$. The collection of all $k$-simplices is denoted $\Sigma_k$.

For any commutative ring $R$ (with $R = \mathbb{Q}$ or finite cyclic group $\mathbb{Z}_p$), the **$k$-chain space** $C_k(K; R)$ is the free $R$-module generated by $\Sigma_k$:
$$
C_k(K; R) = \bigoplus_{\sigma \in \Sigma_k} R \, \sigma.
$$
The **simplicial boundary operator** $\partial_k: C_k(K; R) \to C_{k-1}(K; R)$ is the $R$-linear map defined on basis simplices by:
$$
\partial_k [v_0, v_1, \dots, v_k] = \sum_{i=0}^k (-1)^i [v_0, \dots, \widehat{v_i}, \dots, v_k],
$$
where $\widehat{v_i}$ denotes omission of vertex $v_i$. For $k = 0$, $\partial_0 \equiv 0$.

The **$k$-cochain space** $C^k(K; R)$ is the algebraic dual module:
$$
C^k(K; R) = \operatorname{Hom}_R(C_k(K; R), R) \cong R^{|\Sigma_k|},
$$
equipped with the dual basis $\{e_\sigma^* : \sigma \in \Sigma_k\}$. The **coboundary operator** $\delta^k: C^k(K; R) \to C^{k+1}(K; R)$ is the algebraic adjoint of $\partial_{k+1}$:
$$
\langle \delta^k \psi, \tau \rangle = \langle \psi, \partial_{k+1} \tau \rangle \quad \forall \psi \in C^k(K; R), \ \tau \in C_{k+1}(K; R).
$$
Explicitly, on any oriented $(k+1)$-simplex $\tau = [v_0, v_1, \dots, v_{k+1}]$:
$$
(\delta^k \psi)([v_0, \dots, v_{k+1}]) = \sum_{i=0}^{k+1} (-1)^i \psi([v_0, \dots, \widehat{v_i}, \dots, v_{k+1}]).
$$

#### [PROVEN] Theorem — Boundary and Coboundary Nilpotency (Claim L2)

For every $k \ge 1$, the boundary and coboundary operators satisfy:
$$
\partial_{k-1} \circ \partial_k = 0 \quad \text{and} \quad \delta^k \circ \delta^{k-1} = 0.
$$

*Proof.* Let $\sigma = [v_0, v_1, \dots, v_k] \in \Sigma_k$. Applying $\partial_k$ followed by $\partial_{k-1}$:
$$
\begin{aligned}
\partial_{k-1}(\partial_k \sigma) &= \partial_{k-1} \left( \sum_{i=0}^k (-1)^i [v_0, \dots, \widehat{v_i}, \dots, v_k] \right) \\
&= \sum_{i=0}^k (-1)^i \left( \sum_{j < i} (-1)^j [v_0, \dots, \widehat{v_j}, \dots, \widehat{v_i}, \dots, v_k] + \sum_{j > i} (-1)^{j-1} [v_0, \dots, \widehat{v_i}, \dots, \widehat{v_j}, \dots, v_k] \right).
\end{aligned}
$$
Every pair of indices $\{j, i\}$ with $0 \le j < i \le k$ appears exactly twice in this expansion:

* Once from omitting $v_i$ first and then $v_j$, with sign $(-1)^i (-1)^j = (-1)^{i+j}$;
* Once from omitting $v_j$ first and then $v_i$, where $v_i$ has shifted to index $i-1$, with sign $(-1)^j (-1)^{i-1} = -(-1)^{i+j}$.

The signs are opposite and sum to zero for every pair, proving $\partial_{k-1} \circ \partial_k = 0$.

For the coboundary operator, let $\psi \in C^{k-1}(K; R)$ and $\tau \in C_{k+1}(K; R)$. By adjoint duality:
$$
\langle (\delta^k \circ \delta^{k-1}) \psi, \tau \rangle = \langle \delta^{k-1} \psi, \partial_{k+1} \tau \rangle = \langle \psi, \partial_k(\partial_{k+1} \tau) \rangle = \langle \psi, 0 \rangle = 0.
$$
Since this holds for all $\tau$, $\delta^k \circ \delta^{k-1} = 0$. $\square$

#### [PROVEN] Definition & Proposition — Degree-$k$ Quotient Residual Space & Descended Closure (Claim L3)

For each degree $k \ge 0$:

1. The **exact cochains (gauge-removable residuals)** are $B^k(K; R) = \operatorname{im}(\delta^{k-1}) \subseteq C^k(K; R)$ (with $B^0 \equiv 0$).
2. The **closed cochains (cocycles)** are $Z^k(K; R) = \ker(\delta^k) \subseteq C^k(K; R)$.
3. The **degree-$k$ quotient residual space** is:
   $$
   Q^k(K; R) = C^k(K; R) / \operatorname{im}(\delta^{k-1}) = C^k(K; R) / B^k(K; R).
   $$
4. The **descended closure map** is:
   $$
   \kappa^k: Q^k(K; R) \longrightarrow C^{k+1}(K; R), \qquad \kappa^k([h]) = \delta^k h.
   $$

*Proof of Well-Definedness.* Suppose $[h_1] = [h_2]$ in $Q^k(K; R)$. Then $h_1 - h_2 \in \operatorname{im}(\delta^{k-1})$, meaning there exists $\alpha \in C^{k-1}(K; R)$ such that $h_1 = h_2 + \delta^{k-1} \alpha$.
Applying $\delta^k$:
$$
\delta^k h_1 = \delta^k(h_2 + \delta^{k-1} \alpha) = \delta^k h_2 + (\delta^k \circ \delta^{k-1}) \alpha = \delta^k h_2 + 0 = \delta^k h_2.
$$
Thus $\kappa^k([h_1]) = \kappa^k([h_2])$, and $\kappa^k$ is well-defined. $\square$

#### [PROVEN] Theorem — Degree-$k$ Exact Sequence (Claim L4)

For every degree $k \ge 0$, there is a canonical short exact sequence of $R$-modules:
$$
0 \longrightarrow H^k(K; R) \overset{\iota}{\longrightarrow} Q^k(K; R) \overset{\kappa^k}{\longrightarrow} \operatorname{im}(\delta^k) \longrightarrow 0,
$$
where $H^k(K; R) = Z^k(K; R) / B^k(K; R)$ is the degree-$k$ simplicial cohomology module, and $\iota: H^k(K; R) \hookrightarrow Q^k(K; R)$ is the natural inclusion $\iota(h + B^k) = [h]$.

*Proof.* We verify exactness at each term:

1. **Injectivity of $\iota$:** Let $h + B^k \in H^k(K; R)$ satisfy $\iota(h + B^k) = 0$ in $Q^k(K; R)$. By definition of $Q^k$, $[h] = 0 \iff h \in B^k(K; R)$. Thus $h + B^k = 0$ in $H^k(K; R)$, so $\ker(\iota) = 0$.
2. **Exactness at $Q^k(K; R)$ ($\operatorname{im}(\iota) = \ker(\kappa^k)$):**
   By definition of $\kappa^k$, $[h] \in \ker(\kappa^k) \iff \kappa^k([h]) = 0 \iff \delta^k h = 0 \iff h \in Z^k(K; R)$.
   Since $h \in Z^k(K; R)$, $h$ represents a cohomology class $h + B^k \in H^k(K; R)$, so $[h] = \iota(h + B^k) \in \operatorname{im}(\iota)$.
   Conversely, for any $z + B^k \in H^k(K; R)$, $\kappa^k(\iota(z + B^k)) = \kappa^k([z]) = \delta^k z = 0$ since $z \in Z^k$. Hence $\operatorname{im}(\iota) = \ker(\kappa^k)$.
3. **Surjectivity of $\kappa^k$ onto $\operatorname{im}(\delta^k)$:**
   By definition, the codomain is restricted to $\operatorname{im}(\delta^k) \subseteq C^{k+1}(K; R)$. For any $w \in \operatorname{im}(\delta^k)$, there exists $h \in C^k(K; R)$ such that $w = \delta^k h$. Then $[h] \in Q^k(K; R)$ satisfies $\kappa^k([h]) = \delta^k h = w$. Thus $\kappa^k$ is surjective onto $\operatorname{im}(\delta^k)$. $\square$

#### [PROVEN, CONDITIONAL] Theorem — Generalized Theorem E: Degree-$k$ Signature Bounds (Claim L5)

Let $R = \mathbb{R}$ (or $\mathbb{Q}$ with exact rational arithmetic). Equip $C^k(K)$ and $C^{k+1}(K)$ with weighted $\ell^1$ norms:
$$
\|\psi\|_1 = \sum_{\sigma \in \Sigma_k} w_\sigma |\psi(\sigma)|, \qquad w_\sigma > 0.
$$
Define the degree-$k$ obstruction signature $(\Phi_k, \Gamma_{k+1}, R_{cl}^{(k)})$ by:
$$
\Phi_k([h]) = \inf_{\alpha \in C^{k-1}(K)} \|h - \delta^{k-1} \alpha\|_1, \qquad \Gamma_{k+1}([h]) = \|\delta^k h\|_1, \qquad R_{cl}^{(k)}([h]) = \frac{\Gamma_{k+1}([h])}{\Phi_k([h])} \quad (\text{for } \Phi_k([h]) > 0).
$$
Then:

1. $\Phi_k([h]) \ge 0$, and $\Phi_k([h]) = 0 \iff [h] = 0$ (residual is removable gauge).
2. $\Gamma_{k+1}([h]) \ge 0$, and $\Gamma_{k+1}([h]) = 0 \iff [h] \in H^k(K)$ (residual is a closed obstruction).
3. The closure charge satisfies the uniform upper bound:
   $$
   \Gamma_{k+1}([h]) \le \|\delta^k\|_{1 \to 1} \Phi_k([h]),
   $$
   where $\|\delta^k\|_{1 \to 1} = \sup_{\|\psi\|_1 = 1} \|\delta^k \psi\|_1 < \infty$ is the induced operator norm.
4. For all non-zero classes $[h] \ne 0$, the closure ratio is bounded by:
   $$
   0 \le R_{cl}^{(k)}([h]) \le \|\delta^k\|_{1 \to 1}.
   $$

*Proof.*

1. The infimum of non-negative terms is non-negative, so $\Phi_k([h]) \ge 0$. Since $C^k(K)$ is finite-dimensional, $\operatorname{im}(\delta^{k-1})$ is a closed linear subspace. Therefore $\inf_\alpha \|h - \delta^{k-1}\alpha\|_1 = 0 \iff h \in \overline{\operatorname{im}(\delta^{k-1})} = \operatorname{im}(\delta^{k-1}) \iff [h] = 0$.
2. $\Gamma_{k+1}([h]) = \|\delta^k h\|_1 \ge 0$. By norm faithfulness, $\|\delta^k h\|_1 = 0 \iff \delta^k h = 0 \iff h \in Z^k(K) \iff [h] \in \ker(\kappa^k) = H^k(K)$.
3. For any candidate potential $\alpha \in C^{k-1}(K)$, by nilpotency $\delta^k \delta^{k-1} \alpha = 0$:
   $$
   \delta^k(h - \delta^{k-1} \alpha) = \delta^k h.
   $$
   Taking the $\ell^1$ norm:
   $$
   \|\delta^k h\|_1 = \|\delta^k(h - \delta^{k-1} \alpha)\|_1 \le \|\delta^k\|_{1 \to 1} \|h - \delta^{k-1} \alpha\|_1.
   $$
   Since this inequality holds for every $\alpha \in C^{k-1}(K)$, taking the infimum over all $\alpha$ on the right-hand side yields:
   $$
   \Gamma_{k+1}([h]) = \|\delta^k h\|_1 \le \|\delta^k\|_{1 \to 1} \inf_{\alpha \in C^{k-1}} \|h - \delta^{k-1}\alpha\|_1 = \|\delta^k\|_{1 \to 1} \Phi_k([h]).
   $$
4. Dividing both sides by $\Phi_k([h]) > 0$ yields $0 \le R_{cl}^{(k)}([h]) \le \|\delta^k\|_{1 \to 1}$. $\square$

#### [STANDARD / PROVEN] Theorem — Finite Torsion Coefficients $\mathbb{Z}_p$ & Bockstein Homomorphism (Claim L6)

When cochain coefficients are evaluated in a finite field $\mathbb{F}_p \cong \mathbb{Z}_p = \mathbb{Z}/p\mathbb{Z}$ for a prime $p$:

1. The Universal Coefficient Theorem for cohomology over $\mathbb{Z}_p$ yields the split exact sequence:
   $$
   0 \longrightarrow \operatorname{Ext}^1(H_{k-1}(K; \mathbb{Z}), \mathbb{Z}_p) \longrightarrow H^k(K; \mathbb{Z}_p) \longrightarrow \operatorname{Hom}(H_k(K; \mathbb{Z}), \mathbb{Z}_p) \longrightarrow 0.
   $$
2. Associated with the short exact sequence of coefficients $0 \to \mathbb{Z}_p \xrightarrow{\times p} \mathbb{Z}_{p^2} \to \mathbb{Z}_p \to 0$, there is a connecting homomorphism (the **Bockstein homomorphism**):
   $$
   \beta: H^k(K; \mathbb{Z}_p) \longrightarrow H^{k+1}(K; \mathbb{Z}_p).
   $$
   For any cocycle $c \in Z^k(K; \mathbb{Z}_p)$, let $\widetilde{c} \in C^k(K; \mathbb{Z})$ be an integral lift. Then $\delta^k \widetilde{c} \equiv 0 \pmod p$, so $\frac{1}{p}\delta^k \widetilde{c} \in C^{k+1}(K; \mathbb{Z})$ is well-defined, and:
   $$
   \beta([c]) = \left[ \frac{1}{p} \delta^k \widetilde{c} \pmod p \right] \in H^{k+1}(K; \mathbb{Z}_p).
   $$
3. **Discrete Torsion Obstruction Witness:** A concrete minimal 6-vertex triangulation of the real projective plane $\mathbb{R}P^2$ is defined by the vertex set $V = \{0, 1, 2, 3, 4, 5\}$, the 15 edges formed by pairs, and the 10 triangular 2-faces:
   $$
   \{(0,1,2), (0,2,3), (0,3,4), (0,4,5), (0,5,1), (1,2,4), (2,3,5), (3,4,1), (4,5,2), (5,1,3)\}.
   $$
   Its chain complexes satisfy $d_1 \circ d_2 = 0$ identically. Computing ranks over $\mathbb{Q}$ and the finite field $\mathbb{F}_2 \cong \mathbb{Z}_2$:
   $$
   \begin{aligned}
   H_1(\mathbb{R}P^2; \mathbb{Z}) &\cong \mathbb{Z}_2, \quad H_2(\mathbb{R}P^2; \mathbb{Z}) = 0; \\
   H^1(\mathbb{R}P^2; \mathbb{Q}) &= 0, \quad H^2(\mathbb{R}P^2; \mathbb{Q}) = 0; \\
   H^1(\mathbb{R}P^2; \mathbb{Z}_2) &\cong \mathbb{Z}_2, \quad H^2(\mathbb{R}P^2; \mathbb{Z}_2) \cong \mathbb{Z}_2.
   \end{aligned}
   $$
   Consequently, the non-zero mod-2 class $[c] \in H^1(\mathbb{R}P^2; \mathbb{Z}_2)$ has an integral lift $\widetilde{c} \in C^1(\mathbb{R}P^2; \mathbb{Z})$ whose coboundary $\delta^1 \widetilde{c} = (0,\dots,0,2) \ne 0$ is twice an integral 2-cochain; the mod-2 reduction of this half-coboundary represents the non-zero Bockstein class $\beta([c]) \ne 0 \in H^2(\mathbb{R}P^2; \mathbb{Z}_2)$. Over $\mathbb{Q}$, $\widetilde{c}$ is not a rational cocycle ($\delta^1 \widetilde{c} \ne 0$) and not a rational coboundary ($\operatorname{rank}_{\mathbb{Q}}([\delta^0 \mid \widetilde{c}]) = 6 > 5 = \operatorname{rank}_{\mathbb{Q}}(\delta^0)$), reflecting the fact that rational cohomology $H^1(\mathbb{R}P^2; \mathbb{Q}) = 0$ contains no corresponding non-zero degree-1 class. This concrete witness is mechanized and verifiable via `compute_rp2_torsion_witness()` in `code/prim/l000_replay.py`.

*Proof.* Standard homological algebra applied to finite complexes (Mac Lane 1995 §V.3). In a finite complex, $H_{k-1}(K; \mathbb{Z}) \cong \mathbb{Z}^r \oplus \bigoplus_i \mathbb{Z}_{p_i^{e_i}}$. The functor $\operatorname{Ext}^1(-, \mathbb{Z}_p)$ extracts exactly the $p$-torsion summands. For $\mathbb{R}P^2$, $H_1 = \mathbb{Z}_2$, so $\operatorname{Ext}^1(\mathbb{Z}_2, \mathbb{Z}_2) \cong \mathbb{Z}_2$, producing $H^2(\mathbb{R}P^2; \mathbb{Z}_2) \cong \mathbb{Z}_2$ even though $H_2 = 0$. For the concrete 6-vertex complex above, boundary matrices $d_1 \in \mathbb{Z}^{6 \times 15}$ and $d_2 \in \mathbb{Z}^{15 \times 10}$ satisfy $d_1 d_2 = 0$, $\operatorname{rank}_{\mathbb{Q}}(d_1) = 5$, $\operatorname{rank}_{\mathbb{Q}}(d_2) = 10 \implies \dim H_1(\mathbb{Q}) = 15 - 5 - 10 = 0$, while $\operatorname{rank}_{\mathbb{F}_2}(d_1) = 5$, $\operatorname{rank}_{\mathbb{F}_2}(d_2) = 9 \implies \dim H_1(\mathbb{F}_2) = 15 - 5 - 9 = 1$ and $\dim H_2(\mathbb{F}_2) = 10 - 9 = 1$. The connecting Bockstein homomorphism maps the non-zero generator of $H^1(\mathbb{Z}_2)$ to the fundamental class in $H^2(\mathbb{Z}_2)$, confirming $\beta \ne 0$. $\square$

#### [DEFINITION / PROVEN] Theorem — Discrete Holonomy and Combinatorial Curvature (Claim L7)

Let $G$ be a discrete group or matrix Lie group. A **discrete connection** is a 1-cochain $U \in C^1(K; G)$ assigning group elements to directed 1-simplices, subject to the inversion relation $U([v_j, v_i]) = U([v_i, v_j])^{-1}$.

1. For any oriented 2-simplex $\sigma = [v_0, v_1, v_2]$, the **combinatorial holonomy** is the cyclic product:
   $$
   H(\sigma) = U([v_0, v_1]) \, U([v_1, v_2]) \, U([v_0, v_2])^{-1} \in G.
   $$
2. For abelian gauge group $G = U(1) \cong \mathbb{R}/2\pi\mathbb{Z}$ with edge field $A \in C^1(K; \mathbb{R})$ such that $U(e) = \exp(i A(e))$:
   $$
   H(\sigma) = \exp(i (\delta^1 A)(\sigma)).
   $$
   The **combinatorial curvature 2-cochain** is $F \in C^2(K; \mathbb{R}/2\pi\mathbb{Z})$ defined by:
   $$
   F(\sigma) = (\delta^1 A)(\sigma) \pmod{2\pi}.
   $$
3. The connection is flat ($H(\sigma) = \mathbf{1}$ for all $\sigma$) if and only if $F \equiv 0$, which holds if and only if $[A] \in H^1(K; \mathbb{R}/2\pi\mathbb{Z})$. Thus, the descended closure map $\kappa^1([A]) = F$ is precisely the discrete field strength curvature.

---

### 2.1 — Discrete Mathematical Physics and Combinatorial Conservation Laws

In continuum field theory, gauge theories rely on Lie-algebra valued differential forms and smooth manifolds. On a declared finite complex $K = (V, \Sigma)$, the cohomological split $Q^1 = C^1 / \operatorname{im}(d_0)$ provides an exact, discrete foundation for mathematical physics without invoking continuum limits, differential equations, or unverified field smoothings.

#### [PROVEN, CONDITIONAL] Theorem — Discrete Gauge Orbits as Quotient Moduli (Claim M1)

Let $C^0(K; \mathbb{R})$ represent the vector space of local gauge transformations $\lambda: V \to \mathbb{R}$. A gauge potential $A \in C^1(K; \mathbb{R})$ transforms under a gauge transformation $\lambda$ by:
$$
A \mapsto A' = A + d_0 \lambda, \qquad A'([u, v]) = A([u, v]) + \lambda(v) - \lambda(u).
$$

1. The **physical gauge orbit space** is the quotient of configuration space by local gauge transformations:
   $$
   \mathcal{M}_{\text{gauge}} = C^1(K; \mathbb{R}) / \operatorname{im}(d_0) \equiv Q^1(K).
   $$
2. Any gauge-invariant observable $\mathcal{F}: C^1(K; \mathbb{R}) \to \mathbb{R}$ satisfying $\mathcal{F}(A + d_0 \lambda) = \mathcal{F}(A)$ descends uniquely to a functional $\widetilde{\mathcal{F}}: Q^1(K) \to \mathbb{R}$.
3. In particular, for any 1-cycle $\gamma = \sum_e c_e e \in Z_1(K)$ with $\partial_1 \gamma = 0$, the Wilson loop observable:
   $$
   W_\gamma(A) = \exp\left( i \langle A, \gamma \rangle \right)
   $$
   is strictly gauge-invariant, because $\langle A + d_0 \lambda, \gamma \rangle = \langle A, \gamma \rangle + \langle \lambda, \partial_1 \gamma \rangle = \langle A, \gamma \rangle + 0$.
4. The closure charge $\Gamma_2([A]) = \|d_1 A\|_1$ is strictly gauge-invariant and measures the total magnetic flux mass of the gauge orbit $[A] \in Q^1(K)$.

*Proof.* Follows directly from linear algebra on the cochain spaces: gauge orbits are the affine cosets $A + \operatorname{im}(d_0)$, which form the elements of the quotient space $Q^1(K) = C^1(K)/\operatorname{im}(d_0)$. $\square$

#### [DEFINITION] Discrete Divergence and Gauss Law Constraint (Claim M2)

Equip $C^0(K)$ and $C^1(K)$ with the standard Euclidean inner products $\langle f, g \rangle_0 = \sum_{v \in V} f(v) g(v)$ and $\langle A, B \rangle_1 = \sum_{e \in E} A(e) B(e)$.
The **coboundary adjoint operator** $d_0^*: C^1(K) \to C^0(K)$ is defined by the adjoint identity $\langle d_0^* E, f \rangle_0 = \langle E, d_0 f \rangle_1$ for all $E \in C^1(K)$ and $f \in C^0(K)$.
Explicitly, $d_0^*$ computes the **discrete divergence** of an edge vector field $E \in C^1(K)$ at each vertex $v \in V$:
$$
(d_0^* E)(v) = \sum_{u: (u \to v) \in E} E(u \to v) - \sum_{w: (v \to w) \in E} E(v \to w).
$$
Let $\rho \in C^0(K)$ be a declared static charge distribution. The **discrete Gauss law constraint** is the linear operator equation:
$$
d_0^* E = \rho.
$$

#### [PROVEN] Theorem — Combinatorial Charge Conservation via $d_0 \mathbf{1} = 0$ (Claim M3)

Let $K$ be a finite connected simplicial complex.

1. The constant cochain $\mathbf{1} \in C^0(K)$ defined by $\mathbf{1}(v) = 1$ for all $v \in V$ lies in the kernel of $d_0$:
   $$
   d_0 \mathbf{1} = \mathbf{0} \in C^1(K).
   $$
2. On any closed finite complex, a charge distribution $\rho \in C^0(K)$ admits an electric flux solution $E \in C^1(K)$ to the discrete Gauss law $d_0^* E = \rho$ only if the **total net charge vanishes identically**:
   $$
   \sum_{v \in V} \rho(v) = 0.
   $$
3. In the primal-dual duality theorem (Theorem H1), $\Phi_1([A]) = \max_\psi \{ \langle \psi, A \rangle : \|\psi\|_\infty \le 1, \ d_0^* \psi = 0 \}$. The feasible dual witness set consists precisely of the **divergence-free electric flux configurations** (sourceless fields satisfying the homogeneous Gauss law $d_0^* \psi = 0$).

*Proof.*

1. For any directed edge $e = (u \to v)$:
   $$
   (d_0 \mathbf{1})(e) = \mathbf{1}(v) - \mathbf{1}(u) = 1 - 1 = 0.
   $$
   Thus $d_0 \mathbf{1} = \mathbf{0}$.
2. If $d_0^* E = \rho$, taking the inner product with $\mathbf{1}$:
   $$
   \sum_{v \in V} \rho(v) = \langle \mathbf{1}, \rho \rangle_0 = \langle \mathbf{1}, d_0^* E \rangle_0 = \langle d_0 \mathbf{1}, E \rangle_1 = \langle \mathbf{0}, E \rangle_1 = 0.
   $$
   This is an exact algebraic identity holding on any finite complex, without requiring continuous divergence theorems.
3. The constraint $d_0^* \psi = 0$ in the dual problem is the formal transpose condition defining $\ker(d_0^*)$, which is identical to the homogeneous discrete Gauss law. $\square$

#### [PROVEN] Theorem — Discrete Bianchi Identity and Absence of Monopoles (Claim M4)

Let $K$ be a finite 3-complex containing 3-simplices $\tau = [v_0, v_1, v_2, v_3] \in \Sigma_3$. Let $A \in C^1(K)$ be an arbitrary gauge potential, and let $F = d_1 A \in C^2(K)$ be the discrete curvature 2-cochain.

1. The **discrete Bianchi identity** holds identically in $C^3(K)$:
   $$
   d_2 F = d_2 (d_1 A) \equiv 0.
   $$
2. *Combinatorial Interpretation:* The boundary of any 3-simplex $\tau$ consists of four oriented 2-faces: $\partial_3 \tau = \sigma_0 - \sigma_1 + \sigma_2 - \sigma_3$. The total signed magnetic flux exiting the boundary of any 3-cell vanishes identically:
   $$
   \sum_{i=0}^3 (-1)^i F([v_0, \dots, \widehat{v_i}, \dots, v_3]) = 0.
   $$
   Consequently, exact cochain gauge connections possess zero discrete magnetic monopoles.

*Proof.* Follows directly from the coboundary nilpotency $d_2 \circ d_1 = 0$ established in Theorem L2: $\langle d_2 F, \tau \rangle = \langle d_2(d_1 A), \tau \rangle = \langle A, \partial_2(\partial_3 \tau) \rangle = \langle A, 0 \rangle = 0$. $\square$

#### [PROVEN] Theorem — Combinatorial Continuity Equation and Discrete Noether Laws (Claim M5)

Let discrete time be indexed by integers $t \in \mathbb{Z}$. Consider a time-dependent charge distribution $\rho_t \in C^0(K)$ and a current cochain $J_t \in C^1(K)$.

1. The **discrete continuity equation** is:
   $$
   \rho_{t+1}(v) - \rho_t(v) + (d_0^* J_t)(v) = 0 \quad \forall v \in V.
   $$
2. The total mass $M_t = \sum_{v \in V} \rho_t(v)$ is an exact conserved quantity across all discrete clock steps:
   $$
   M_{t+1} = M_t \quad \forall t \in \mathbb{Z},
   $$
   without taking any continuous time limit $\Delta t \to 0$.
3. *Discrete Noether Correspondence (Commuting Invariant Projection):* Let $\operatorname{Aut}(K)$ be the finite group of simplicial automorphisms $\pi: K \to K$ commuting with boundary operators: $\pi \circ \partial_k = \partial_k \circ \pi$. If an evaluation cost functional $\mathcal{J}: C^k(K) \to \mathbb{R}$ is invariant under an automorphism subgroup $H \le \operatorname{Aut}(K)$ ($\mathcal{J}(\pi^* \psi) = \mathcal{J}(\psi)$ for all $\pi \in H$), then the projection onto the $H$-invariant cochain subspace:
   $$
   P_H(\psi) = \frac{1}{|H|} \sum_{\pi \in H} \pi^* \psi
   $$
   commutes with any $H$-equivariant discrete update map $T: C^k(K) \to C^k(K)$ (satisfying $T \circ \pi^* = \pi^* \circ T$ for all $\pi \in H$):
   $$
   P_H(T(\psi)) = T(P_H(\psi)).
   $$
   Consequently, the $H$-invariant subspace $C^k(K)^H = \operatorname{im}(P_H)$ is invariant under the dynamics ($T(C^k(K)^H) \subseteq C^k(K)^H$). The projected quantity $P_H(\psi)$ is strictly conserved under updates ($P_H(T\psi) = P_H(\psi)$) when the update rule leaves the projected component stationary ($P_H \circ T = P_H$), as in normalized gauge projections or Hamiltonian flows.

*Proof.*
Summing the discrete continuity equation over all vertices:
$$
M_{t+1} - M_t = \sum_{v \in V} (\rho_{t+1}(v) - \rho_t(v)) = -\sum_{v \in V} (d_0^* J_t)(v) = -\langle \mathbf{1}, d_0^* J_t \rangle_0 = -\langle d_0 \mathbf{1}, J_t \rangle_1 = 0,
$$
since $d_0 \mathbf{1} = \mathbf{0}$. For the Noether correspondence, if an update rule $T: C^k \to C^k$ commutes with all $\pi \in H$ ($\pi^* \circ T = T \circ \pi^*$), then:
$$
P_H(T(\psi)) = \frac{1}{|H|}\sum_{\pi \in H} \pi^*(T(\psi)) = \frac{1}{|H|}\sum_{\pi \in H} T(\pi^* \psi) = T\left(\frac{1}{|H|}\sum_{\pi \in H} \pi^* \psi\right) = T(P_H(\psi)),
$$
proving that $P_H$ and $T$ commute and that $C^k(K)^H$ is a stable invariant subspace. If additionally $P_H \circ T = P_H$, then $P_H(T\psi) = P_H(\psi)$ identically. $\square$

---

### 2.2 — Finite Quantum Obstruction Calculus and Non-Commutative ℓ¹ Structure

While the scalar obstruction calculus operates over abelian coefficient groups ($\mathbb{R}, \mathbb{Q}, \mathbb{Z}_p$), quantum evaluation systems introduce non-commutative matrix algebras, projective representations, and trace-norm projections. Here we formalize the finite quantum obstruction calculus, establishing its exact non-commutative Fenchel duality and proving that quantum observer channels satisfy non-commutative observer passivity.

#### [DEFINITION] Local Matrix Algebras and Bundles of Quantum Observables (Claim N1)

Let $K = (V, E)$ be a finite evaluation graph.

1. To each vertex $v \in V$, associate a finite-dimensional complex Hilbert space $\mathcal{H}_v \cong \mathbb{C}^{d_v}$ with dimension $d_v < \infty$.
2. The **local observable algebra** at $v$ is the matrix $C^*$-algebra $\mathcal{A}_v = \mathcal{B}(\mathcal{H}_v) = M_{d_v}(\mathbb{C})$.
3. The **quantum state space** at $v$ is the convex set of density matrices:
   $$
   \mathcal{S}(\mathcal{H}_v) = \{ \rho \in \mathcal{A}_v : \rho \ge 0, \ \operatorname{Tr}(\rho) = 1 \}.
   $$
4. A **directed quantum channel** on an edge $e = (u \to v)$ is a completely positive, trace-preserving (CPTP) linear map $\mathcal{E}_e: \mathcal{B}(\mathcal{H}_u) \to \mathcal{B}(\mathcal{H}_v)$, satisfying $\operatorname{Tr}(\mathcal{E}_e(X)) = \operatorname{Tr}(X)$ for all $X \in \mathcal{B}(\mathcal{H}_u)$.

#### [PROVEN, CONDITIONAL] Theorem — Quantum Phase 2-Cocycles and Klein-4 Pauli Obstruction (Claim N2)

Let $G$ be a finite discrete symmetry group acting projectively on a Hilbert space $\mathcal{H}$.

1. A **projective unitary representation** of $G$ is a mapping $U: G \to \mathcal{U}(\mathcal{H})$ such that:
   $$
   U(g) U(h) = \omega(g, h) U(gh) \quad \forall g, h \in G,
   $$
   where $\omega: G \times G \to U(1)$ is a phase function.
2. Associativity of operator multiplication $(U(g) U(h)) U(k) = U(g) (U(h) U(k))$ forces $\omega$ to satisfy the **group 2-cocycle identity**:
   $$
   \omega(g, h) \, \omega(gh, k) = \omega(g, hk) \, \omega(h, k) \quad \forall g, h, k \in G.
   $$
3. A local re-phasing of basis vectors $U(g) \mapsto \lambda(g) U(g)$ with $\lambda: G \to U(1)$ transforms $\omega$ by the coboundary:
   $$
   \omega'(g, h) = \omega(g, h) \frac{\lambda(g) \lambda(h)}{\lambda(gh)} = \omega(g, h) (\delta^1 \lambda)(g, h).
   $$
4. The cohomology class $[\omega] \in H^2(G; U(1))$ is the **quantum phase obstruction**. Linear representation lifting is possible if and only if $[\omega] = 0$.
5. **Finite Witness (Klein Four-Group Pauli Obstruction):**
   Let $G = \mathbb{Z}_2 \times \mathbb{Z}_2 = \{e, x, z, xz\}$. The group cohomology is $H^2(\mathbb{Z}_2 \times \mathbb{Z}_2; U(1)) \cong \mathbb{Z}_2$.
   On $\mathcal{H} = \mathbb{C}^2$, define the projective representation via Pauli matrices:
   $$
   U(x) = \sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \quad U(z) = \sigma_z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}, \quad U(xz) = i \sigma_x \sigma_z = \sigma_y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}, \quad U(e) = I_2.
   $$
   Since $\sigma_x \sigma_z = -\sigma_z \sigma_x = -i \sigma_y = -U(xz)$ and $\sigma_z \sigma_x = i \sigma_y = U(xz)$, the phases are $\omega(x, z) = -1$ (or $-i$ under standard projective conventions) and $\omega(z, x) = 1$ (or $i$), yielding the gauge-invariant phase ratio:
   $$
   \frac{\omega(x, z)}{\omega(z, x)} = \frac{U(x) U(z) U(xz)^{-1}}{U(z) U(x) U(xz)^{-1}} = -1.
   $$
   Under any 1-coboundary re-phasing $\lambda$, $(\delta^1 \lambda)(x, z) = (\delta^1 \lambda)(z, x)$ because $G$ is abelian ($xz = zx$). Thus the phase ratio $\frac{\omega'(x, z)}{\omega'(z, x)} = \frac{\omega(x, z)}{\omega(z, x)} = -1$ is strictly gauge-invariant, proving $[\omega] \ne 0 \in H^2(\mathbb{Z}_2 \times \mathbb{Z}_2; U(1))$. This establishes an exact, finite-dimensional non-zero quantum obstruction witness.

*Proof.* The 2-cocycle condition follows from associativity:
$$
(U(g) U(h)) U(k) = \omega(g, h) U(gh) U(k) = \omega(g, h) \omega(gh, k) U(ghk),
$$
while
$$
U(g) (U(h) U(k)) = \omega(h, k) U(g) U(hk) = \omega(h, k) \omega(g, hk) U(ghk).
$$
Equating the two yields the cocycle equation. For the Pauli representation, any linear re-phasing $U'(g) = \lambda(g) U(g)$ would require $U'(x) U'(z) = U'(xz) = U'(z) U'(x)$, but $\sigma_x \sigma_z = -\sigma_z \sigma_x \ne \sigma_z \sigma_x$. Thus no scalar re-phasing can eliminate the negative sign, certifying $[\omega] \ne 0$. $\square$

#### [PROVEN, CONDITIONAL] Theorem — Schatten-1 Trace-Norm Oblique Projections & Dual Witness Certificates (Claim N3)

On the matrix algebra $M_d(\mathbb{C})$, the non-commutative analogue of the $\ell^1$ norm is the **Schatten-1 (trace) norm**:
$$
\|A\|_1 = \operatorname{Tr}|A| = \operatorname{Tr}\sqrt{A^\dagger A} = \sum_{i=1}^d \sigma_i(A),
$$
where $\sigma_i(A)$ are the singular values of $A$. The dual norm is the Schatten-$\infty$ (operator) norm:
$$
\|W\|_\infty = \sup_{\|\psi\|=1} \|W \psi\| = \sigma_1(W).
$$
Let $V \subset M_d(\mathbb{C})$ be a closed (real or complex) linear subspace of variation operators (such as the tangent space $V = T_\rho \mathcal{M}$ of a smooth submanifold of states $\mathcal{M}$ at a regular point $\rho$, or the subspace of traceless Hermitian operators), and let $L \in M_d(\mathbb{C})$ be a target or perturbed operator.

1. The **trace-norm oblique projection set** is the non-empty, convex set of minimizers:
   $$
   P_V^{\|\cdot\|_1}(L) = \arg\min_{X \in V} \|X - L\|_1.
   $$
   Because the trace norm is convex but not strictly convex, minimizers need not be unique; any selection $X^* \in P_V^{\|\cdot\|_1}(L)$ defines an optimal residual operator $Q = L - X^*$.
2. Optimality of any selected minimizer $X^*$ is certified by a **dual witness matrix** $W \in \partial \|\cdot\|_1(Q)$ satisfying:
   $$
   \|W\|_\infty \le 1, \qquad \operatorname{Re}\operatorname{Tr}(W^\dagger Q) = \|Q\|_1, \qquad \operatorname{Re}\operatorname{Tr}(W^\dagger X) = 0 \quad \forall X \in V.
   $$
   (When $V$ is a complex linear subspace, $\operatorname{Tr}(W^\dagger X) = 0$ holds for all $X \in V$.)
3. Explicitly, if $Q$ has singular value decomposition $Q = U \Sigma V^\dagger$ with $\Sigma = \operatorname{diag}(\sigma_1, \dots, \sigma_r, 0, \dots, 0)$, the subdifferential of the trace norm is:
   $$
   \partial \|Q\|_1 = \{ U V^\dagger + P_{U^\perp} M P_{V^\perp} : M \in M_d(\mathbb{C}), \ \|M\|_\infty \le 1 \}.
   $$
4. The non-commutative primal–dual Fenchel duality holds with zero duality gap:
   $$
   \Phi_1([L]) = \inf_{X \in V} \|L - X\|_1 = \max_{W \in V^\perp, \|W\|_\infty \le 1} \operatorname{Re}\operatorname{Tr}(W^\dagger L).
   $$

*Proof.* The trace norm $\|\cdot\|_1$ is continuous, convex, and coercive on the finite-dimensional Banach space $M_d(\mathbb{C})$. Since $V$ is a closed linear subspace, the infimum $\inf_{X \in V} \|L - X\|_1$ is attained on a compact non-empty subset $P_V^{\|\cdot\|_1}(L)$. By Fenchel-Rockafellar strong duality on finite-dimensional spaces equipped with the real inner product $\langle A, B \rangle_{\mathbb{R}} = \operatorname{Re}\operatorname{Tr}(A^\dagger B)$:
$$
\inf_{X \in V} \|L - X\|_1 = \max_{W \in V^\perp, \|W\|_\infty \le 1} \operatorname{Re}\operatorname{Tr}(W^\dagger L).
$$
The maximum is attained by any matrix $W$ in the subdifferential $\partial \|\cdot\|_1(Q)$ that lies in the annihilator $V^\perp = \{ W : \operatorname{Re}\operatorname{Tr}(W^\dagger X) = 0 \ \forall X \in V \}$. For any $W = U V^\dagger + P_{U^\perp} M P_{V^\perp} \in \partial \|Q\|_1$, $\operatorname{Tr}(W^\dagger Q) = \operatorname{Tr}(V U^\dagger U \Sigma V^\dagger) = \operatorname{Tr}(V \Sigma V^\dagger) = \operatorname{Tr}(\Sigma) = \|Q\|_1$, so $\operatorname{Re}\operatorname{Tr}(W^\dagger Q) = \|Q\|_1$. The orthogonality condition ensures zero duality gap, completing the certificate. $\square$

#### [PROVEN] Theorem — Quantum Observer Passivity (Ruskai Trace-Distance Contractivity) (Claim N4)

Let $\mathcal{E}: \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{H}')$ be any completely positive, trace-preserving (CPTP) quantum channel.
For any two density matrices $\rho, \sigma \in \mathcal{S}(\mathcal{H})$:
$$
\|\mathcal{E}(\rho) - \mathcal{E}(\sigma)\|_1 \le \|\rho - \sigma\|_1.
$$
Consequently, CPTP channels satisfy exact **quantum observer passivity**: quantum measurement, coarse-graining, and environmental decoherence can never increase the distinguishability obstruction between quantum states.

*Proof.* Let $\Delta = \rho - \sigma$. Since $\rho$ and $\sigma$ are Hermitian, $\Delta$ is Hermitian with $\operatorname{Tr}(\Delta) = \operatorname{Tr}(\rho) - \operatorname{Tr}(\sigma) = 1 - 1 = 0$.
By the spectral theorem, decompose $\Delta = P - Q$ into its orthogonal positive and negative spectral components, where $P, Q \ge 0$ and $P Q = 0$.
Then $|\Delta| = P + Q$, so:
$$
\|\Delta\|_1 = \operatorname{Tr}(P) + \operatorname{Tr}(Q).
$$
Since $\operatorname{Tr}(\Delta) = \operatorname{Tr}(P) - \operatorname{Tr}(Q) = 0$, we have $\operatorname{Tr}(P) = \operatorname{Tr}(Q) = \frac{1}{2}\|\rho - \sigma\|_1$.
Applying the linear CPTP map $\mathcal{E}$:
$$
\mathcal{E}(\rho) - \mathcal{E}(\sigma) = \mathcal{E}(\Delta) = \mathcal{E}(P) - \mathcal{E}(Q).
$$
Because $\mathcal{E}$ is completely positive and $P, Q \ge 0$, we have $\mathcal{E}(P) \ge 0$ and $\mathcal{E}(Q) \ge 0$.
Because $\mathcal{E}$ is trace-preserving:
$$
\operatorname{Tr}(\mathcal{E}(P)) = \operatorname{Tr}(P), \qquad \operatorname{Tr}(\mathcal{E}(Q)) = \operatorname{Tr}(Q).
$$
By the triangle inequality for the trace norm:
$$
\|\mathcal{E}(\rho) - \mathcal{E}(\sigma)\|_1 = \|\mathcal{E}(P) - \mathcal{E}(Q)\|_1 \le \|\mathcal{E}(P)\|_1 + \|\mathcal{E}(Q)\|_1.
$$
Since $\mathcal{E}(P) \ge 0$ and $\mathcal{E}(Q) \ge 0$, their trace norms equal their traces:
$$
\|\mathcal{E}(P)\|_1 + \|\mathcal{E}(Q)\|_1 = \operatorname{Tr}(\mathcal{E}(P)) + \operatorname{Tr}(\mathcal{E}(Q)) = \operatorname{Tr}(P) + \operatorname{Tr}(Q) = \|\rho - \sigma\|_1.
$$
Combining these steps yields $\|\mathcal{E}(\rho) - \mathcal{E}(\sigma)\|_1 \le \|\rho - \sigma\|_1$. $\square$

---

### 2.3 — Adversarial Boundary Adjudication: Stress Tests and Scope Delimitation

To ensure that extensions of the finite obstruction calculus maintain uncompromising mathematical integrity, every proposed definition, theorem, and physical analogy in this paper was subjected to a four-tier **Adversarial Boundary Adjudication Protocol** (governed by the formal dialectical boundary contract and recorded in the formal adjudication table in Section 2.3).

```text
┌─────────────────────────────────────────────────────────────────────────┐
│                    TIER 1: Candidate Generation                         │
│  - Formulates candidate structural extensions and algebraic analogies.  │
│  - Proposes candidate generalizations across topology, gauge, and QM.   │
└────────────────────────────────────┬────────────────────────────────────┘
                                     │ Proposal Packet
                                     ▼
┌─────────────────────────────────────────────────────────────────────────┐
│                    TIER 2: Adversarial Counter-Analysis                 │
│  - Probes edge cases, boundary failures, torsion traps, and anomalies.  │
│  - Detects undeclared continuum assumptions, leaks, and missing lemmas. │
└────────────────────────────────────┬────────────────────────────────────┘
                                     │ Counter-Analysis Dossier
                                     ▼
┌─────────────────────────────────────────────────────────────────────────┐
│                    TIER 3: Scope Delimitation & Verdict                 │
│  - Applies the strict Claim Hygiene Firewall and non-claim boundaries. │
│  - Verdicts: PASS (with scope bounds) or REJECT (with obstruction cite).│
└────────────────────────────────────┬────────────────────────────────────┘
                                     │ Certified Scoping Rule
                                     ▼
┌─────────────────────────────────────────────────────────────────────────┐
│                    TIER 4: Formal Verification & Proof                  │
│  - First-principles mathematical proofs under declared hypotheses.      │
│  - Standalone Lean 4 formalization (0 sorry, permitted kernel axioms).  │
│  - Deterministic Python solver & invasive fault injection suite.        │
└─────────────────────────────────────────────────────────────────────────┘
```

#### [FRAMEWORK] The Four-Tier Boundary Architecture (Claim P1)

1. **Tier 1 (Candidate Generation):** Proposes candidate structural extensions, exploring whether degree-1 diagnostics can be generalized to higher dimensions, continuum fields, operator algebras, or reflective completions.
2. **Tier 2 (Adversarial Counter-Analysis):** Systematically interrogates candidate proposals against potential failure modes: non-separated topological quotients, torsion in non-orientable complexes, boundary current leaks in non-closed graphs, Gleason theorem failures on discrete state spaces, and gaps in categorical universal properties.
3. **Tier 3 (Scope Delimitation & Verdict):** Issues definitive scoping boundaries enforcing the Claim Hygiene Rule. Strips ungrounded continuum extrapolations, quarantines speculative physics, and bounds valid claims strictly within their declared discrete or algebraic domains.
4. **Tier 4 (Formal Verification & Proof):** Constructs rigorous, step-complete proofs for approved discrete theorems, verified through mechanized Lean 4 modules and exact rational Python test suites.

---

#### [ADJUDICATION MATRIX] Boundary Stress Tests and Formal Scoping Receipts

The four formal adjudication bouts that established the boundaries of Sections §2.0–§2.2 and §1.9 are summarized below:

| Bout / ID | Proposed Structural Extension (Candidate Hypothesis) | Adversarial Counter-Analysis (Topological / Algebraic Obstruction) | Formal Adjudication Verdict & Scoping Rule | Established Discrete Theorem / Status |
| :--- | :--- | :--- | :--- | :--- |
| **Bout 1 (Claim P2)** | **Higher-degree & Continuum Cohomology:** Extend $Q^k = C^k / \operatorname{im}(\delta^{k-1})$ to arbitrary topological manifolds with continuous de Rham differential forms and claim universal Poincaré duality. | **Non-separated quotients & torsion traps:** On general infinite manifolds, $\operatorname{im}(d)$ is not closed in non-reflexive topologies, yielding non-separated quotients where $\Phi_k$ is rarely attained without compactness. On discrete non-orientable spaces (e.g. 6-vertex triangulation of $\mathbb{R}P^2$), rational solvers miss integral 2-torsion ($H^2(\mathbb{R}P^2; \mathbb{Q}) = 0$ while $H^2(\mathbb{R}P^2; \mathbb{Z}) \cong \mathbb{Z}_2$), collapsing cell filling unless the Bockstein homomorphism is included. | **PASS WITH RESTRICTIONS:** Continuous de Rham manifolds and universal duality are rejected. The calculus is strictly restricted to declared **finite abstract simplicial complexes** $K = (V, \Sigma)$ over fields and finite cyclic groups $\mathbb{Z}_p$. The degree-$k$ exact sequence $0 \to H^k \to Q^k \to \operatorname{im}(\delta^k) \to 0$ is proved constructively. | **Theorems L1–L7 Approved:**• Simplicial coboundary nilpotency $\delta^{k+1} \delta^k = 0$ (L2)• Degree-$k$ exact sequence (L4)• Generalized Theorem E bounds (L5)• Universal Coefficient Theorem & $\mathbb{R}P^2$ torsion witness (L6)• Combinatorial curvature $F = \delta^1 A$ (L7). |
| **Bout 2 (Claim P3)** | **Continuum Electrodynamics & Spacetime:** Declare $d_0^*$ to be divergence and $d_1 A = F$ the magnetic field, claiming that $Q^1$ derives Maxwell's PDEs, Lorentz metrics, and continuous spacetime physics. | **Continuum category error & boundary current leaks:** Graphs possess no Lorentz metric, no continuous wave equation, and no speed of light. On open graphs with sinks, the sum $\sum_v (d_0^* E)(v)$ does not vanish, leaking boundary current. Charge conservation $\langle \mathbf{1}, d_0^* E \rangle = 0$ holds algebraically if and only if $d_0 \mathbf{1} = 0$ on a closed complex. | **REJECT OVERREACH / STRIP HYPE:** All claims of continuous PDEs, Lorentz spacetime, and physical Maxwell derivations are excised. The valid domain is restricted strictly to combinatorial discrete gauge theory where conservation laws follow algebraically from coboundary nilpotency and constant-potential nullity. | **Theorems M1–M5 Approved:**• Gauge orbit moduli $\mathcal{M}_{\text{gauge}} \equiv Q^1$ (M1)• Discrete Gauss law $d_0^* E = \rho$ (M2)• Charge conservation via $d_0 \mathbf{1} = 0$ (M3)• Discrete Bianchi identity $d_2(d_1 A) \equiv 0$ & monopole absence (M4)• Discrete mass continuity & Noether invariants (M5). |
| **Bout 3 (Claim P4)** | **Quantum State Derivation & Born Rule:** Assign vertex Hilbert spaces $\mathbb{C}^d$ and claim that minimizing quotient residual mass $\Phi_1([h])$ derives the Born rule $P(x) = |\psi(x)|^2$ and continuous Schrödinger dynamics. | **Gleason topological failure & operator non-commutativity:** Gleason's theorem fails over discrete or cyclotomic fields without continuous angle measures. Quantum observables form non-commutative matrix algebras where classical $\ell^1$ vector sums violate unitary invariance. Coarse-graining requires completely positive trace-preserving (CPTP) channels, not classical linear projections. | **REJECT OVERREACH / QUARANTINE:** Derivation of the Born rule and continuous Schrödinger equations is placed into the `NOT CLAIMED` box. The mathematical framework is scoped to non-commutative operator algebras on finite-dimensional Hilbert spaces using Schatten-1 trace norms and CPTP contractivity. | **Theorems N1–N4 Approved:**• Local matrix algebras $\mathcal{B}(\mathcal{H}_v)$ (N1)• Quantum phase 2-cocycles in $H^2(G; U(1))$ & Klein-4 Pauli obstruction on $\mathbb{C}^2$ (N2)• Schatten-1 trace-norm projections & Fenchel operator certificates $\|W\|_\infty \le 1$ (N3)• Quantum observer passivity via Ruskai CPTP trace-distance contractivity (N4). |
| **Bout 4 (S6 Audit)** | **Universal Reflection Adjunction:** Declare Conjecture K2 (Conditional Reflection) to be an unconditional proven theorem, claiming that every admissible category of evaluation systems admits a left adjoint reflector into congruence-complete models. | **Unproved increment initiality:** Step 6 of Conjecture K2 assumes that the minimal constructor increment $\eta_n: S_n \to S_{n+1}$ of a licensed lift is initial among all increments resolving witness $w$. Without proving initiality (Lemma S6 / PL-000-1), two distinct lift contracts could produce non-isomorphic minimal completions, or factorizations might fail. | **REJECT UNPROVED UPGRADE:** Conjectures are not promoted without proof. Conjecture K2 remains strictly labeled `[CONJECTURE, CONDITIONAL]` pending the formal resolution of Lemma S6. Honesty outranks apparent completeness. | **Conjecture K2 & Lemma S6 Preserved:**• Conjecture K2 maintained as `[CONJECTURE, CONDITIONAL]` (§1.9)• Lemma S6 isolated as an open research obligation (PL-000-1)• Idempotent closure monad maintained as conditional. |

---

### 2.4 — Summary: What Is Derived, What Is Extended, and What Is Injected

#### DERIVED WITHIN STATED ASSUMPTIONS

Primitive Difference in the GTOC root sense is not the scalar subtraction formula. The subtraction formula is a finite scalar presentation of a declared comparison after carrier, orientation, codomain, repair class, observer gauge, and terminal boundary have been supplied.

| Structure | Source |
| ----------- | -------- |
| Scalar specialization of the declared local comparison: D(x,y)=y−x | Antisymmetry + linearity + faithfulness on ℝ |
| Positive obstruction can occur | Existence of non-exact observed edge fields; Lawvere traces supply one possible instrumentation source |
| Evaluation Preorder P | Reflexive-transitive closure of directed comparison |
| Simplicial structure from P | Chosen nerve/simplicial thickening of the preorder |
| Cochain complex C⁰ → C¹ → C² | Simplicial structure + coboundary |
| d₁ ∘ d₀ = 0 | Antisymmetry of D + simplicial identities |
| Decomposition δ = d₀f* + h₁ when attained | Quotient norm plus attainment assumptions |
| Additive geometric aggregation $J(\delta) = \sum j_e$ | Disjoint additivity / RE plus decomposability and regularity |
| Maximal-symmetry local gauge endpoint | Maximal bounded-linear functoriality constraint |
| Dual representation Φ = max ⟨φ,δ⟩ | LP strong duality on finite linear programs |
| ker(Bᵀ) = observable circulation space | Algebraic transpose-divergence constraint |
| Observer passivity / no-creation (O1) | Induced quotient norm on finite-dim spaces |
| Witness erasure bounds (O2) | Observer quotient + profile compatibility |
| Observer poset (O4), declared finite family | Kernel ordering of a *declared finite* observer family (not of all observers) |
| Grammar resolution bound (O6) | Finite report map $r:Q^1\to\mathcal G$ + pigeonhole principle |
| Witness-rank invariance | Linear independence in $Q^1$; matroid rank |
| Reflective completion (conditional) | H1–H5 + initiality of licensed lifts (Conjecture K2) |
| Idempotent closure monad | Fully faithful inclusion + adjunction (conditional on S6 / Conditional Reflection) |
| Lift contract soundness | Terminal tag + replayability |
| Homotopy obstruction $\Theta(x;a,b)$ | Context action + profile map on nerve paths |
| Well-founded descent / termination | Finite signature $\mu$ on finite well-founded order |
| Arbitrary degree-$k$ complex & $\delta^{k+1} \delta^k = 0$ | Finite abstract simplicial complex boundary sign cancellation (§2.0, Claim L2) |
| Degree-$k$ exact sequence $0 \to H^k \to Q^k \to \operatorname{im}(\delta^k) \to 0$ | Modular quotient and kernel/image duality (§2.0, Claim L4) |
| Generalized Theorem E ($R_{cl}^{(k)} \le \|\delta^k\|_{1 \to 1}$) | Bounded linear operator norm on finite quotient residuals (§2.0, Claim L5) |
| Discrete torsion mod $p$ & Bockstein $\beta$ | Universal Coefficient Theorem over $\mathbb{Z}_p$ on finite non-orientable complexes (§2.0, Claim L6) |
| Discrete holonomy & curvature $F = \delta^1 A$ | Combinatorial path product and descended closure map $\kappa^1([A]) = F$ (§2.0, Claim L7) |
| Physical gauge orbit space $\mathcal{M}_{\text{gauge}} \equiv Q^1$ | Affine cosets modulo exact coboundary shifts $d_0 \lambda$ (§2.1, Claim M1) |
| Discrete Gauss law $d_0^* E = \rho$ & Charge conservation | Adjoint divergence and algebraic boundary identity $d_0 \mathbf{1} = 0$ (§2.1, Claims M2–M3) |
| Discrete Bianchi identity $d_2 F = 0$ & Monopole absence | Coboundary nilpotency $d_2 \circ d_1 = 0$ on finite 3-complexes (§2.1, Claim M4) |
| Discrete continuity & Noether invariants | Graph divergence transpose and simplicial automorphism projections (§2.1, Claim M5) |
| Local matrix algebras & observables $\mathcal{B}(\mathcal{H}_v)$ | Finite-dimensional matrix bundles over graph vertices (§2.2, Claim N1) |
| Quantum phase cocycle $[\omega] \in H^2(G; U(1))$ | Projective associativity and Pauli anticommutation witness (§2.2, Claim N2) |
| Schatten-1 trace-norm oblique projections | Non-commutative Fenchel duality and subdifferential witness $W$ (§2.2, Claim N3) |
| Quantum observer passivity / CPTP contractivity | Jordan-Hahn spectral decomposition and trace preservation (§2.2, Claim N4) |
| Adversarial boundary adjudication architecture | Four-tier dialectic enforcing truth firewall and claim hygiene (§2.3, Claims P1–P4) |

#### FORMALIZATION LEDGER — COMPILED LEAN ANCHORS AND OPEN BOUNDARY

Formalization-status firewall:
The Lean modules, now namespaces of [8.1.CodaPrimitiveAxiomatics.lean](lean4/Coda/Prim/Axiomatics.lean), support this paper's finite-core claims. They do not, by themselves, discharge PL-GTOC obligations or GTLA authority claims. A PL-GTOC or GTLA status change requires an explicit theorem-ledger mapping, hypotheses check, build receipt, axiom/sorry audit, and adversary acceptance.

The finite degree-1 core is not a future proof queue. It is EMBED-strength finite obstruction calculus with compiled Lean 4 kernel lemmas verified under `v4.34.0-rc1`:

* **`TriangleReplay.lean`:** exact triangle replay, $d_1 d_0 = 0$ fixture, dual witness certification, and $R_{cl} = 1$ saturation.
* **`KappaWellDefined.lean`:** descended closure $\kappa^1$ well-definedness on quotient cosets.
* **`ExactSequence.lean`:** kernel and range exactness by construction at the intermediate step.
* **`ClosureRatioBound.lean`:** discrete arithmetic bound on closure ratio ($a/b \le c$ given $a \le c \cdot b$).
* **`ObserverPassivity.lean`:** packaged observer passivity inequality and contrapositive non-creation premise.
* **`ObserverFamilyPoset.lean`:** observer kernel preorder and kernel-equivalence relation for finite observer families.
* **`GrammarBound.lean`:** finite cardinality pigeonhole and collision bounds for bounded-capacity observers.
* **`ConstructorIncrement.lean`:** confluent increment initiality and factorization under explicit surjectivity/congruence hypotheses, with unconstrained initiality counterexample.
* **`Core.lean`:** root aggregation module importing and compiling all 8 constituent modules with zero sorries and standard foundational axioms (`propext`, `Quot.sound`, `Classical.choice`).

The remaining open or out-of-scope material begins above that finite core:

* **S5 — Component-independence for Theorem F (PL-000-2).** Discharged conditionally under the isolated Component-Independence Axiom, Range Richness for $J$, and Aczél's general associativity theorem (1966, §5.1.1).
* **S6 — Initiality-to-reflection (PL-000-1).** Conditional Reflection remains strictly [CONJECTURE, CONDITIONAL] pending Lemma S6; algorithmic morphism search (`code/prim/search_s6_countermodel.py`) establishes that naive increment maps $\eta$ fail to form $\operatorname{Raw}^{\mathrm{adm}}$ morphisms, confirming that minimal constructor initiality is sensitive to the category definition and remains an open conjecture (Lemma S6 / PL-000-1).
* **Derived-category or quasi-isomorphism upgrade:** out of scope.
* **Full higher-degree $Q^n/H^n$ theory:** out of scope for the finite degree-1 core of Paper 000; treated as finite extension in §2.0.
* **Gromov seminorm / bounded cohomology beyond the degree-1 witness:** out of scope.
* **Cup-product or multiplicative structure:** out of scope.
* **Authority transfer / role coordination:** out of scope; terminal routing is non-authoritative, and any bounded promotion belongs to a separate external authenticated human decision.
* **Global transport coherence:** out of scope for Paper 000.

The former S1 obligation migrated to Paper 002 with the $M$-taxonomy canonicalization. S2 and S3 are discharged inline; S4 is discharged inline and mechanized by `ObserverFamilyPoset.lean`; S7 is discharged by `TriangleReplay.lean` and the green `Lean replay PaperFOC000` recorded in the global proof ledger.

#### INJECTED (explicit assumptions and bounds)

| Structure | When Injected |
| ----------- | -------------- |
| Scalar carrier (ℝ) | §1.0 — for D = y − x specifically |
| Banach stalk F(x) | §1.5 → Paper 002 (canonical) — for structured observations |
| Cartesian closure (for Lawvere) | §1.1 — required for diagonal mapping cost |
| Edge-decomposable aggregation | §1.4 — needed to obtain $\ell^1$ over edges |
| Separated quotient / closed $\operatorname{im}(d_0)$ | §1.3 — needed for $\Phi_1([h])=0 \iff [h]=0 |
| Attainment of $\inf_f$ as a minimum | finite-dimensionality or closedness/proximinality assumptions |
| Dold-Kan comparison | requires free-module functor, normalized chains, dualization, and finite truncation |
| Finite context category $\mathcal C$ | §1.8 — for contextual congruence |
| Admissibility hypotheses H1–H5 | §1.9 — for reflective completion |
| Finite abstract simplicial carrier | §2.0 — for degree-$k$ cochains and coboundaries |
| Finite field coefficients $\mathbb{Z}_p$ | §2.0 — for discrete torsion diagnostics |
| Local Hilbert spaces $\mathbb{C}^{d_v}$ | §2.2 — for finite-dimensional quantum matrix bundles |

#### NOT CLAIMED

```text
* Full continuous quantum field theory or smooth differential forms from obstruction calculus
* Born rule ($P = |\psi|^2$) or continuous Schrödinger equations from Φ directly
* Lorentz invariance, continuous spacetime manifolds, or physical coupling constants
* Derivation of the Standard Model gauge group $SU(3) \times SU(2) \times U(1)$ from graph Laplacians
* Universal applicability beyond finite combinatorial carriers and finite-dimensional matrix algebras
* Direct identity between the simplicial set nerve $N(P)$ and a Dold-Kan simplicial module
* Finite grammar reports with unlimited observer resolution
* Transport pentagon / triangle coherence for representation changes
* Role non-impersonation or Kleisli authority coordination for the full Omega Tower
* Composition-level $Q^2/H^2$ gluing theory for evaluator defects
```

---

### References

The references below are limited to external background sources for the mathematical machinery used in this paper.

* Abramsky, S., & Brandenburger, A. (2011). "The sheaf-theoretic structure of non-locality and contextuality." *New Journal of Physics*, 13, 113036. <https://doi.org/10.1088/1367-2630/13/11/113036>
* Aczél, J. (1966). *Lectures on Functional Equations and Their Applications*. Academic Press.
* Bengtsson, I., & Życzkowski, K. (2017). *Geometry of Quantum States: An Introduction to Quantum Entanglement* (2nd ed.). Cambridge University Press. <https://doi.org/10.1017/9781139207010>
* Edelsbrunner, H., & Harer, J. (2010). *Computational Topology: An Introduction*. American Mathematical Society.
* Hatcher, A. (2002). *Algebraic Topology*. Cambridge University Press.
* Lawvere, F. W. (1969). "Diagonal arguments and Cartesian closed categories." In *Category Theory, Homology Theory and their Applications II*, Lecture Notes in Mathematics, vol. 92, pp. 134-145. Springer. <https://doi.org/10.1007/BFb0080769>
* Mac Lane, S. (1995). *Homology*. Classics in Mathematics. Springer. Originally published as *Die Grundlehren der mathematischen Wissenschaften*, vol. 114 (1963). <https://doi.org/10.1007/978-3-642-62029-4>
* Mac Lane, S. (1998). *Categories for the Working Mathematician* (2nd ed.). Graduate Texts in Mathematics, vol. 5. Springer. <https://doi.org/10.1007/978-1-4757-4721-8>
* Oxley, J. (2011). *Matroid Theory* (2nd ed.). Oxford University Press. <https://doi.org/10.1093/acprof:oso/9780198566946.001.0001>
* Perez, A. (2013). "The Spin-Foam Approach to Quantum Gravity." *Living Reviews in Relativity*, 16, 3. <https://doi.org/10.12942/lrr-2013-3>
* Rockafellar, R. T. (1970). *Convex Analysis*. Princeton Mathematical Series, vol. 28. Princeton University Press.
* Ruskai, M. B. (1994). "Beyond strong subadditivity? Improved bounds on the contraction of trace distance." *Reviews in Mathematical Physics*, 6(5A), 1147–1161. <https://doi.org/10.1142/S0129055X9400041X>

<a id="part-foc"></a>

## FOC (was ANA-108)

### Abstract

A defect is a vector that you are allowed to change only by adding a licensed
linear repair. What cannot be cancelled is the leftover. This paper measures
that leftover in a finite-dimensional weighted $\ell^1$ quotient, then measures
the image of the same vector under a compatible next-defect map in a second
quotient. The two numbers classify every well-posed input into exactly one of
three labels: the vector is an exact repair, a coherent residual, or a
nonclosed defect. Strong linear-programming duality supplies a dual witness on
the whole repair subspace; direct sums add; and a compatible map of carriers
cannot inflate leftovers beyond its operator norm. The three labels classify
the vector. They do not, by themselves, choose an action.

### Introduction

Obstruction language is easy to overstate. In a finite setting the claim “this
vector still has a leftover” can be tied to four concrete objects: a declared
repair subspace, a strictly positive coordinate weight, an exact linear
program, and a dual vector certifying that no cheaper repair exists. The resulting
calculus is small enough to replay by hand on a two-dimensional example, and
strong enough to catch common errors — substituting least squares for
$\ell^1$, allowing a zero weight, annihilating only named generators rather
than the whole repair subspace, or reading a diagnostic label as a decision.

The mathematical components of this calculus — quotient norms [1, 4], linear
programming duality [2, 3], cochain complexes and obstruction cocycles [5, 6],
direct sums of complexes [5], and operator-norm bounds [3, 4] — are standard
tools in discrete analysis, homological algebra, and polyhedral geometry. The
contribution of this paper is their explicit, certificate-producing assembly into
an exact two-stage diagnostic and evidence contract that strictly separates
mathematical classification from operational authorization.

Figure 1 illustrates three separate finite obstruction packets matching the prose
(`public_export/fig1_authority_descent.png`). Take $C_1=\mathbb{R}^2$ and allow
repairs along the first axis: adding any multiple of $(1,0)$. The vector
$(1,0)$ can be cancelled completely ($d_0 f = (-1, 0)$, residual $r=0$). The vector
$(0,1)$ cannot; its leftover, in the ordinary $\ell^1$ norm, is $1$. If the next-defect map
is the zero map, that leftover produces nothing at the next stage ($\Phi_1=1, \Gamma_2=0$).
If instead the next-defect map reads the second coordinate ($d_1(a, b) = b$), the same
leftover appears one degree up ($\Phi_1=1, \Gamma_2=1$). Those are the three diagnoses of
the paper, in order: exact repair, coherent residual, nonclosed defect.

![Three separate finite obstruction packets illustrating ExactRepair, CoherentResidual, and NonclosedDefect. The panels are pedagogical schematics, not empirical evidence.](public_export/foc/fig1_authority_descent.png)

The implementation or evidence contract is refuted by a valid packet for which
a reported quotient value is negative or fails to attain its claimed optimum, a
supplied primal and dual certificate fails replay, the reported classifier is
not total and exclusive, a claimed annihilator fails on the repair subspace,
direct-sum additivity fails, or a compatible transport exceeds its stated bound.
The mathematical theorems would be refuted only by a counterexample satisfying
their stated hypotheses.

### Notation

Throughout, all vector spaces are finite-dimensional and real.

- $C_0$, $C_1$, $C_2$ are the carriers. $C_1$ is the space of first-stage
  defects; $C_2$ is the space of next defects.
- $d_0\colon C_0\to C_1$ lists the licensed first-stage repairs. Adding
  $d_0 f$ to a vector in $C_1$ is an allowed exact correction.
- $d_1\colon C_1\to C_2$ is the next-defect map. The cochain condition
  $d_1\circ d_0=0$ says that an exact first-stage repair produces no
  next-stage defect.
- $a_2\colon U_2\to C_2$ lists the licensed second-stage repairs of the
  next defect.
- $w_1$ and $w_2$ are strictly positive coordinate weights on $C_1$ and
  $C_2$. They are the observer: they say how expensive each coordinate of
  leftover is.
- $M_1=\operatorname{im} d_0$ and $M_2=\operatorname{im} a_2$ are the full
  linear repair subspaces, rather than an unclosed list of named generators.
- $Q_1=C_1/M_1$ and $Q_2=C_2/M_2$ are the quotients in which leftovers live.
- The weighted $\ell^1$ norm is $\|v\|_{1,w}=\sum_i w_i|v_i|$.
- $\Phi_1([x])$ is the cheapest first-stage leftover of $x$.
- $\Gamma_2([d_1 x])$ is the cheapest second-stage leftover of $d_1 x$.

A **finite obstruction packet** is the tuple
$(C_0,C_1,C_2,U_2,d_0,d_1,a_2,w_1,w_2)$ of these spaces, maps, and weights.

### 1. Finite obstruction packets

A packet consists of linear maps

$$
C_0\xrightarrow{d_0} C_1\xrightarrow{d_1} C_2, \qquad U_2\xrightarrow{a_2} C_2
$$

with $d_1 d_0=0$ and strictly positive weights $w_1$ on $C_1$, $w_2$ on $C_2$.
The nilpotence condition $d_1 d_0=0$ defines a two-stage cochain complex in the
sense of homological algebra [5, 6]. The matrix of $d_0$ must span every licensed
linear first-stage repair; the matrix of $a_2$ must span every licensed linear
second-stage repair. A list of informal generators is not enough unless its
columns already span those images.

Set

$$
Q_1=C_1/M_1,\qquad Q_2=C_2/M_2,
$$

$$
\Phi_1([x])=\min_f\,\|x+d_0 f\|_{1,w_1},
$$

$$
\Gamma_2([d_1 x])=\min_u\,\|d_1 x+a_2 u\|_{1,w_2}.
$$

The second quantity is invariant under first-stage repair, because
$d_1(x+d_0 f)=d_1 x$.

#### Definition FOC-D1 — valid packet

A packet is valid only when all dimensions match, all entries are finite,
$d_1 d_0=0$ exactly; this release's exact rail accepts exact integer or rational data and does not use numerical tolerances, and
every observer weight is strictly positive. Invalid packets are refused before
any mathematical classification.

### 2. Quotient values and dual witnesses

#### Theorem FOC-T1 — quotient norms and attainment

$\Phi_1$ and the corresponding norm on $Q_2$ are well-defined attained norms.

**Proof.** In finite dimension over $\mathbb R$, the repair subspace $M$ is closed. The value at $m=0$ is $\|x\|_{1,w}$. By the reverse triangle inequality, every $m\in M$ with $\|m\|_{1,w}>2\|x\|_{1,w}$ has $\|x+m\|_{1,w}>\|x\|_{1,w}$. Therefore the infimum may be restricted to the compact set $M\cap\{m:\|m\|_{1,w}\le 2\|x\|_{1,w}\}$ (the intersection of a closed subspace with a compact ball [1, 4]), on which the continuous objective attains its minimum. Definiteness ($\Phi_1([x]) = 0 \iff x \in M_1$), homogeneity, and the triangle inequality follow standard quotient norm properties [1, 4]. The identical argument applies to $(C_2, M_2)$ and $\Gamma_2$. □

FOC-T1 is attainment in finite-dimensional real normed spaces. Compactness of a closed ball is not available as a theorem about rational vector spaces. When the data are rational, attainment of a rational solution is the content of the linear-programming argument in FOC-T2, not a corollary of FOC-T1. Aleph's finite integer and rational specializations, including `fm/lean/Aleph/0.4.1.13.4.FiniteObstruction.lean`, `fm/lean/Aleph/0.4.1.13.5.ResidualDistance.lean`, and `fm/lean/Aleph/1.0.0.0.4.FiniteN3ResidualDual.lean`, were opened as finite statements. They are not a mechanized proof of unrestricted finite-dimensional strong linear-programming duality.

In words: the leftover is the distance from the vector to the repair subspace,
and in real finite dimensions a nearest point exists. A projection representative
need not be that nearest point. ANA-101 records $C(a,b)=(a+2b,0)$ and $x=(0,1)$,
where $\|x-Cx\|_1=3$ and the distance to $\operatorname{im} C$ is $1$.

#### Theorem FOC-T2 — full-subspace duality

For a matrix $A$ whose image is the declared repair subspace and positive
weights $w$,

$$
\min_y\,\|x+Ay\|_{1,w}
=\max_z\bigl\{z^T x:A^T z=0,\ |z_i|\le w_i\bigr\}.
$$

Both extrema are attained.

**Proof.** We formulate the primal quotient minimization as a linear program in standard form. For a vector $x \in C_1$, repair matrix $A$, and weights $w > 0$, write the residual as $r = x + A y = r^+ - r^-$ with $r^+, r^- \ge 0$. The primal problem is:
$$
\min_{y, r^+, r^-} \sum_{i} w_i (r_i^+ + r_i^-) \quad \text{subject to} \quad r^+ - r^- - A y = x, \quad r^+ \ge 0, \quad r^- \ge 0.
$$
Assigning an unconstrained Lagrange multiplier vector $z$ to the equality constraint $r^+ - r^- - A y = x$, the dual objective is $z^T x$. Dual feasibility requires:

1. Non-negativity on the reduced costs for $r^+$: $w_i - z_i \ge 0 \implies z_i \le w_i$.
2. Non-negativity on the reduced costs for $r^-$: $w_i + z_i \ge 0 \implies z_i \ge -w_i$, so $|z_i| \le w_i$.
3. Vanishing reduced cost for unconstrained $y$: $-A^T z = 0 \implies A^T z = 0$.
The resulting dual problem is $\max_z \{z^T x : A^T z = 0, |z_i| \le w_i\}$. Since the primal is feasible ($y=0, r^+ = \max(x, 0), r^- = \max(-x, 0)$) and bounded below by $0$, strong linear programming duality [2, 3] ensures that both primal and dual optimal values are attained and strictly equal. □

The dual vector $z$ is a price: it is blind to every licensed repair, and it
charges at most the observer weight on each coordinate. Its pairing with $x$
cannot exceed the leftover, and strong duality says some such $z$ achieves
equality. The annihilation condition is annihilation of **every vector in
$\operatorname{im} A$**, rather than only the original named generators before
closure. If a declared operation sends $e_1$ to $e_2$, the repair matrix must
span both before a functional can certify the quotient.

#### Corollary FOC-C1 — exact separation

$[x]$ is nonzero in $C/\operatorname{im} A$ if and only if some
dual vector $z$ with $A^T z=0$ and $|z_i|\le w_i$ satisfies $z^T x>0$.

**Proof.** If $[x]=0$, then $x\in\operatorname{im} A$, so $z^T x=0$ for every
$z$ with $A^T z=0$. If $[x]\ne 0$, Theorem FOC-T2 gives $\max z^T x=\|x\|_{1,w/M}>0$.
Because the maximum is attained, there exists a feasible $z^*$ with $z^{*T} x>0$. □

This exact separation by an annihilating dual witness reflects classical
geometric separation and annihilator duality for closed subspaces in normed
linear spaces [1, 2, 4].

#### Implementer remark — feasible witnesses and exact optima

A single normalized basis vector of $\ker A^T$ is a feasible dual point,
whose pairing supplies only a lower bound. For $A=e_1\in\mathbb{Q}^3$ and
$x=e_3$, the feasible vector $z=e_2$ pairs to zero although $\Phi_1([x])=1$.
For two directed cycles with circulations $+2$ and $-2$, adding unsigned cycle
indicators also gives a zero pairing, while the exact quotient value is $4$.
Zero at a selected feasible witness therefore does not establish exact repair.

The seven exact conformance cases in `code/foc/tests/test_foc_conformance.py`
cover a zero repair column, repeated coordinates, a multidimensional left
kernel, opposite circulations, two triangles, and the positive sign of an
optimal witness pairing. They check finite examples of FOC-T2 and FOC-C1.
The companion's vertex enumeration is a reference for small instances;
its worst-case cost is exponential in dimension. Larger instances require
an exact linear-programming solver with independently checked primal and
dual feasibility and matching objective values.

#### Definition FOC-D2 — certificate

A certificate records a primal repair, residual, dual annihilator, common
value, and input digest. It is valid only if primal feasibility, full-subspace
annihilation, capacity bounds, and equality of primal and dual objectives all
replay against the same packet.

### 3. Observer positivity and nullity invariance

#### Proposition FOC-P1 — nullity invariance

Changing from strictly positive weights $w$ to strictly positive weights $w'$
changes the values of $\Phi_1([x])$ and $\Gamma_2([d_1 x])$, but not whether
they are zero.

**Proof.** In finite dimensions, all norms on $Q_1$ are equivalent. Since $w$
and $w'$ are strictly positive on every coordinate, there exist constants
$0<c\le C<\infty$ such that $c\|v\|_{1,w}\le\|v\|_{1,w'}\le C\|v\|_{1,w}$ for
all $v\in C_1$. Taking infima over $M_1$ preserves these inequalities:
$c\Phi_{1,w}([x])\le\Phi_{1,w'}([x])\le C\Phi_{1,w}([x])$. Therefore
$\Phi_{1,w'}([x])=0\iff\Phi_{1,w}([x])=0$. The same holds for $\Gamma_2$ on
$Q_2$. □

The observer sets prices, not zeros. A zero weight is refused because it would
allow an infinite coordinate error to pass without penalty.

### 4. Direct sums

Let $P=(C_0,C_1,C_2,U_2,d_0,d_1,a_2,w_1,w_2)$ and
$P'=(C_0',C_1',C_2',U_2',d_0',d_1',a_2',w_1',w_2')$ be two packets. Their
direct sum $P\oplus P'$ has carriers $C_i\oplus C_i'$, repair map
$d_0\oplus d_0'$, next-defect map $d_1\oplus d_1'$, second-stage repair map
$a_2\oplus a_2'$, and concatenated weights $(w_1,w_1')$ and $(w_2,w_2')$.

#### Theorem FOC-T4 — direct-sum additivity

For $(x,x')\in C_1\oplus C_1'$,

$$
\Phi_{1,P\oplus P'}\bigl([(x,x')]\bigr)
=\Phi_{1,P}([x])+\Phi_{1,P'}([x']),
$$

$$
\Gamma_{2,P\oplus P'}\bigl([(d_1 x,d_1' x')]\bigr)
=\Gamma_{2,P}([d_1 x])+\Gamma_{2,P'}([d_1' x']).
$$

**Proof.** The objective decomposes: $\|(v,v')\|_{1,(w,w')}=\|v\|_{1,w}+\|v'\|_{1,w'}$.
The repair space decomposes: $\operatorname{im}(d_0\oplus d_0')=\operatorname{im} d_0\oplus\operatorname{im} d_0'$.
Therefore the minimization uncouples into two independent problems:

$$
\min_{f,f'}\,\bigl(\|x+d_0 f\|_{1,w_1}+\|x'+d_0' f'\|_{1,w_1'}\bigr)
=\min_f\,\|x+d_0 f\|_{1,w_1}+\min_{f'}\,\|x'+d_0' f'\|_{1,w_1'}.
$$

The same argument applies to $\Gamma_2$. □

The direct-sum cochain complex and objective decomposition follow standard
direct-sum decoupling in homological algebra and convex optimization [3, 5].
Two uncoupled problems have the sum of their individual leftovers.

### 5. Transport

Let $P$ and $P'$ be packets, and let $T_0\colon C_0\to C_0'$,
$T_1\colon C_1\to C_1'$, $T_2\colon C_2\to C_2'$, and $S_2\colon U_2\to U_2'$
be linear maps satisfying:

$$
T_1 d_0 = d_0' T_0, \qquad T_2 d_1 = d_1' T_1, \qquad T_2 a_2 = a_2' S_2.
$$

These commutation relations ensure that $T_1$ preserves the repair space
($T_1(M_1)\subseteq M_1'$) and $T_2$ preserves the second-stage repair space
($T_2(M_2)\subseteq M_2'$), forming cochain morphisms whose induced quotient
maps satisfy standard operator norm bounds [4, 5]. Let $\|T_1\|_{1,w_1\to w_1'}$
and $\|T_2\|_{1,w_2\to w_2'}$ denote the weighted operator norms:

$$
\|T_1\|_{1,w_1\to w_1'}
=\max_j\,\frac{1}{w_{1,j}}\sum_i w_{1,i}'\,|(T_1)_{ij}|.
$$

#### Theorem FOC-T5 — transport bounds

For any defect $x\in C_1$,

$$
\Phi_1'\bigl([T_1 x]\bigr)\le\|T_1\|_{1,w_1\to w_1'}\,\Phi_1([x]),
$$

$$
\Gamma_2'\bigl([T_2 d_1 x]\bigr)\le\|T_2\|_{1,w_2\to w_2'}\,\Gamma_2([d_1 x]).
$$

**Proof.** Let $f^*$ be an optimal repair for $x$ in $P$, so that
$\Phi_1([x])=\|x+d_0 f^*\|_{1,w_1}$. Set $f'=T_0 f^*$. Then
$T_1 x+d_0' f'=T_1 x+d_0' T_0 f^*=T_1(x+d_0 f^*)$. Since $f'$ is a feasible
repair in $P'$,

$$
\Phi_1'\bigl([T_1 x]\bigr)
\le\|T_1 x+d_0' f'\|_{1,w_1'}
=\|T_1(x+d_0 f^*)\|_{1,w_1'}
\le\|T_1\|_{1,w_1\to w_1'}\,\|x+d_0 f^*\|_{1,w_1}
=\|T_1\|_{1,w_1\to w_1'}\,\Phi_1([x]).
$$

The same argument applies to $\Gamma_2$, using $u'=S_2 u^*$ with an optimal
second-stage repair $u^*$. □

A compatible packet map bounds the transported leftover by its operator norm
times the original value. Growth alone is compatible with this bound: twice the
identity has norm two and doubles the quotient distance. Only a violation of
the stated norm bound contradicts these hypotheses.

### 6. Diagnosis, refusal, and authorization

The pair $(\Phi_1([x]),\Gamma_2([d_1 x]))$ gives three mathematical labels:

1. **ExactRepair:** $\Phi_1([x])=0$. The vector belongs to the repair
   subspace; its leftover is zero.
2. **CoherentResidual:** $\Phi_1([x])>0$ and $\Gamma_2([d_1 x])=0$. The
   leftover is nonzero, but its boundary in the next quotient vanishes.
3. **NonclosedDefect:** $\Phi_1([x])>0$ and $\Gamma_2([d_1 x])>0$. The
   leftover is nonzero and produces an uncancelled defect one degree up.

#### Theorem FOC-T3 — diagnostic trichotomy

Every well-posed defect in a valid packet falls into exactly one of these
three categories.

**Proof.** By Theorem FOC-T1, $\Phi_1([x])\ge 0$ and $\Gamma_2([d_1 x])\ge 0$.
The outcome $\Phi_1([x])=0$ and $\Gamma_2([d_1 x])>0$ cannot occur: if
$\Phi_1([x])=0$, then $x\in\operatorname{im} d_0$, so $x=d_0 f$ for some $f$.
Then $d_1 x=d_1 d_0 f=0$ by the cochain condition. Setting $u=0$ in the
definition of $\Gamma_2$ gives $\Gamma_2([0])\le\|0+a_2 0\|_{1,w_2}=0$. Since
$\Gamma_2\ge 0$, $\Gamma_2([d_1 x])=0$. The three cases partition the attainable value pairs and therefore classify every valid defect uniquely. □

The $\Gamma_2$ of this paper is repaired closure,

$$\Gamma_{\mathrm{repair}}([d_1 x])=\min_u\|d_1 x+a_2 u\|_1.$$

ANA-110 uses the same printed name for a different quantity, raw closure $\Gamma_{\mathrm{raw}}([x])=\|d_1 x\|_1$. The two names are not unified here.

**Counterexample.** Take $C^0=0$, $C^1=C^2=\mathbb Q$, $d_0=0$, $d_1=I$, $a_2=I$, and $x=1$. Then $\Phi_1([x])=1$, raw closure is $1$, and repaired closure is $0$. ANA-108 classifies the packet as CoherentResidual. ANA-110 classifies raw closure $1$ as ActiveClosureFailure. Both labels match their own definitions.

Write $M_1=\operatorname{im} d_0$ and $M_2=\operatorname{im} a_2$. Raw closure descends to a map $\kappa:C^1/M_1\to C^2$. Repaired closure descends to $\bar\kappa:C^1/M_1\to C^2/M_2$. Then $\ker\kappa\subseteq\ker\bar\kappa$, and the kernels agree exactly when $\operatorname{im} d_1\cap M_2=\{0\}$. The exact sequence $0\to H^1_{\mathrm{raw}}\to H^1_{\mathrm{repair}}\to\operatorname{im} d_1\cap M_2\to 0$ is a proposed algebraic bridge. It is not a Lean result in this repository.

Aleph already records a finite-list boundary in `fm/lean/Aleph/0.4.1.13.5.ResidualDistance.lean`: `gammaRepair_le_gammaRaw`, `zero_tests_on_image_iff`, and `intersection_eq_zero_of_hit`. Those declarations compare integer lists under their stated hypotheses. They do not construct a general differential $d_1$, and they are not the exact sequence above.

A diagnostic label is not an authorization. In particular, a coherent residual
is a vector whose next defect vanishes in the quotient. It is not an assertion
that the vector is desirable, stable, or permitted to act. The mathematical
diagnostic labels (`ExactRepair`, `CoherentResidual`, `NonclosedDefect`)
strictly classify the cochain vector; operational authorization and descent
decisions require explicit grounded gates governed by CODA-FDA [9].

The reference companion supports a bounded stabilization check for a declared
finite registry of exact additive corrections. The caller supplies the same
packet, defect, scope, and complete finite list independently of the evidence
record. A correction is improving when it strictly lowers Φ₁. Each correction
is replayed with the exact quotient solver; the packet and observer are frozen.
The record binds the concrete corrections, every replay result, evaluator
version, scope, and budget. The budget must cover every listed move.

`StabilizedSurvivor` means that a coherent residual has no improving correction
in that supplied finite list. Completeness is relative to the declared list;
this implementation does not establish completeness of an external licensing
policy, search over undeclared operators, authenticate an issuer, or grant
permission. Digest strings without the matching registry and successful replay
leave the route `OpenObstruction`. Invalid algebraic input raises a refusal
exception before any mathematical diagnostic is returned.

OpenObstruction is an operational evidence-state label. It is not the mathematical diagnostic NonclosedDefect.

No finite iteration bound is asserted here. In particular, a budget counter
does not bound a height that later operations may increase.

### 7. Computational companion

The production module `code/foc/finite_obstruction.py` validates packets, solves
the four primal and dual linear programs needed for $\Phi_1$ and $\Gamma_2$,
checks the full-subspace annihilator equations, returns digest-bound
certificates and the total diagnostic, and applies the optional later record
of Section 6. A survivor route requires `FiniteRepairRegistry` replay, including
all concrete corrections and their exact outcomes; syntactically valid hashes
or caller-written dispositions are insufficient.

Adversarial tests include:

- the $\ell^1$ versus $\ell^2$ instance $A=(1,1,1)^T$, $x=(0,0,10)$;
- refusal of zero observer weights;
- a generator-closure counterexample where $e_1$ reaches $e_2$ and $z=(0,1)$
  is not an annihilator of the full repair subspace;
- exact, coherent-residual, and nonclosed-defect packets;
- direct sums, transport squares, and partial later records.

Exact rational solving via `LinearRepairProblem` supplies algebraic
certificates without floating-point error. Lean 4 files in `lean4/` [7]
formalize stated logical and algebraic kernels, with no `sorry` stubs:

- `TerminalCompleteness.lean` — abstract decidable trichotomy
  partition underlying Theorem FOC-T3;
- `L20AKernel.lean` — logical separation implications of Theorem
  FOC-T3 conditional on four declared quotient-kernel facts;
- `Algebra.lean` (`FOC.lean`) —
  dual separation theorem `Coda.FOC.separator_exists` (Corollary FOC-C1) and
  basic quotient algebra;
- `EpkPrimitiveDifference.lean` and `PrimitiveDifference.lean` —
  quotient factorization of local diagnostics;
- `Core.lean` — re-exports the files above.

The general theorem follows from finite LP strong duality; each computed rational
instance carries replayable exact primal and dual witnesses with equal objectives.

### 8. Limitations

The calculus is linear and finite-dimensional. It does not treat nonlinear
repair maps. The Lean files formalize the abstract decidable trichotomy
partition and conditional logical/algebraic kernels; Python exact rational
certificates verify individual problem instances; and the general numerical
LP duality theorem is established by the manuscript's mathematical proof.
They do not formalize simplex-method polyhedral duality in Lean.

### Appendix: Context within CODA Architecture

CODA stands for the Calculus of Obstruction, Descent, and Authority. Its eight research components are FOC, MUR, CS, CS_Q, Q, A, OR, and FDA; GTLA is the overarching authority architecture, not a ninth mathematical component. The architecture was established in the frozen baseline derivation [11]. The obstruction calculus presented here (FOC) interacts with the typed residual records of CODA-A [8], the evidence-derived guards of CODA-FDA [9], and representation transport in CODA-MUR [10]. The order below is the application's runtime order, not a derivation of one component from another.

| Runtime stage | Abbreviation | Component or architecture |
| :---: | :--- | :--- |
| 1 | **FOC** | Finite Obstruction Calculus |
| 2 | **MUR** | Meta & Universal Re-Presentation (what presentations exist) |
| 3 | **CS** | Continuum Shadow (what continuum presentation may descend to a finite calculus system) |
| 4 | **CS_Q** | Continuum Shadow to Continuum Bridge (how continuum presentations descend) |
| 5 | **Q** | The Continuum (continuum presentations via completion and enclosure) |
| 6 | **A** | Anomalon (global residuals not removed and typed instead) |
| 7 | **OR** | Omniversal Re-Presentation (what presentations can transport) |
| 8 | **FDA** | Finite Descent Authority (what presentation may descend to evaluation and authorization) |
| 9 | **GTLA** | Layered Authority Architecture for CODA |

No theorem or certificate in this paper depends on the other CODA layers; the obstruction calculus presented here is self-contained.

### References

1. R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series, vol. 28, Princeton University Press, Princeton, NJ, 1970. [doi:10.1515/9781400873173](https://doi.org/10.1515/9781400873173)
2. A. Schrijver, *Theory of Linear and Integer Programming*, Wiley-Interscience Series in Discrete Mathematics and Optimization, John Wiley & Sons, Chichester, 1986.
3. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, Cambridge, UK, 2004. [doi:10.1017/CBO9780511804441](https://doi.org/10.1017/CBO9780511804441), <https://web.stanford.edu/~boyd/cvxbook/>
4. W. Rudin, *Functional Analysis*, 2nd ed., International Series in Pure and Applied Mathematics, McGraw-Hill, New York, NY, 1991.
5. S. Mac Lane, *Homology*, Die Grundlehren der mathematischen Wissenschaften, Band 114, Springer-Verlag, Berlin, Heidelberg, 1963. [doi:10.1007/978-3-642-62029-4](https://doi.org/10.1007/978-3-642-62029-4)
6. N. E. Steenrod, *The Topology of Fibre Bundles*, Princeton Mathematical Series, vol. 14, Princeton University Press, Princeton, NJ, 1951.
7. L. de Moura and S. Ullrich, "The Lean 4 Theorem Prover and Programming Language," in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science, vol. 12699, pp. 625–635, Springer, Cham, 2021. [doi:10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37)
8. J. H. Carroll, *CODA-A: Residuals of Projections, Kernels, and Cokernels — The Anomalon as a Typed Leftover*, CODA Technical Monograph Series, 2026. Companion manuscript; no verified DOI supplied.
9. J. H. Carroll, *CODA-FDA: Finite Descent Authority — Standing Authorization Gate, Boundary Isolation, and Grounded Action Contracts*, CODA Technical Monograph Series, 2026. Companion manuscript; no verified DOI supplied.
10. J. H. Carroll, *CODA-MUR: Certified Representation Transport, Composition, and Irreversible Forgetting*, CODA Technical Monograph Series, 2026. Companion manuscript; no verified DOI supplied.
11. J. H. Carroll, *CODA System Foundations and Architecture*, Sealed Derivation v1 (`3100c4e`), cut 2026-08-17. <https://github.com/dbccpage/19L57G1/tree/sealed-derivation-v1>

<a id="part-mur"></a>

## CODA-MUR (was ANA-106)

### Abstract

A transport of a picture is a commuting square: move the states, then look,
or look, then move the observations. The two routes agree. Two such squares
paste: the composite move still commutes. If two states already look the
same, they still look the same after the move — collisions travel. A later
function of the observation cannot split a collision either. Collapsing two
values onto one point cannot be inverted: no left inverse recovering every
source value exists. The square is a certificate that the move is compatible
with looking. It is not, by itself, a standing record in the target.

### Introduction

It is easy to treat a coarser picture as the same picture. Integers go to
parity; a high-resolution grid goes to a low-resolution grid (Cousot and
Cousot [5]); a compiled binary is treated as the verified source (Leroy [6]).
The move may be honest, and still forget something (Shannon [4]). Two different
integers become the same bit. Once they have collided, no later function of
that bit can tell them apart.

A picture. Fine states are integers $X=\mathbb{Z}$. Looking at an integer
is the identity, or, more usefully, some observation $p:X\to A$. A coarser
picture has states $Y=\{0,1\}$ and a look $q:Y\to B$. The move of states is
$F(n)=n\bmod 2$. The move of observations is the matching map on whatever
$p$ recorded. Compatibility is the equality

$$
q(F(n))=\bar F(p(n))
$$

for every $n$: look after the move, or move after the look. That equality
is the transport certificate $\chi_F$ (Mac Lane [1]). It is a commuting
square, not a decision in the coarser world. In the companion finite
obstruction calculus (CODA-FOC [2]) and finite descent authority (CODA-FDA [3]),
representation transport connects source and target regimes without laundering
unauthorized claims.

The theory is refuted by any of: a pair of commuting squares whose composite
fails to commute; a collision $p(x)=p(y)$ that is split by a claimed
transport; a post-processing map that separates a collision; a claimed
left inverse that recovers both bits from a collapsed point; or a commuting
square that is treated, by itself, as target standing.

### Notation

Throughout, the types are ordinary (they need not be finite).

- $X$ is a type of states; $A$ is a type of observations of those states.
- $p:X\to A$ is a look: each state is sent to what you record of it.
- $Y$ and $B$ are a coarser type of states and a coarser type of observations.
- $q:Y\to B$ is the coarser look.
- $F:X\to Y$ moves states; $\bar F:A\to B$ moves observations.
- A collision is a pair $x,y\in X$ with $p(x)=p(y)$ and, typically, $x\neq y$.
- In the regime language of the companion, $X=\mathsf{Rep}_A$ is a
  representation, $A=\mathcal C_{\mathrm{fin},A}$ is a finite core,
  $p=D_A$ is descent, $F$ is the representation map, and $\bar F$ is the
  core action. The same square is then written $\chi_F:D_B F\Rightarrow
  \bar F D_A$.
- Target standing, as in the companion finite-descent paper (CODA-FDA [3]), is a pair: a
  terminal actually produced by the target pipeline, together with the
  target halt guards. It is not a field of the square.

A **transport** from $(X,A,p)$ to $(Y,B,q)$ is a triple
$(F,\bar F,\chi)$ whose $\chi$ is the commuting equality below.

### 1. Transports as commuting squares

#### Definition MUR-D1 — transport

A transport from $p:X\to A$ to $q:Y\to B$ is a record with three fields:

- $\mathrm{states}:X\to Y$,
- $\mathrm{observations}:A\to B$,
- $\mathrm{commutes}:\forall x,\ q(\mathrm{states}(x))=\mathrm{observations}(p(x))$.

The Lean record is `Coda.MUR.Transport`. In diagrams (Mac Lane [1]):

$$
\begin{array}{ccc}
X & \xrightarrow{\mathrm{states}} & Y \\
\downarrow p & & \downarrow q \\
A & \xrightarrow{\mathrm{observations}} & B.
\end{array}
$$

The square commutes if and only if looking after the move equals moving
after the look.

#### Definition MUR-D2 — descent-square certificate $\chi_F$

Let $F:\mathsf{Rep}_A\to\mathsf{Rep}_B$ be a representation map and
$\bar F:\mathcal C_{\mathrm{fin},A}\to\mathcal C_{\mathrm{fin},B}$ a
map of finite cores, with descent $D_A$ and $D_B$. A descent-square
certificate is the equality

$$
\chi_F:\qquad D_B(F(x))=\bar F(D_A(x))
\qquad\text{for every }x.
$$

The Lean record is `DescentSquareCertificate`, with field `commutes`.
Definition MUR-D1 and Definition MUR-D2 are the same square, written once
with states and observations and once with representations and cores.

In the integer-to-parity example, $F(n)=n\bmod 2$. If $D_A$ is “record the
integer” and $D_B$ is “record the bit”, the matching $\bar F$ is
$\bar F(n)=n\bmod 2$, and $\chi_F$ holds. If someone declares a different
core action — say $\bar F$ constantly $0$ — then at every odd $n$ the
square fails.

A morphism in the companion is also typed. The recorded kinds are
$\mathsf{exact}$, $\mathsf{embedding}$, $\mathsf{quotient}$,
$\mathsf{approximation}$, and $\mathsf{unmeasured}$. The last three are
lossy: they require a loss ledger (Section 6). The kind is a label on the
map. It is not a proof that the square commutes.

### 2. Composition of two squares

Given transports

$$
(X,A,p)\xrightarrow{f}(Y,B,q)\xrightarrow{g}(Z,C,r),
$$

the composite has state map $g.\mathrm{states}\circ f.\mathrm{states}$ and
observation map $g.\mathrm{observations}\circ f.\mathrm{observations}$.

#### Theorem MUR-T1 — composite commutes

For every $x\in X$,

$$
r\bigl(g.\mathrm{states}(f.\mathrm{states}(x))\bigr)
=
g.\mathrm{observations}\bigl(f.\mathrm{observations}(p(x))\bigr).
$$

**Proof.** Rewrite the left-hand side by $g.\mathrm{commutes}$ at
$f.\mathrm{states}(x)$, then by $f.\mathrm{commutes}$ at $x$. This is Lean
`Coda.MUR.composite_commutes`. □

In the regime language the same pasting is

$$
D_C(G(F(x)))=\bar G(D_B(F(x)))=\bar G(\bar F(D_A(x))).
$$

#### Theorem MUR-T2 — descent squares paste

If $\chi_F$ says $D_B\circ F=\bar F\circ D_A$ and $\chi_G$ says
$D_C\circ G=\bar G\circ D_B$, then

$$
D_C\circ(G\circ F)=(\bar G\circ\bar F)\circ D_A.
$$

**Proof.** For each $x$,

$$
D_C(G(F(x)))=\bar G(D_B(F(x)))=\bar G(\bar F(D_A(x))).
$$

This is Lean `descentSquareCertificate_paste`. □

Theorem MUR-T1 is the reconstruction form; Theorem MUR-T2 is the same
equality on descent squares. Two commuting squares paste. That is not a
theorem that every family of regimes is a bicategory: associators, unitors,
and interchange are not supplied here, and no such coherence result is
claimed.

The companion pastes the Python records in the same direction. Kinds
compose by an explicit associative total-order monoid ($\mathsf{exact}$ is the
two-sided identity, $\mathsf{unmeasured}$ absorbs; approximation absorbs
quotient; two embeddings remain an embedding; two exact maps remain
exact). Loss masses add in declared common units (Section 6). A regime
mismatch — the target of $F$ is not the source of $G$ — or an invalid leg
is refused before any composite is built.

### 3. Collisions travel

A collision is two states that already look the same.

#### Theorem MUR-T3 — collisions transport

Let $f$ be a transport from $p$ to $q$. If $p(x)=p(y)$, then

$$
q(f.\mathrm{states}(x))=q(f.\mathrm{states}(y)).
$$

**Proof.** The left-hand side is $f.\mathrm{observations}(p(x))$ by
commutativity, the right-hand side is $f.\mathrm{observations}(p(y))$, and
$p(x)=p(y)$. This is Lean `Coda.MUR.collision_transports`. □

In words: if you could not tell $x$ from $y$ before the move, you cannot
tell their images apart after it either. The coarser look $q$ still sees a
collision. Parity of $2$ equals parity of $4$; any commuting transport of
that look still reports a match.

Transport of a collision is not transport of an obstruction. MUR-T3 preserves report agreement: $p(a)=p(b)$ yields $q(f(a))=q(f(b))$. An obstruction also requires a demand inequality $N(a)\neq N(b)$. Both conjuncts have to survive. If a target demand $N'$ satisfies $N'\circ f=h\circ N$, then $h$ has to preserve the unequal values that the obstruction uses. Injectivity of $h$ on the whole codomain is sufficient and stronger than necessary. Without a condition of that kind, the target can erase the demand as well as the report, and the obstruction does not transport.

#### Theorem MUR-T4 — post-processing preserves collisions

Let $p:X\to A$ and $f:A\to B$. If $p(x)=p(y)$, then $f(p(x))=f(p(y))$.

**Proof.** Apply $f$ to both sides of the assumed equality. This is Lean
`Coda.MUR.postprocess_preserves_collision`. □

A later function of the observation cannot split a collision. If two
integers have already been recorded as the same bit, hashing that bit,
thresholding it, or feeding it to another map still yields one value, not
two.

The two theorems are the same idea at two distances from the look: first
the transported look $q\circ\mathrm{states}$, then an arbitrary function of
$p$ itself. Irreversible forgetting begins here. Distinctions that $p$ has
already dropped are not restored by a commuting move, and they are not
restored by processing the record.

### 4. What you cannot get back

Once a fibre has been collapsed to a point, there is no map out of that
point that recovers the forgotten bit.

#### Theorem MUR-T5 — non-recoverability after non-injective collapse

There does not exist a recovery map $\mathrm{recover}:\mathbf{1}\to\mathbf{2}$
such that $\mathrm{recover}(\mathrm{collapse}(b))=b$ for every bit $b$.

**Proof.** Suppose such a `recover` exists. Then
$\mathrm{false}=\mathrm{recover}(*)=\mathrm{true}$. This is Lean
`Coda.MUR.loss_is_not_recoverable`. □

The statement is deliberately small. The unit type has one point. A
function of that point returns one bit. It cannot equal both bits. Any
quotient that identifies two states, then discards the quotient class as
well, is in this situation: the collapsed fibre is a point, and no left
inverse recovering every source value exists.

In the integer-to-parity example the forgotten datum is the magnitude. No
function of the bit $0$ returns both $2$ and $4$. In a further collapse
that sends even and odd to a single token, even the bit is gone. Theorem
MUR-T5 is that last step, written with the smallest types that make the
obstruction visible.

A commuting square records that the collapse is compatible with looking.
It does not supply an inverse.

### 5. A commuting square is not target standing

Standing in a target, as in the companion finite-descent paper (CODA-FDA [3]), is a
dependent pair: a terminal $t$ that the target pipeline actually produced,
together with the target halt guards of $t$. Write $\mathsf{Standing}_B(y)$
for that pair at a coarser state $y$. A transport certificate $\chi_F$ has
no field for $t$ and no field for the guards.

#### Theorem MUR-T6 — $\chi$ alone does not imply target standing

It is not the case that for every target, every coarser state $y$, and
every commuting square $\chi$,

$$
\chi\ \Longrightarrow\ \mathsf{Standing}_B(y).
$$

**Proof.** Take a target that never terminalizes: the terminalizer returns
nothing at every input, while the guard predicate is constantly true (`noTerminalRegime`).
Let $\chi$ be the concrete commuting square from $\mathbf{2}$ to $\mathbf{1}$
($p=\mathrm{id}$, $q=\mathrm{id}$, $\mathrm{states}=\mathrm{const}(*)$,
$\mathrm{observations}=\mathrm{const}(*)$), which commutes definitionally. Target
standing asks for some $t$ with $\mathrm{terminalize}(y)=\mathsf{some}(t)$.
There is none. This is Lean `CODA_MUR.concrete_commuting_square_uninhabited_standing`
and `chi_alone_does_not_imply_target_authority`, with the countermodel
`noTerminalRegime`. □

The countermodel is tiny on purpose. A commuting square can hold — $\chi$
can be verified — and the target can still refuse to produce a terminal. In the
companion, that refusal is `R_noterminal`. If a terminal is produced but
fails the target guards, the refusal is `R_target_unauth`. If the square
itself does not commute, the refusal is `R_notransport`. Those are three
different failures. The square is a compatibility certificate. It is not
target standing.

Unfolding the target pair is definitional: target standing implies that
some terminal was produced, and that the target guards hold of it. Lean
records this as `targetAuthority_unfolds`. The implication is a projection,
not a construction of standing from $\chi_F$.

### 6. Loss ledgers for lossy moves

A lossy kind — quotient, approximation, or unmeasured — may erase,
identify, approximate, or leave unresolved some of what the source look
recorded. The companion stores that account as a finite ledger.

#### Definition MUR-D3 — loss ledger

A ledger is a four-bit record $(e,i,a,u)$ together with a non-negative
rational mass: erasure, imprecision, approximation, unmeasured, and
$\mathsf{loss\_mass}$. The empty ledger has all bits false and mass $0$.
Sum is bitwise or on the bits and addition on the mass. This is the Python
and paper record. Lean `CODA_MUR.LossLedger` contains only the four Boolean
fields; no rational mass is present in that formal record.

Quotient, approximation, and unmeasured require a non-empty ledger matching
the required loss dimension: quotient requires $e=\mathrm{true}$, approximation
requires $a=\mathrm{true}$ or $i=\mathrm{true}$, and unmeasured requires
$u=\mathrm{true}$. Exact and embedding require the ledger to be absent or empty.

#### Theorem MUR-T7 — loss ledger necessity (policy admissibility)

If a move is of a lossy kind and the ledger is missing or empty, the move is not
loss-accounting admissible.

**Proof.** Loss-accounting admissibility, in the companion kernel, is the
policy implication “if loss is required, then `lossDefined` holds”. To model
a missing or empty runtime ledger, instantiate that proposition as false. The
Lean theorem does not itself inspect a ledger or enforce kind-specific bits. The
antecedent holds and the consequent fails. This is Lean
`loss_accounting_admissible_necessity` (aliased as `loss_ledger_necessity`). □

In the calculator, a quotient certificate with a missing or empty ledger
is refused as `R_unpriced_loss` before any target terminal is asked for.
The integer-to-parity map is a quotient: it must record that magnitudes
were identified.

#### Theorem MUR-T8 — loss sums associate

Ledger sum is associative, with the empty ledger as a two-sided unit.

**Proof.** Bitwise or on four bits is associative and unital at `false`;
addition of rationals is associative and unital at $0$. The Boolean part is Lean `loss_sum_assoc`,
`loss_sum_left_unit`, and `loss_sum_right_unit`. The rational extension is the
ordinary additive monoid of nonnegative rationals and is tested in Python;
that mass component is not mechanized in this package. □

For composable certificates $F$ then $G$, the companion takes the sum of
the two ledgers as the composite ledger while preserving per-leg receipts.
Combined with Theorem MUR-T2, two lossy commuting squares paste to one
commuting square whose recorded loss is the sum of the recorded losses.
Loss does not reset at the join.

Additivity of recorded loss charges is a fact about the ledger monoid. It is not a theorem that actual information loss adds. The Python and manuscript ledger carries a rational mass. Lean `CODA_MUR.LossLedger` stores four Boolean fields and does not store that mass. The two records are not the same type. A sum of recorded masses can increase while the forgotten distinction was already absent, and a sum of Boolean flags can stay fixed while a later presentation drops a further distinction. Those possibilities are why the mass and the forgotten content stay separately typed.

The four bits are a finite Boolean algebra of labels, not an inventory of
every way a map can forget. Richer identification closures and
approximation composition are not proved here.

### 7. Computational companion

The production module `code/mur/coda_mur_core.py` records descent-square
certificates, pastes them, accumulates ledgers, and evaluates a target
terminalizer only after the square commutes, target regimes bind, and any
required ledger is present. Arithmetic on loss mass is exact rational; floats
and booleans in scalar position raise `TypeError`. An optional leftover of a
finite linear cochain problem may be attached as a transport obstruction via
the vendored standalone solver `code/shared/cochain_presentation.py`; a positive
leftover is `R_obstruction`. That leftover calculator measures leftover.
It is not a theorem about the origin of standing.

The verified Python path requires a nonempty finite carrier and all four maps.
Boolean flags can veto a record but cannot make a flags-only record verified.
The square is checked on the carrier and again on the requested source; the
transported artifact must equal the evaluated state map. An optional action must
agree with that same value. Thus requested-source checks cover inputs outside the
listed carrier without claiming universal correctness of arbitrary callbacks.

An attached quotient certificate must match both the explicitly declared defect
cochain and repair matrix. Returned quotient records are frozen, with immutable
matrix values. The callbacks and their intended meaning remain part of the
declared model; finite equality checks do not establish external semantic truth.

Lean files in `lean4/`:

- `D01D02D03Records.lean` — kinds, ledgers, and the commuting
  square of Definition MUR-D2;
- `T01CertificatePasting.lean` — Theorem MUR-T2;
- `T03T04T05LossNoCreation.lean` — Theorems MUR-T7 (loss accounting admissibility) and MUR-T8;
- `L02TerminalNonBypass.lean` — Theorem MUR-T6 (concrete countermodel);
- `Algebra.lean` — self-contained reconstruction algebra for Theorems
  MUR-T1 and MUR-T3–T5. The four symbols are listed separately below;
- `Core.lean` — re-exports the files above.

The reconstruction symbols, all in namespace `Coda.MUR`, are:

- `composite_commutes`;
- `collision_transports`;
- `postprocess_preserves_collision`;
- `loss_is_not_recoverable`.

There are no `sorry` stubs in those files. The reproducibility gate builds the modules with
`lake build` using the standard Lean 4 kernel with zero
external mathlib or monorepo path escapes. They do not prove a bicategory of
all regimes.

Adversarial tests in `code/mur/tests/` include: a missing or
non-commuting certificate; target regime mismatch; source regime mismatch;
substituted target artifact; pasting invalid legs; quotient with an empty or
mass-only ledger; a commuting square whose target never terminalizes; a
commuting square whose target terminal fails the target guards; 5×5 kind
monoid identity and associativity across all 125 triples; verified quotient
distance certificates; float and non-boolean rejection; and static notebook checks. Actual notebook replay runs separately through
`verification/replay_notebooks.py` in independent host processes and pinned
Python kernels. Counts and outcomes are recorded by the release verification gate.

### 8. Limitations

The core mathematical theorems are elementary: MUR-T1, T3, and T4 are
equality-congruence results; MUR-T5 is the two-point/one-point left-inverse
obstruction; T8 is associativity of a declared record operation. The
contribution is their packaging into a verified representation transport and
target standing firewall, not new category theory or a general theory of
information loss.

The reconstruction theorems are equalities and a non-recoverability obstruction
after non-injective collapse. They hold for ordinary functions of types.
They do not require finiteness.

The companion ledgers and kinds are finite labels. They do not classify
every possible information loss.

A bicategory of all representation regimes has been sketched in companion
notes. No bicategory axioms, associator, unitor, or interchange theorem
for that object is proved here. What is proved is pasting of two commuting
squares, transport of collisions, non-recovery from a collapsed point, and
the countermodel that a verified $\chi$ need not inhabit target standing.

### References

1. S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed.,
   Graduate Texts in Mathematics, vol. 5, Springer, 1998. <https://doi.org/10.1007/978-1-4757-4721-8>
2. J. H. Carroll, *The Finite Obstruction Calculus: Exact quotient diagnostics,
   dual witnesses, two-stage coherence, and transport (CODA-FOC)*, 2026. <https://doi.org/10.5281/zenodo.20492636>
3. J. H. Carroll, *Finite Descent Authority: Packets, Pipelines, and Seven
   Halt Guards: A proposal is not a decision (CODA-FDA)*, 2026. DOI not asserted.
4. C. E. Shannon, “A mathematical theory of communication,” *Bell System
   Technical Journal*, 27(3):379–423, 1948. <https://doi.org/10.1002/j.1538-7305.1948.tb01338.x>
5. P. Cousot and R. Cousot, “Abstract interpretation: a unified lattice
   model for static analysis of programs,” in *Proceedings of the 4th ACM SIGACT-SIGPLAN Symposium on Principles of Programming Languages (POPL)*,
   pp. 238–252, 1977. <https://doi.org/10.1145/512950.512973>
6. X. Leroy, “Formal verification of a realistic compiler,” *Commun. ACM*,
   52(7):107–115, 2009. <https://doi.org/10.1145/1538788.1538814>

<a id="part-cs"></a>

## CODA-CS (was ANA-104)

### Abstract

A fine observation can be forgotten to a coarse one: compose a forgetful
map after the fine look. If a query is already constant on the coarse
fibres, it is constant on the fine fibres. Two family observations agree
if and only if they agree at every index. Four Boolean pairs share two
first coordinates; the first coordinate does not determine the second.
Finite observations may fail to determine a query, and a missing
terminalizer blocks query authority. Writing a continuum name, or writing
a limit, does not by itself confer authority. Authorized glue of
overlapping shadows is not proved here.

### Introduction

It is easy to treat a blurry photo as the original. You sample a signal on
a grid; you keep the first coordinate of a pair; you write
$\lim_{n\to\infty}$ and talk as if that notation had answered the question
you actually asked. The coarse picture may be honest, and still forget
something.

A picture. States are Boolean pairs $X=\mathbf{2}\times\mathbf{2}$. The
fine look is the identity: you see both coordinates. The coarse look is
the first coordinate. Four dots collapse onto two. The query “what is the
second coordinate?” is constant on the identity fibres — each fibre is a
singleton — and is not constant on the first-coordinate fibres:
$(\mathsf{false},\mathsf{false})$ and $(\mathsf{false},\mathsf{true})$
share a first coordinate and disagree on the second.

A second picture. You have a fine look $\mathrm{fine}:X\to B$ and a
forgetful map $\mathrm{forget}:B\to A$. The composite
$\mathrm{forget}\circ\mathrm{fine}$ is the coarse look. If a query
$q:X\to Y$ cannot tell apart states that already look the same after
forgetting, then it also cannot tell apart states that look the same
before forgetting. Refinement preserves descent.

Aleph already owns this comparison. `Aleph.Discovery.FiberDescent.Refines` in `fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean` says that $p$ distinguishes at least what $q$ distinguishes. `fiberConstant_of_refines` says fibre constancy survives refinement. `obstruction_of_refines` says an obstruction at the finer report persists at the coarser report. `refinement_destroys_obstruction` is the countermodel in the other direction. A report adequate for one immediate requirement need not preserve distinctions required by later operations. For a supplied family of deterministic total operations, future-faithful compression is owned by `fm/lean/Aleph/0.2.3.1.5.FutureFaithfulCompression.lean`, including `FutureEq`. This paper does not rebuild that mathematics. The declarations were opened and not recompiled. ANA-667 is the parallel account of which distinctions a representation must retain.

The theory is refuted by any of: a query constant on coarse fibres that
splits a fine fibre; two family observations that agree as functions but
disagree at some index; a factor of the first-coordinate look that recovers
the second coordinate; a query-authority witness extracted from limit notation
alone.

### Notation

Throughout, the types are ordinary (they need not be finite).

- $X$ is a type of states.
- $A$ and $B$ are types of observations. $B$ is finer; $A$ is coarser.
- $\mathrm{fine}:X\to B$ is a fine look. $\mathrm{forget}:B\to A$ forgets.
- The coarse look is the composite $\mathrm{forget}\circ\mathrm{fine}:X\to A$.
- $q:X\to Y$ is a query: a function of the state whose value you want.
- $q$ is *fibre-constant* for a look $p:X\to P$ when $p(x)=p(y)$ implies
  $q(x)=q(y)$.
- $q$ *factors through* $p$ when there is $g:P\to Y$ with $g(p(x))=q(x)$
  for every $x$.
- A family of observations indexed by $I$ is a map
  $(i:I)\to (X\to P_i)$.

A **refinement** of a coarse look $p:X\to A$ is a pair
$(\mathrm{fine},\mathrm{forget})$ with $p=\mathrm{forget}\circ\mathrm{fine}$.

### 1. Forgetting a fine look

#### Definition CS-D1 — fibre constancy

$$
\mathsf{FiberConstant}(p,q)
:\iff
\forall x,y.\ p(x)=p(y)\ \Rightarrow\ q(x)=q(y).
$$

The Lean predicate is `Coda.FiberConstant`.

#### Definition CS-D2 — factorization

$$
\mathsf{Factors}(p,q)
:\iff
\exists g:P\to Y.\ \forall x.\ g(p(x))=q(x).
$$

The Lean predicate is `Coda.Factors`. Factorization is a function of the
observation. Fibre constancy is the consequence that equal observations
give equal answers.

#### Definition CS-D3 — refinement

A refinement of $p:X\to A$ is a fine look $\mathrm{fine}:X\to B$ and a
forgetful map $\mathrm{forget}:B\to A$ such that

$$
p=\mathrm{forget}\circ\mathrm{fine}.
$$

In pictures: take the fine photo, then blur it. The composite is the
coarse photo.

$$
\begin{array}{ccc}
X & \xrightarrow{\mathrm{fine}} & B \\
 & \searrow_{\mathrm{forget}\circ\mathrm{fine}} & \downarrow\mathrm{forget} \\
 & & A
\end{array}
$$

No extra data is created by writing the composite.

#### Lemma CS-L1 — factorization implies fibre constancy

If $\mathsf{Factors}(p,q)$, then $\mathsf{FiberConstant}(p,q)$.

**Proof.** Take a factor $g$. If $p(x)=p(y)$, then
$q(x)=g(p(x))=g(p(y))=q(y)$. This is Lean `Coda.factor_implies_constant`. □

The converse, through $P$ itself, can fail if $p$ is not surjective: a
function defined on the image $p(X)\subseteq P$ need not extend to a total
map on $P$ without additional choices. (When the target $Y$ is nonempty and
a classical default value can be chosen outside the image, a total extension
exists, but the distinction between image factorization and a canonical total
decoder remains relevant.) Through the image of $p$, fibre constancy is
sufficient to define a factor; that image lemma is not needed below.

### 2. If it already agrees coarsely, it agrees finely

#### Theorem CS-T1 — refinement preserves descent

If $q$ is fibre-constant for $\mathrm{forget}\circ\mathrm{fine}$, then
$q$ is fibre-constant for $\mathrm{fine}$.

**Proof.** Let $\mathrm{fine}(x)=\mathrm{fine}(y)$. Apply $\mathrm{forget}$:

$$
\mathrm{forget}(\mathrm{fine}(x))=\mathrm{forget}(\mathrm{fine}(y)).
$$

The hypothesis says $q(x)=q(y)$. This is Lean
`Coda.CS.refinement_preserves_descent`. □

In words: if the query already cannot see a distinction after blurring,
it cannot see that distinction in the sharp photo either. The sharp photo
has smaller fibres. Constancy on the larger fibres is the stronger
hypothesis.

A positive instance. Let $X=\mathbf{2}\times\mathbf{2}$, let
$\mathrm{fine}$ be the identity, let $\mathrm{forget}$ be first-coordinate
projection, and let $q$ itself be first-coordinate projection. Then $q$
equals the coarse look, so it is fibre-constant there, and Theorem CS-T1
gives fibre constancy on the identity.

A non-instance, not a counterexample. The second-coordinate query is
*not* fibre-constant on the coarse look, so the hypothesis of Theorem
CS-T1 fails. Section 4 records that failure as a collision.

### 3. Family observations agree pointwise

A family of looks, one per index $i\in I$, is a function of two arguments:
the index and the state. Two states can be compared by comparing the whole
family at once, or by comparing each look separately.

#### Theorem CS-T2 — family observation equality is pointwise

Let $\mathrm{observe}:(i:I)\to (X\to P_i)$ and let $x,y\in X$. Then

$$
\bigl(i\mapsto \mathrm{observe}_i(x)\bigr)
=
\bigl(i\mapsto \mathrm{observe}_i(y)\bigr)
\quad\text{if and only if}\quad
\forall i.\ \mathrm{observe}_i(x)=\mathrm{observe}_i(y).
$$

**Proof.** Left to right: apply the two functions at $i$. Right to left:
pointwise equality of functions is function extensionality. This is Lean
`Coda.CS.family_observation`. □

Sampling a signal at a list of times is a family of observations. Two
signals give the same sample list if and only if they agree at each sample
time. There is no extra agreement, sitting in the list as a whole, that
the pointwise comparisons missed. Writing the list as a single vector does
not create a new observation.

### 4. Four dots that look the same

Let $X=\mathbf{2}\times\mathbf{2}$. The four states, with the two
projections, are:

| pair | first | second |
|---|---|---|
| $(\mathsf{false},\mathsf{false})$ | $\mathsf{false}$ | $\mathsf{false}$ |
| $(\mathsf{false},\mathsf{true})$ | $\mathsf{false}$ | $\mathsf{true}$ |
| $(\mathsf{true},\mathsf{false})$ | $\mathsf{true}$ | $\mathsf{false}$ |
| $(\mathsf{true},\mathsf{true})$ | $\mathsf{true}$ | $\mathsf{true}$ |

The first-coordinate look has two fibres, each of size two:

$$
\mathrm{forget}^{-1}(\mathsf{false})
=
\{(\mathsf{false},\mathsf{false}),(\mathsf{false},\mathsf{true})\},
$$

$$
\mathrm{forget}^{-1}(\mathsf{true})
=
\{(\mathsf{true},\mathsf{false}),(\mathsf{true},\mathsf{true})\}.
$$

The identity look has four fibres, each a singleton. On the
$\mathsf{false}$ fibre the second coordinate takes both values. That is
the collision.

#### Theorem CS-T3 — the first coordinate does not determine the second

The second-coordinate query does not factor through first-coordinate
projection:

$$
\neg\mathsf{Factors}\bigl(x\mapsto x.1,\ x\mapsto x.2\bigr).
$$

**Proof.** The pair $(\mathsf{false},\mathsf{false})$ and the pair
$(\mathsf{false},\mathsf{true})$ have the same first coordinate and
different second coordinates. Lemma CS-L1 would make the seconds
agree. This is Lean `Coda.CS.finite_shadow_collision`, by
`Coda.collision_obstructs_factor`. □

Four dots, two shadows. The shadow does not recover the forgotten bit.

#### Theorem CS-T4 — the fine look can factor when the coarse look cannot

The second-coordinate query factors through the identity look, and does
not factor through first-coordinate projection:

$$
\mathsf{Factors}\bigl(x\mapsto x,\ x\mapsto x.2\bigr)
\quad\text{and}\quad
\neg\mathsf{Factors}\bigl(x\mapsto x.1,\ x\mapsto x.2\bigr).
$$

**Proof.** The factor through the identity is second-coordinate projection
itself. The negative conjunct is Theorem CS-T3. This is Lean
`Coda.CS.refinement_strict_countermodel`. □

Refinement can split a fibre that the coarse look collapsed. That is the
whole gap between the blurry photo and the original. It is not a licence
to treat the original as having been recovered from the blur.

### 5. Limit notation is not an answer

A named continuum object — a signal $X$, a sequence, a written limit
$\lim_{n\to\infty}x_n$ — is a name. A query $q$ is a function you would
like to evaluate. Finite observations may fail to determine a query
(Theorems CS-T3 and CS-T4). A missing terminalizer flag is an operational boundary, recorded below. It is not a theorem that the query is mathematically undetermined.

#### Operational boundary CS-T5 — missing terminalizer blocks query authority

For every signal $X$, query $q$, and bridge record $b$, if
$b.\mathrm{has\_local\_terminalizer} = \mathsf{false}$, then
$\neg\mathsf{HasQueryAuthority}(X, q, b)$, where
$\mathsf{HasQueryAuthority}$ is the conjunction of the eight declared
admissibility flags. In particular, writing a continuum object and a query
does not manufacture authority when the terminalizer flag is missing.

**Proof.** The authority predicate $\mathsf{HasQueryAuthority}(X, q, b)$
evaluates $b.\mathrm{isAllAdmissible} = \mathsf{true}$, requiring all eight
flags to hold simultaneously. When
$b.\mathrm{has\_local\_terminalizer} = \mathsf{false}$, the conjunction evaluates
to false. This is the pointwise Lean theorem
`terminalizer_absence_blocks_query_authority` in `CodaCs`. The existential
form `continuum_limit_does_not_create_authority` witnesses this with
`unadmitted_bridge_packet`. □

The witness is small on purpose. The constant-zero query has a uniquely
determined mathematical value that factors through every profile, yet query
authority is refused because the authorization flag is missing: lack of
authority is an administrative refusal, not mathematical nondetermination
of values (which is governed by the fibre collision in Theorem CS-T3).
Limit notation is the same kind of naming. It does not fill the missing flag,
and it does not pick the forgotten second coordinate of Section 4. A family
of ever-finer sample grids is a family of observations in the sense of
Theorem CS-T2: agreement is still pointwise at each grid. The written limit
is not an extra sample.

### 6. Computational companion

The production module `code/cs/coda_cs_core.py` records finite sample profiles
of named signals, checks fibre constancy on a finite list of test signals,
and refuses a query when a declared local terminalizer is missing.
Arithmetic is exact rational; floats and booleans in scalar position raise
`TypeError`.

The shipped quadrature on the grid $\{0,1/4,1/2,3/4,1\}$ with $X(t)=2t$
at those nodes is

$$
0^2\cdot\frac14
+
\bigl(\tfrac12\bigr)^2\cdot\frac14
+
1^2\cdot\frac14
+
\bigl(\tfrac32\bigr)^2\cdot\frac14
=
\frac{7}{8}.
$$

Two signals that match on the grid match on that query. Dropping the nodes
$1/4$ and $3/4$ is $\mathrm{forget}$ after the five-point look: a second
signal may then differ at the dropped nodes and still match the coarse
energy, while a query that reads $X(1/4)$ does not. That is a finite
replay of fibre constancy and of Theorem CS-T3, not a theorem about every
function $[0,1]\to\mathbb{R}$.

Lean files in `lean4/`:

- records for signals, profiles, and shadow packets;
- fibre constancy from factorization;
- `Algebra.lean` — self-contained definitions and proofs of Definitions CS-D1–D3, Lemma CS-L1, and Theorems CS-T1–T4;
- `L01ContinuumNonCreation.lean` — Theorem CS-T5;
- `Core.lean` — re-exports the files above.

There are no `sorry` stubs in those files. The reconstruction theorems use
the ordinary Lean kernel.

Adversarial tests include: two signals with the same profile and different
query values; a factored evaluator that disagrees with the query; a missing
local terminalizer; leftover $0$ and a positive leftover on a two-row
cochain example; float rejection.

Software package version `1.2.0` corresponds to Manuscript `v1.2` Pre-Print
(previously indexed under internal engine tag `3.0.0`; synchronized to `1.2.0`
across `pyproject.toml`, `CITATION.cff`, and Lake for release distribution
consistency).

### 7. Limitations

CS-T1–CS-T4 concern refinement, pointwise observation equality, and
explicit profile collisions. CS-T5 states that a missing terminalizer
makes the declared eight-flag query-authority predicate false. It does
not imply that the query lacks a uniquely determined mathematical
value. They hold for ordinary functions of types.

Authorized glue of overlapping shadows — the H3'' lemma — is not proved
here.

A written limit is a name. Theorem CS-T5 is a refusal to treat that name
as a query-authority witness, not a construction of a topological limit,
and not a uniqueness theorem for actual analysis.

### References

1. S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed.,
   Springer, 1998. <https://doi.org/10.1007/978-1-4757-4721-8>
2. A. Grothendieck, “Technique de descente et théorèmes d'existence en
   géométrie algébrique,” Séminaire Bourbaki, 1959.
3. J. H. Carroll, *Meta & Universal Re-Presentation: Commuting
   Squares, Composition, and Irreversible Forgetting: A commuting square is
   not target standing (CODA-MUR)*, 2026.
4. J. H. Carroll, *Omniversal Re-Presentation: Re-Presentations Transport
   Rules (CODA-OR)*, 2026.
5. P. Cousot and R. Cousot, “Abstract interpretation: a unified lattice
   model for static analysis of programs,” in *POPL*, 1977.

<a id="part-csq"></a>

## CODA-CS-Q (was ANA-103)

### Abstract

A query factors through a sample profile on the image of that profile if
and only if it is constant on the fibres. The honest reverse is a map out
of the image: a value together with a witnessing state. A total factor on
the whole observation space needs a section of the profile, or a choice
on the unused labels. If a decoder is everywhere within $\varepsilon$ of
the query, two states with the same profile have query values at most
$2\varepsilon$ apart. A Lipschitz query cannot change faster than its
constant times the input gap. Sampling a real function at $0$ and at $1$
does not determine its value at $1/2$: the zero function and
$t(1-t)$ agree at the endpoints and disagree in the middle. Named maps in
the package agree when they are the query and the factored composite.
General authority terminalizers are not proved. Authorized glue of
overlapping shadows is not proved here.

### Introduction

It is easy to treat a short sample list as a curve. You write down
$f(0)$ and $f(1)$, or a blurry decoder that almost recovers a query, and
talk as if the missing values had been filled in. Two numbers are two
numbers. An approximate decoder is an approximate decoder. Neither object
is an arbitrary function of the state.

A picture. Look at real functions only at the endpoints $0$ and $1$. The
zero function and the hump $t(1-t)$ both sample to $(0,0)$. At the
midpoint the first is $0$ and the second is $1/4$. The two-dot profile
does not determine the midpoint query.

A second picture. Suppose a decoder $g$, reading only the profile, stays
within $\varepsilon$ of the true query at every state. On a fibre the
profile does not move, so the two query values are each within
$\varepsilon$ of the same decoded number. The triangle inequality puts
them at most $2\varepsilon$ apart. At $\varepsilon=0$, the query values
have distance zero; equality of values additionally requires metric separation.

A third picture. If the query itself is Lipschitz with constant $K$, then
states at distance at most $\varepsilon$ have query values at most
$K\varepsilon$ apart. Nearby inputs give a bounded change of answer. That
bound is not an identification of the two answers.

The theory is refuted by any of: a query that factors through a profile
while splitting a fibre; a well-defined image factor whose values depend
on the choice of witness in a fibre; a decoder within $\varepsilon$ whose
fibre collision exceeds $2\varepsilon$; a Lipschitz query that outruns
its constant; a rule that reads $f(1/2)$ off the pair $(f(0),f(1))$ for
every real function $f$; or a total factor on unused observation labels
constructed from fibre constancy alone.

This note does not derive quantum mechanics.

### Notation

Throughout, the types are ordinary.

- $X$ is a type of states. $P$ is a type of observations. $Y$ is a type
  of answers.
- $p:X\to P$ is a *profile*: a sample map, a coarse look, a list of
  coordinates you actually hold.
- $q:X\to Y$ is a *query*: the function of the state whose value you
  want.
- $q$ is *fibre-constant* for $p$ when $p(x)=p(y)$ implies $q(x)=q(y)$.
- $q$ *factors through* $p$ when there is $g:P\to Y$ with $g(p(x))=q(x)$
  for every $x$.
- The *image* of $p$ is the subtype of those $z\in P$ for which some
  $x\in X$ has $p(x)=z$. A point of the image may be written as a pair
  $(z,x)$ with $p(x)=z$.
- When $Y$ carries a pseudometric, $\mathrm{dist}$ denotes its distance.
- When $X$ and $Y$ both carry pseudometrics, $q$ is *Lipschitz with
  constant* $K\ge 0$ when $\mathrm{dist}(q(x),q(a))\le K\cdot\mathrm{dist}(x,a)$
  for all $x,a$.

A **decoder** of $q$ through $p$ is a map $g:P\to Y$. It is an
*$\varepsilon$-decoder* when $\mathrm{dist}(q(x),g(p(x)))\le\varepsilon$
for every $x$. Exact factorization is the case $\varepsilon=0$ with
equality of values rather than a distance bound.

### 1. Factorization on the image is fibre constancy

Fibre constancy is the statement that equal observations give equal
answers. Factorization through the whole of $P$ is stronger: it supplies
an answer even at observation labels that no state produces. Through the
image, the two statements match.

#### Theorem CSQ-T1 — exact on the image

Let $p:X\to P$ and $q:X\to Y$. The following are equivalent.

1. There is a map $g$ from the image of $p$ to $Y$ such that
   $g(p(x))=q(x)$ for every $x$.
2. $q$ is fibre-constant for $p$.

**Proof.** From (1) to (2): if $p(x)=p(y)$, then $p(x)$ and $p(y)$ are
the same image point, so $q(x)=g(p(x))=g(p(y))=q(y)$.

From (2) to (1): given an image point $z=p(x)$, set $g(z)=q(x)$. If
$z=p(x)=p(y)$, fibre constancy gives $q(x)=q(y)$, so the value does not
depend on which preimage was used. Lean `Coda.CSQ.ImagePoint` bundles the
observed value, an explicit witness, and a proof of the profile equality.
`Coda.CSQ.ImageFactor` requires both recovery and invariance under equal
profile values. This direct witness proof uses no choice of a range preimage.

This is Lean `Coda.CSQ.exact_on_image`.
The package form is `CodaCsQ.factorization_iff_fiber_constancy_on_image`.
$\square$

A total factorization $q=g\circ p$ with $g$ defined on all of $P$ still
implies fibre constancy: if $p(x)=p(y)$, then
$q(x)=g(p(x))=g(p(y))=q(y)$. That direction does not use the image. Lean
name: `CodaCsQ.factorization_implies_fiber_constancy`.

Two image factors that both recover $q$ are equal. Every image point is
$p(x)$ for some $x$, so both maps send it to $q(x)$. That is Lean
`Coda.CSQ.image_factor_unique`.

### 2. A blurry decoder still bounds collisions

Exact factorization has zero error; the converse needs metric separation. An approximate decoder does
not make the query constant on fibres. It does bound how far the query
can move.

#### Theorem CSQ-T2 — collision distance is at most $2\varepsilon$

Let $Y$ be a pseudometric space, let $g:P\to Y$, and suppose

$$
\mathrm{dist}\bigl(q(x),g(p(x))\bigr)\le\varepsilon
\quad\text{for every }x\in X.
$$

If $p(x)=p(y)$, then

$$
\mathrm{dist}\bigl(q(x),q(y)\bigr)\le 2\varepsilon.
$$

**Proof.** The triangle inequality through the decoded value at $p(x)$
gives

$$
\mathrm{dist}(q(x),q(y))
\le
\mathrm{dist}(q(x),g(p(x)))
+
\mathrm{dist}(g(p(x)),q(y)).
$$

The first summand is at most $\varepsilon$ by hypothesis. For the second,
$p(x)=p(y)$ and symmetry of distance turn
$\mathrm{dist}(g(p(x)),q(y))$ into $\mathrm{dist}(g(p(y)),q(y))$, which
is at most $\varepsilon$ again. This is Lean
`Coda.CSQ.approximate_collision_bound`. $\square$

#### Corollary CSQ-C1 — obstruction lower bound

Under the hypotheses of CSQ-T2, if $p(a)=p(b)$, then

$$\varepsilon\ge\frac12\mathrm{dist}\bigl(q(a),q(b)\bigr).$$

**Proof.** CSQ-T2 gives $\mathrm{dist}(q(a),q(b))\le 2\varepsilon$. The displayed bound is that inequality rearranged. The distance is part of the supplied pseudometric. The corollary does not construct a metric from a witnessed difference. $\square$

When $\varepsilon=0$, the collision distance bound yields $\mathrm{dist}(q(x), q(y)) \le 0$, hence $\mathrm{dist}(q(x), q(y)) = 0$ by nonnegativity of pseudometrics. In a general pseudometric space where distinct answers can sit at distance zero (for instance, an indiscrete pseudometric where $\mathrm{dist}(a,b)=0$ for all $a, b$), zero decoder error does not imply that $q(x)$ and $q(y)$ are equal as elements. Value equality $q(x) = q(y)$ strictly requires the target space to satisfy the metric separation axiom ($\mathrm{dist}(a, b) = 0 \implies a = b$). When metric separation holds and $\varepsilon=0$, zero error implies that $q$ is constant on every fibre, and Theorem CSQ-T1 supplies a well-defined image factor. Lean formalizes this separation in `Coda.CSQ.metric_zero_error_implies_equality` and exhibits the indiscrete separation failure in `Coda.CSQ.pseudometric_zero_error_does_not_imply_equality`. A positive $\varepsilon$ is not that factor. The two query values may still differ; they just cannot differ by more than twice the decoder error.

A finite replay. Let $p$ be parity on the integers $\{2,4\}$, let
$q$ be the identity, and let $g$ send evenness to $3$. Then
$|2-3|=1$ and $|4-3|=1$, so $\varepsilon=1$ works, and
$|4-2|=2\le 2\varepsilon$. The decoder is blurry. The fibre still
collides.

### 3. Nearby inputs, nearby answers

The collision bound of Theorem CSQ-T2 controls the query on a fibre of
$p$. A Lipschitz hypothesis on $q$ itself controls the query when the
*inputs* are close, whether or not they share a profile.

#### Theorem CSQ-T3 — Lipschitz access

Let $X$ and $Y$ be pseudometric spaces, and let $q:X\to Y$ be Lipschitz
with constant $K\ge 0$. If $\mathrm{dist}(x,a)\le\varepsilon$, then

$$
\mathrm{dist}\bigl(q(x),q(a)\bigr)\le K\varepsilon.
$$

**Proof.** Lipschitz says
$\mathrm{dist}(q(x),q(a))\le K\cdot\mathrm{dist}(x,a)$. The right-hand
side is at most $K\varepsilon$ because $K$ and $\varepsilon$ are
nonnegative. Lean `Coda.CSQ.lipschitz_access` proves the more abstract
ordered-carrier implication for a monotone scale function. Taking the scale
to be multiplication by $K\ge0$ gives the displayed mathematical argument;
the package does not instantiate that abstract structure with real metrics. $\square$

Take $q(t)=2t$ on $\mathbb{Q}$ with the usual metric, and $K=2$. The
points $1/2$ and $2/5$ are $1/10$ apart, and the query values $1$ and
$4/5$ are $1/5$ apart, which is exactly $K$ times the input gap. The
bound is sharp on this pair. It still does not say that $q(1/2)$ equals
$q(2/5)$.

Lipschitz access is not fibre constancy. The integer states $2$ and $4$
share the parity profile and have usual distance $2$. CSQ-T3 bounds the
change of a Lipschitz query on these states; it does not force equality.
Theorem CSQ-T2, or exact factorization, is the fibre statement.

### 4. Two dots do not make a curve

Let the state space be the type of functions $\mathbb{R}\to\mathbb{R}$.
The *two-dot profile* is

$$
p(f)=\bigl(f(0),f(1)\bigr).
$$

The *midpoint query* is $q(f)=f(1/2)$.

#### Theorem CSQ-T4 — endpoint samples do not determine the midpoint

The midpoint query does not factor through the two-dot profile:

$$
\neg\,\mathsf{Factors}\bigl(f\mapsto(f(0),f(1)),\ f\mapsto f(1/2)\bigr).
$$

**Proof.** Let $f$ be the zero function, and let $g(t)=t(1-t)$. Then

$$
f(0)=f(1)=0=g(0)=g(1),
$$

so $p(f)=p(g)$, while $f(1/2)=0$ and $g(1/2)=(1/2)(1/2)=1/4$. A factor
through $p$ would have made the midpoint values agree. $\square$

**Formal scope.** `Coda.CSQ.samples_not_query` proves the Boolean analogue
for functions `Point3 → Bool`: two observed coordinates do not determine a
third coordinate. The real-function quadratic argument above is a prose
proof, with exact rational midpoint checks in the companion tests; it is
not the statement of that Lean declaration.

Two dots, one missing height. The sample pair $(0,0)$ is honest. It is
shared by more than one curve. Reading $f(1/2)$ off that pair is a guess,
not a factor.

The same obstruction, in a discrete costume, is Theorem CS-T3 of the CS
companion: four Boolean pairs, first-coordinate projection, second
coordinate not a function of the first. Family observations still agree
pointwise and only pointwise (CS-T2). Metric completion and midpoint
enclosure, in the Q companion, supply completed points and interval
bounds; they do not cancel Theorem CSQ-T4.

A finite quadrature that uses only the listed nodes *does* factor through
those nodes, because it is a function of the samples. On the grid
$\{0,1/4,1/2,3/4\}$ with $X(t)=2t$ at those nodes, the energy

$$
0^2\cdot\frac14
+
\bigl(\tfrac12\bigr)^2\cdot\frac14
+
1^2\cdot\frac14
+
\bigl(\tfrac32\bigr)^2\cdot\frac14
=
\frac78
$$

is constant on the fibre of that four-dot profile. Replacing the grid
function by another function with the same four samples does not change
the number. Replacing the query by “value at $1/8$”, a node the profile
does not hold, returns the obstruction of Theorem CSQ-T4.

### 5. A total factor needs an extension

Theorem CSQ-T1 gives a factor on the image. The unused part of $P$ is not
the image. Assigning answers there is extra data.

#### Theorem CSQ-T5 — fibre constancy need not extend to the whole codomain

There exist $p$ and $q$ such that $q$ is fibre-constant for $p$, and $q$
does not factor through $p$ as a map out of the whole observation type.

**Proof.** Take the empty type as $X$ and as $Y$, and take the unit type
as $P$. There is a unique $p$ and a unique $q$. Fibre constancy holds
vacuously: there are no states to compare. A total factor would be a map
from the unit type to the empty type, sending the unused label to an
answer that does not exist. This is Lean
`Coda.CSQ.whole_codomain_needs_extension`. $\square$

The empty example is extreme on purpose. A inhabited companion is the
same point with more room to write. Let $X$ be a singleton $\{a\}$, let
$P=\{0,1\}$, let $p(a)=0$, and let $q(a)=7$. Fibre constancy holds — there
is only one state — and the image factor is $g(0)=7$. Nothing in that data
selects $g(1)$. A section of $p$ would pick, for every label, a state
mapping to it; here $1$ has no preimage. A choice of a default answer in
$Y$ would fill the complement. Either piece of extra data produces a
total $g:P\to Y$. Neither piece is fibre constancy.

If $Y$ is nonempty, classical choice does fill the complement: use the
image factor on the range, and pick any element of $Y$ off the range.
That is Lean `Coda.CSQ.total_factor_of_inhabited`. It is a total factor
from a nonempty-target hypothesis and choice, not from fibre constancy
alone. The image reverse remains the reverse that does not invent answers
at unused labels.

Aleph records the total-factor boundary as `Aleph.Discovery.FiberWidth.factors_iff_recoverable_and_nonempty_of_nonempty_report` in `fm/lean/Aleph/0.2.1.3.1.FiberWidth.lean`:

$$\operatorname{Factors}(p,q)\iff\operatorname{Recoverable}(p,q)\land(\operatorname{Nonempty} R\implies\operatorname{Nonempty} Q).$$

The statement was opened and not recompiled. It is not the same construction as this paper's witnessed image point, and it is not ANA-100's subtype image with classical selection. The empty-source counterexample of CSQ-T5 stays. It separates `Empty` from `Unit`: fibre constancy on an empty source does not produce a map from `Unit` to `Empty`.

### 6. Named maps, not a general terminal theorem

The package Lean records two named maps of the same type, written
$\tau_Q$ and $\tau_{\mathrm{CS}}$, and the pointwise statement that they
agree. If those maps are chosen to be the query $q$ and the composite
$\bar{q}\circ p$, then factorization $q=\bar{q}\circ p$ is exactly their
agreement.

Agreement is not automatic from other flags. The identity on the Booleans
and the constant-true map disagree at `false`, even if three surrounding
propositions are true. The two package theorems are named in
`lean4/Coda/CsQ/T03NamedTerminalizers.lean`.

General authority terminalizers are not proved.

### 7. Computational companion

The companion module `code/csq/coda_cs_q_bridge_core.py` records a finite
sample profile, checks fibre constancy on a listed domain, and, when that
check passes, builds an image lookup for the query. Asking the lookup at
a profile that never occurred raises an error: that is the total-reverse
refusal of Section 5, on a finite list. Exact arithmetic routines use rational scalars;
floats and booleans in scalar position raise `TypeError`.
Each solve copies the finite domain and records each profile/query pair once.
Its factor is defined only on that observed `Prof(D)`, returns detached values,
and raises `KeyError` on an unobserved profile. It assumes deterministic,
non-mutating callables and hashable profiles with stable equality; it does
not certify future changes to state or callable behavior. Admission flags
require actual booleans. `ImagePoint` requires a profile binding, rechecks its
witness, and reads a supplied factor; constructing a point alone proves no
fibre constancy.

On the four-node quadrature of Section 4 the calculator returns $7/8$
and reports fibre constancy. On the two-dot domain
$\{\,t\mapsto 0,\ t\mapsto t(1-t)\,\}$ it refuses a midpoint factor. On
the parity domain of Section 1 a query that depends only on evenness
acquires an image factor; the identity query does not.

The same module stores a finite checklist of named hypotheses: the sample
list is nonempty, declared transitions agree on the listed states, a
completion flag is set, a Boolean flag declares the continuum debts paid, the query is constant on realized fibres, two routes are declared
to agree, a reflection flag is set, and two named maps are compared
pointwise. That checklist is a record of hypotheses. It is not a proof
that each hypothesis holds in analysis.

Lean files in `lean4/`:

- `Algebra.lean` — exact image equivalence and uniqueness, abstract
  distance bounds, the Boolean CSQ-T4 analogue, and extension results;
- `T01FactorizationFiberConstancy.lean` — image reverse as
  `ImagePoint`;
- `T02BridgeAdmissibility.lean` — 14-schema and 8-step admission audit;
- `T03NamedTerminalizers.lean` — named maps of Section 6;
- `Core.lean` — re-exports the files above.

There are no `sorry` stubs in those reconstruction theorems. The
statements use the ordinary Lean kernel.

Adversarial tests include: a query that splits a fibre; a decoder treated
as exact factorization; two named maps that disagree; a midpoint read off
endpoint samples; float rejection.

### 8. Limitations

The reconstruction theorems are an image-restricted equivalence of
factorization with fibre constancy; a $2\varepsilon$ collision bound for
an $\varepsilon$-decoder; a Lipschitz bound for nearby inputs; an
explicit two-function collision at the midpoint; and a witness that fibre
constancy need not extend off the image. They hold for ordinary functions
of types, and for pseudometric targets where a distance is used.

Authorized glue of overlapping shadows — the H3'' lemma — is not proved
here.

Translation semigroups, action semigroups, and Hamilton–Jacobi generators
are not theorems of this note.

The Python companion checks finite domains and exact rationals. It does
not construct a factor for an arbitrary map of types, and it does not
decide equality of arbitrary reals.

A Lipschitz constant is extra data. Theorem CSQ-T3 uses it. An arbitrary
query $\mathbb{R}\to\mathbb{R}$ need not be Lipschitz, and Theorem CSQ-T4
is then the obstruction that remains.

### References

1. S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed.,
   Springer, 1998. <https://doi.org/10.1007/978-1-4757-4721-8>
2. W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw-Hill,
   1976.
3. J. H. Carroll, *The Continuum Shadow: Continuum Re-presentations that
   Descend to the Finite Calculus (CODA-CS)*, 2026.
4. J. H. Carroll, *The Continuum: Continuum Representations via Completion
   and Enclosure (CODA-Q)*, 2026.
5. A. Grothendieck, “Technique de descente et théorèmes d'existence en
   géométrie algébrique,” Séminaire Bourbaki, 1959.

<a id="part-q"></a>

## CODA-Q (was ANA-102)

### Abstract

The metric completion of a metric space is complete, and the original space
is dense in it. The usual embedding $\mathbb{Q}\to\mathbb{R}$ extends to an
isometry of the completion of the rationals onto the real line. A uniformly
continuous map into a complete metric space extends uniquely along that
completion. If $lo\le x\le hi$, the midpoint of the interval is never farther
from $x$ than half the width. A returned midpoint is not the enclosed number.
A finite list of samples does not determine an arbitrary continuum query;
that obstruction is recorded in the CS and CS–Q companions, not proved again
here.

### Introduction

It is easy to treat a completed name as an answered query. You write
$\sqrt{2}$, or $\widehat{\mathbb{Q}}$, or a midpoint $(lo+hi)/2$, and talk as
if the notation had selected every value you might later ask for. Completion
adds limit points. Enclosure names an interval. Neither act evaluates an
arbitrary function of the completed point.

A picture. Start with the rational interval $[1,2]$. The unknown $\sqrt{2}$
lies in it, because $1^2=1\le 2$ and $2^2=4\ge 2$. The midpoint is $3/2$.
Squaring is exact:

$$
\bigl(\tfrac{3}{2}\bigr)^2=\tfrac{9}{4}>\ 2,
$$

so $\sqrt{2}$ lives in $[1,3/2]$, not at $3/2$. Half the width is $1/2$, and

$$
\bigl|\sqrt{2}-\tfrac{3}{2}\bigr|\le\tfrac12
$$

is the enclosure bound, not an identification.

A second picture. Rational numbers $1, 7/5, 17/12, 41/29,\ldots$ can be
chosen so that later terms lie close to one another. No rational squares to
$2$. Completing $\mathbb{Q}$ adds the missing limit. The completed object is
a point of a complete metric space. It is not, by itself, the value of a
query that was never shown to be constant on the finite samples you actually
hold.

The theory is refuted by any of: a metric completion that fails to be
complete; an original space that fails to be dense in its completion; a
failure of the rational-completion map to be an isometry into $\mathbb{R}$;
a point of $[lo,hi]$ whose distance to the midpoint exceeds $(hi-lo)/2$; a
midpoint treated as equal to the enclosed number; or a finite sample list
treated, in this note, as determining an arbitrary continuum query.

This note does not derive quantum mechanics.

### Notation

- $(X,d)$ is a metric space. Distances take values in $[0,\infty)$.
- A sequence $(x_n)$ in $X$ is *Cauchy* when for every $\varepsilon>0$ there
  is $N$ such that $d(x_m,x_n)<\varepsilon$ whenever $m,n\ge N$.
- Two Cauchy sequences $(x_n)$ and $(y_n)$ are *equivalent* when
  $d(x_n,y_n)\to 0$.
- $\widehat{X}$ denotes a metric completion of $X$. In the Cauchy-sequence
  presentation, its points are equivalence classes of Cauchy sequences, and
  the distance of classes is $\lim_n d(x_n,y_n)$. The library implementation
  uses the Hausdorff completion of the underlying uniform space; the
  Cauchy-sequence argument is the mathematical content.
- $i:X\to\widehat{X}$ sends $x$ to the class of the constant sequence $x,x,x,\ldots$
  (equivalently, the image of $X$ under the completion map).
- $\mathbb{Q}$ and $\mathbb{R}$ carry their usual metrics, $|x-y|$.
- For $lo,hi,x\in\mathbb{R}$, the *midpoint* is $(lo+hi)/2$ and the *half-width*
  is $(hi-lo)/2$.

A **rational enclosure** of a real $x$ is a pair of rationals $lo\le hi$ with
$lo\le x\le hi$. The enclosed point need not be rational. The endpoints are
finite data.

### 1. Metric completion is complete and dense

#### Theorem Q-T1 — completion is complete, isometric, and dense

Let $X$ be a metric space, and let $\widehat{X}$ be its metric completion.
Then $\widehat{X}$ is a complete metric space, the map $i:X\to\widehat{X}$ is
an isometry, and the image of $i$ is dense.

**Proof.** In the Cauchy-sequence presentation, set

$$
d\bigl([(x_n)],[(y_n)]\bigr)
:=
\lim_n d(x_n,y_n).
$$

The real sequence $n\mapsto d(x_n,y_n)$ is Cauchy by the triangle inequality,
so the limit exists. Replacing either sequence by an equivalent one does not
change the limit. The distance is zero exactly on the chosen equivalence
relation, so the quotient is separated. Constant sequences preserve distances,
so $i$ is an isometry.

For density: given a class $[(x_n)]$, the constant sequences $i(x_N)$ for
large $N$ approach it, because $(x_n)$ is Cauchy: $d(i(x_N),[(x_n)])=\lim_m
d(x_N,x_m)$, which is small for large $N$.

For completeness: if $(z_k)$ is Cauchy in $\widehat{X}$, choose $x_k\in X$
with $d(i(x_k),z_k)<2^{-k}$. Then for $k\le \ell$,

$$
d(x_k,x_\ell)
\le
d\bigl(i(x_k),z_k\bigr)+d(z_k,z_\ell)+d\bigl(z_\ell,i(x_\ell)\bigr)
<
2^{-k}+d(z_k,z_\ell)+2^{-\ell}.
$$

The middle term is small for large $k,\ell$ because $(z_k)$ is Cauchy, so
$(x_k)$ is Cauchy in $X$. Its class $z$ satisfies $d(z_k,z)\to 0$ by the
same estimate with $z$ in place of $i(x_\ell)$ for large $\ell$.

Lean statements, wrapping mathlib's uniform completion:

- `Coda.Q.completion_complete`
- `Coda.Q.completion_isometry`
- `Coda.Q.completion_dense`

$\square$

Completeness is not compactness. Density is not a computable selection rule
for an arbitrary presented metric space. The construction does not make an
arbitrary sequence Cauchy.

### 2. Completing the rationals

Equip $\mathbb{Q}$ with the metric $|p-q|$. The ordinary inclusion
$\mathbb{Q}\to\mathbb{R}$ is an isometry, and $\mathbb{R}$ is complete. Extending
that inclusion along the completion of $\mathbb{Q}$ produces a map

$$
F:\widehat{\mathbb{Q}}\longrightarrow\mathbb{R}.
$$

#### Theorem Q-T2 — the rational completion maps isometrically onto $\mathbb{R}$

$F$ is an isometry, $F(i(q))=q$ for every rational $q$, and $F$ is bijective.

**Proof.** The inclusion $\mathbb{Q}\to\mathbb{R}$ is uniformly continuous, as
it is an isometry. The uniformly continuous extension $F$ therefore agrees
with the inclusion on $\mathbb{Q}$: that is $F(i(q))=q$. Distances among
completed points are limits of rational distances, and $F$ preserves those
limits, so $F$ is an isometry, hence injective.

The image of $F$ contains every rational, and the rationals are dense in
$\mathbb{R}$, so the image is dense. An isometric image of a complete metric
space is closed: a convergent sequence of image points is Cauchy, the inverse
images are Cauchy, and completeness of $\widehat{\mathbb{Q}}$ supplies their
limit. A closed dense subset of $\mathbb{R}$ is $\mathbb{R}$. Thus $F$ is
surjective.

Lean:

- `Coda.Q.rational_completion_coe`
- `Coda.Q.rational_completion_isometry`
- `Coda.Q.rational_completion_surjective`
- `Coda.Q.rational_completion_bijective`

$\square$

This identifies a constructed metric completion of $\mathbb{Q}$ with the
existing real line, as metric spaces. It does not bootstrap the field
operations of $\mathbb{R}$ from a primitive relation, and it does not supply
an algorithm that decides equality of arbitrary completed points.

### 3. Extending a uniformly continuous map

Two tracks stay separate. The exact finite track uses rational intervals, bisection, certified enclosure, explicit finite computation, and a finite error certificate. The analytic track uses a supplied metric space, Cauchy sequences, completion, ordinary uniform continuity, and an analytic existence theorem. The passage $(X,d)\mapsto\widehat X$ belongs to the analytic track. It is not a consequence of a primitive witnessed distinction.

The Lean names `Coda.Q.extension_*` and `Coda.Q.rational_completion_*` are package wrappers. `fm/lean/Aleph` contains a file named `Completion.lean` whose opened declarations concern represented states, distinctions, augmentations, and repairs. That file is not metric completion. Mathlib completion wrappers used by this paper stay external analytic mathematics until a separate ownership audit says otherwise. The name CODA-Q does not import a quantum interpretation.

Theorem Q-T3 uses ordinary uniform continuity. That hypothesis is enough for the extension theorem. It does not by itself supply an executable modulus of continuity. An effective modulus is additional computational data.

#### Theorem Q-T3 — unique uniformly continuous extension

Let $f:X\to Y$ be uniformly continuous, and let $Y$ be a complete metric
space. Then there is a uniformly continuous extension
$\widehat{f}:\widehat{X}\to Y$ with $\widehat{f}(i(x))=f(x)$ for every
$x\in X$. If $g:\widehat{X}\to Y$ is uniformly continuous and agrees with $f$
on $X$, then $g=\widehat{f}$.

**Proof.** Uniform continuity sends Cauchy sequences to Cauchy sequences and
sends equivalent sequences to equivalent image sequences. Set
$\widehat{f}([(x_n)])=\lim_n f(x_n)$. Completeness of $Y$ supplies the limit.
Constant sequences give agreement on $X$. Given a target tolerance, choose a
source tolerance from uniform continuity; density of $X$ and the triangle
inequality transfer the same control to $\widehat{f}$. For uniqueness,
approximate a completed point by original points. Metric limits are unique,
so any two uniformly continuous extensions that agree on $X$ agree
everywhere.

Lean (the agreement theorem requires uniform continuity of $f$):

- `Coda.Q.extension_agrees`
- `Coda.Q.extension_uniformly_continuous`
- `Coda.Q.extension_unique`

$\square$

A function name without a uniform-continuity hypothesis is not this
extension. Lipschitz maps are uniformly continuous, so a Lipschitz query on
$\mathbb{Q}$ extends; an arbitrary function $\mathbb{Q}\to\mathbb{R}$ need
not.

### 4. Squeezing a number between two rationals

Existence of $\widehat{\mathbb{Q}}$ does not, by itself, print digits. For a
selected point one can still keep two rationals around it and shrink the
gap.

#### Theorem Q-T4 — midpoint enclosure

If $lo\le x\le hi$, then

$$
\biggl|x-\frac{lo+hi}{2}\biggr|
\le
\frac{hi-lo}{2}.
$$

**Proof.** Subtracting the midpoint from the two inequalities $lo\le x$ and
$x\le hi$ gives

$$
-\frac{hi-lo}{2}
\le
x-\frac{lo+hi}{2}
\le
\frac{hi-lo}{2},
$$

which is the claimed absolute-value bound. Lean: `Coda.Q.enclosure_error`. $\square$

The bound is sharp: $x=lo$ and $x=hi$ both attain it. Equality at an
endpoint is not a reason to treat the midpoint as $x$.

#### Definition Q-D1 — one bisection step for $\sqrt{2}$

Start with rationals $0\le lo\le hi$. Let $m=(lo+hi)/2$. Replace the pair by
$(m,hi)$ if $m^2\le 2$, and by $(lo,m)$ otherwise. All comparisons are
rational.

#### Theorem Q-T5 — the bisection step keeps $\sqrt{2}$ and halves the width

Suppose $0\le lo\le\sqrt{2}\le hi$. The step of Definition Q-D1 again
produces nonnegative endpoints containing $\sqrt{2}$, and the new width
equals $(hi-lo)/2$.

**Proof.** The midpoint $m$ is nonnegative. On $[0,\infty)$ the map
$t\mapsto t^2$ is increasing, so $m^2\le 2$ if and only if $m\le\sqrt{2}$.
If $m^2\le 2$, the new interval is $[m,hi]$ and still contains $\sqrt{2}$.
If $m^2>2$, then $\sqrt{2}<m$, so $[lo,m]$ still contains $\sqrt{2}$. In
either case the width identity is subtraction. Lean:
`Coda.Q.sqrt_step_enclosure`. $\square$

Starting from $[1,2]$ and iterating, the width after $n$ steps is $2^{-n}$.
Theorem Q-T4 then says that the midpoint after $n$ steps is at most
$2^{-n-1}$ from $\sqrt{2}$. The companion calculation checks each rational
enclosure by squaring its endpoints: $lo^2\le 2\le hi^2$, all in
$\mathbb{Q}$. The first five intervals are:

| $n$ | $lo$ | $hi$ | midpoint | $lo^2$ | $hi^2$ | width |
| --- | --- | --- | --- | --- | --- | --- |
| $0$ | $1$ | $2$ | $3/2$ | $1$ | $4$ | $1$ |
| $1$ | $1$ | $3/2$ | $5/4$ | $1$ | $9/4$ | $1/2$ |
| $2$ | $5/4$ | $3/2$ | $11/8$ | $25/16$ | $9/4$ | $1/4$ |
| $3$ | $11/8$ | $3/2$ | $23/16$ | $121/64$ | $9/4$ | $1/8$ |
| $4$ | $11/8$ | $23/16$ | $45/32$ | $121/64$ | $529/256$ | $1/16$ |

Each row satisfies $lo^2\le 2\le hi^2$. None of the midpoints squares to $2$.
The lower endpoints $1,1,5/4,11/8,11/8,\ldots$ form a finite prefix of a
Cauchy sequence: after index $n$, later lowers differ by at most the width
$2^{-n}$. The upper endpoints and the midpoints are likewise Cauchy, and
the three sequences are pairwise equivalent: their termwise distances tend
to zero because they all live in an interval of shrinking width.

A returned midpoint is not $\sqrt{2}$. After one step from $[1,2]$ the
interval is $[1,3/2]$ and the new midpoint is $5/4$; $(5/4)^2=25/16\neq 2$.
Enclosure is a bound, not an identification.

### 5. A finite list of samples is not an arbitrary query

Completion supplies points. Enclosure supplies intervals. A *query* is a
function you would like to evaluate on those points. Finite data — a list of
sample values, a pair of rational endpoints — determines a query only when
the query is already constant on everything that shares that data.

That obstruction is not a theorem of this note. In the CS companion, four
Boolean pairs share two first coordinates, and the first coordinate does not
determine the second (Theorem CS-T3). Family observations agree as one
function if and only if they agree at every index (Theorem CS-T2). In the
CS–Q companion, if a query factors through a bundled sample profile then it
is constant on the fibres of that profile; a query that splits a fibre does
not factor.

A finite replay, not a new theorem. Take sample nodes $\{0,1\}$ and the two
signals $f(t)=0$ and $g(t)=t(t-1)$. Then

$$
f(0)=g(0)=0,\qquad f(1)=g(1)=0,\qquad f\bigl(\tfrac12\bigr)=0,\qquad
g\bigl(\tfrac12\bigr)=-\tfrac14.
$$

Both sample lists on $\{0,1\}$ are $(0,0)$. The query “value at $1/2$”
returns $0$ on $f$ and $-1/4$ on $g$. The sample list does not determine
the query. That is CS-T3 with a polynomial costume, and it is the CS–Q
fibre collision on a two-point profile. This note cites those results; it
does not re-prove them.

The same distinction applies to nested enclosures of $\sqrt{2}$. After $n$
steps one holds a rational interval of width $2^{-n}$. Every real in that
interval has the same enclosure data. A query that is not constant on the
interval — for example the identity query, whose values still differ by as
much as the width — is not determined by the pair $(lo,hi)$. Theorem Q-T4
bounds the identity query by the half-width. It does not collapse the
interval to a point.

#### Local authority vocabulary

The package retains a small declared sum type in which Q-status and
authority constructors are disjoint, and a record whose authorized flag
is the conjunction of seven fields (Q-AUTH1). These are local logical
models. No theorem in this note connects metric completion or rational
enclosure to authenticated institutional permission.

### 6. Computational companion

The production modules `code/q/coda_q_core.py` and
`code/q/continuum.py` compute exact rational enclosures of $\sqrt{2}$,
the midpoint error bound, finite Cauchy-modulus checks on nested endpoints,
and the two-signal sample collision of Section 5. Arithmetic is exact
rational; floats and booleans in scalar position raise `TypeError`.

On the running enclosure,

$$
[1,2]
\ \longrightarrow\
\bigl[1,\tfrac{3}{2}\bigr]
\ \longrightarrow\
\bigl[\tfrac{5}{4},\tfrac{3}{2}\bigr]
\ \longrightarrow\ \cdots
$$

each pair satisfies $lo^2\le 2\le hi^2$, and the midpoint of a pair is never
farther from any enclosed rational than half the width. After five steps the
half-width is $1/64$. Substituting the midpoint for $\sqrt{2}$, or accepting
an interval whose squares fail to bracket $2$, is a fault the tests are
written to kill.

Lean files in `lean4/`:

- `Algebra.lean` — wraps reconstruction Theorems Q-T1–Q-T5;
- `Core.lean` — re-exports the algebra wrapper.

There are no `sorry` stubs in those reconstruction theorems. The statements
use mathlib's metric completion and the ordinary Lean kernel.

Adversarial tests include: a midpoint treated as the enclosed number; a
bisection step that drops the square comparison; two signals with the same
sample list and different off-grid values; float rejection.

### 7. Limitations

The reconstruction theorems are completeness, density, and isometry of
metric completion; an isometric bijection $\widehat{\mathbb{Q}}\to\mathbb{R}$;
unique uniformly continuous extension into a complete target; and the
midpoint bound, with a rational bisection step that keeps $\sqrt{2}$. They
hold in the stated metric setting.

A finite list of samples does not determine an arbitrary continuum query.
That is CS and CS–Q, cited in Section 5, not a theorem numbered here.

The Python companion checks finite nested intervals and finite sample lists.
It does not construct $\widehat{X}$ for an arbitrary metric space, and it
does not decide equality of arbitrary reals.

Uniform continuity is required for Theorem Q-T3 as stated. Field operations
on $\widehat{\mathbb{Q}}$ beyond the metric identification of Theorem Q-T2
are not proved here. Compactness, effective equality, Hilbert-space
uniqueness, and the Born rule are not theorems of this note.

A midpoint is a rational. Theorem Q-T4 compares it with $x$. That is the
whole enclosure claim.

### References

1. N. Bourbaki, *General Topology*, Chapters 1–4, Springer, 1995. <https://doi.org/10.1007/978-3-642-61701-0>
2. W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw-Hill, 1976. <https://www.worldcat.org/isbn/007054235X>
3. T. Tao, *Analysis I*, 3rd ed., Springer, 2016. <https://doi.org/10.1007/978-981-10-1789-6>
4. J. H. Carroll, *The Continuum Shadow: Continuum Re-presentations that Descend to the Finite Calculus (CODA-CS)*, 2026. <https://github.com/dbccpage/the_symbol_game/blob/44aff3782df7aa58a7ffc88e063a5643fd26a428/omega_engine_atlas/coda_atlas/F005_coda/cs/paper.md>
5. J. H. Carroll, *The Continuum Shadow to Continuum Bridge: Finite completion and enclosure (CODA-CS-Q)*, 2026. <https://github.com/dbccpage/the_symbol_game/blob/44aff3782df7aa58a7ffc88e063a5643fd26a428/omega_engine_atlas/coda_atlas/F005_coda/cs_q/coda_cs_q.md>

<a id="part-a"></a>

## CODA-A (was ANA-101)

### Abstract

A linear correction $C$ applied to a vector $x$ leaves $\mathrm{residual}(C,x)=x-Cx$. That leftover is zero if and only if $Cx=x$. When $C$ is a projection, the leftover lies in the kernel of $C$, and applying the leftover map a second time does nothing. A linear map that commutes with two such corrections carries leftovers to leftovers. Two vectors have the same leftover if and only if they differ by a vector in the image of $C$; those leftover classes are the cokernel of the idempotent. A leftover is not a decision and not an origin story. A named toy constructible witness recorded in a companion Lean file demonstrates existence within the declared finite taxonomy without extra unproved axioms.

### Introduction

It is easy to treat a leftover as a verdict. You apply a correction, something remains, and you talk as if the remainder decided the original claim, or as if it explained where the difference came from. The remainder is a vector. This paper computes that vector.

Within the discrete cochain classification setting of this apparatus (runtime stage 9, the GTLA architecture), "Anomalon" is a project-specific name strictly denoting the `ClosedResidual` terminal state ($d_1 x = 0$ with positive quotient distance against the declared repair subspace). It is not a synonym for every vector $x - Cx$, nor for every nonzero residual of an endomorphism or projection. This terminology makes no claim about the historical nuclear-physics use of "anomalon" or about particle physics.

A picture. Work in the plane, with coordinates written as columns. Let $C$ keep the first coordinate and kill the second:

$$
C\begin{pmatrix}a\\b\end{pmatrix}
=
\begin{pmatrix}a\\0\end{pmatrix}.
$$

Then $C\circ C=C$, so $C$ is a projection (Axler 2015; Jacobson 1985). The vector $(3,4)$ is sent to $(3,0)$. The leftover is

$$
(3,4)-(3,0)=(0,4).
$$

Applying $C$ to that leftover gives $(0,0)$. Applying the leftover map again to $(0,4)$ gives $(0,4)$. Stretching both coordinates by $2$ commutes with $C$ and stretches the leftover to $(0,8)$. Replacing $(3,4)$ by $(5,4)$ changes the vector by $(-2,0)$, which lies in the image of $C$; the leftover is still $(0,4)$. Replacing $(3,4)$ by $(3,5)$ changes the second coordinate, which $C$ cannot produce; the leftover becomes $(0,5)$.

The theory is refuted by:

1. **Mathematical counterexamples to Theorems A-T1–A-T7:**
   - a leftover that is nonzero while $Cx=x$, or vice versa (falsifying A-T1);
   - a projection whose leftover does not lie in the kernel (falsifying A-T2);
   - a projection whose leftover map fails to be idempotent on some vector (falsifying A-T3);
   - a projection with an image vector that is not fixed or a fixed vector not in its image (falsifying A-T4a);
   - a projection for which the direct-sum splitting $V = \operatorname{im} C \oplus \ker C$ fails (falsifying A-T4b);
   - a linear map that commutes with the two corrections but fails to carry leftovers to leftovers (falsifying A-T5);
   - two vectors that differ by an image vector of a projection and yet have different leftovers, or vice versa (falsifying A-T6); or
   - a linear map $f$ vanishing on $R = \ker(\pi)$ that fails to have a unique linear factorisation $g \circ \pi = f$ through the quotient $V/R$ with surjective $\pi$ (falsifying A-T7).

2. **Scope violations:**
   - a leftover treated as an authorization, rejection, or policy verdict; or
   - a leftover treated as an origin story or causal provenance of the difference it records.

### Notation

For A-T1–A-T7, $K$ is a field and $V,W$ are modules over $K$ (Axler 2015; Jacobson 1985). In the examples, $K=\mathbb{Q}$ and the modules are finite-dimensional coordinate spaces. In the companion, every matrix entry is an exact rational. A-T9 is restricted to finite rational coordinate spaces with their coordinate $\ell^1$ norm.

- $C:V\to V$ is a linear endomorphism: a linear correction of $V$.
- $D:W\to W$ is a linear correction of $W$.
- $T:V\to W$ is a linear map of carriers.
- $\mathrm{residual}(C,x):=x-Cx$.
- $C$ is a *projection* when $C\circ C=C$. That is the same as $C$ being idempotent as an endomorphism.
- $T$ *commutes* with $(C,D)$ when $T\circ C=D\circ T$.
- $\operatorname{im} C=\{Cy:y\in V\}$ is the image. $\ker C=\{v:Cv=0\}$ is the kernel.
- $V/\operatorname{im} C$ is the cokernel of $C$ as a map $V\to V$ (Mac Lane 1998).

A **leftover** of $C$ at $x$ is the vector $\mathrm{residual}(C,x)$. It is the output of a linear formula. It is not a policy.

### 1. Residual of a linear map

#### Definition A-D1 — residual

For a linear endomorphism $C:V\to V$ and a vector $x\in V$, set

$$
\mathrm{residual}(C,x)
:=
x-Cx.
$$

The Lean definition is `Coda.A.residual`. Always, whether or not $C$ is a projection,

$$
x
=
Cx
+
\mathrm{residual}(C,x).
$$

That is an identity of vectors (Lean `Coda.A.decomposition`), not a claim about decisions.

#### Theorem A-T1 — leftover zero if and only if fixed

$$
\mathrm{residual}(C,x)=0
\quad\text{if and only if}\quad
Cx=x.
$$

**Proof.** $x-Cx=0$ rearranges to $Cx=x$. This is Lean `Coda.A.residual_zero_iff`. □

In the picture, $C(3,0)=(3,0)$, so the leftover of $(3,0)$ is zero. $C(3,4)=(3,0)\neq(3,4)$, so the leftover of $(3,4)$ is not zero. The companion function `residual` returns the exact column $x-Cx$.

A non-instance, not a counterexample: if one writes "leftover zero" to mean "the first coordinate vanished," Theorem A-T1 is being misread. The theorem compares $Cx$ with $x$, not $Cx$ with $0$. For this $C$, $C(3,4)=(3,0)\neq 0$, and the leftover is $(0,4)$, not $(3,4)$.

### 2. When the correction is a projection

#### Definition A-D2 — projection

A linear endomorphism $C:V\to V$ is a projection when $C\circ C=C$ (Axler 2015). The companion predicate `is_projection` returns true exactly on square matrices with $CC=C$.

Not every linear correction is a projection. The nilpotent example

$$
N
=
\begin{pmatrix}0&1\\0&0\end{pmatrix}
$$

satisfies $N^2=0\neq N$. For $x=(0,1)$ one has $Nx=(1,0)$ and leftover $(-1,1)$, and $N$ applied to that leftover is $(1,0)\neq 0$. Kernel and idempotence statements below therefore assume $C\circ C=C$.

#### Theorem A-T2 — a projection eats the leftover

If $C\circ C=C$, then

$$
C\bigl(\mathrm{residual}(C,x)\bigr)=0.
$$

**Proof.** Linearity gives $C(x-Cx)=Cx-C(Cx)$. Idempotence gives $C(Cx)=Cx$, so the difference is zero. This is Lean `Coda.A.residual_in_kernel`. □

In the picture, $C(0,4)=(0,0)$. The leftover already has first coordinate zero, which is the only coordinate $C$ keeps.

#### Theorem A-T3 — leftover of a leftover

If $C\circ C=C$, then

$$
\mathrm{residual}\bigl(C,\ \mathrm{residual}(C,x)\bigr)
=
\mathrm{residual}(C,x).
$$

**Proof.** Write $r=\mathrm{residual}(C,x)$. Then $\mathrm{residual}(C,r)=r-Cr$. Theorem A-T2 says $Cr=0$, so this is $r$. This is Lean `Coda.A.residual_idempotent`. □

Doing the leftover map twice does not produce a new leftover. On the nilpotent $N$ above, the leftover of $(-1,1)$ is $(-2,1)$, which is not $(-1,1)$. Idempotence of the leftover map uses that $C$ is a projection.

#### Theorem A-T4 — image of a projection is the fixed set

If $C\circ C=C$, then $x\in\operatorname{im} C$ if and only if $Cx=x$.

**Proof.** If $x=Cy$, then $Cx=C(Cy)=Cy=x$. If $Cx=x$, then $x=Cx$, so $x$ lies in the image. This is Lean `Coda.A.range_fixed_iff`. □

Together with Theorem A-T1: for a projection, leftover zero, being fixed, and lying in the image are the same condition.

The identity $x=Cx+\mathrm{residual}(C,x)$ is then a splitting of $V$ as $\operatorname{im} C\oplus\ker C$ (Axler 2015). The first summand is the corrected part; the second is the leftover. The two summands meet only at $0$: if $v=Cy$ and $Cv=0$, then $v=C(Cy)=Cv=0$.

### 3. Moving leftovers with a linear map

Let $C:V\to V$ and $D:W\to W$ be linear corrections, and let $T:V\to W$ be linear.

#### Theorem A-T5 — a commuting map transports leftovers

If $T\circ C=D\circ T$, then for every $x\in V$,

$$
T\bigl(\mathrm{residual}(C,x)\bigr)
=
\mathrm{residual}\bigl(D,\ Tx\bigr).
$$

**Proof.** $T(x-Cx)=Tx-T(Cx)=Tx-D(Tx)$. This is Lean `Coda.A.residual_transport`. □

The commuting hypothesis is used exactly once, as $T(Cx)=D(Tx)$. No further naturality is required.

In the picture, let $T$ be scaling by $2$ on the same plane, and let $D=C$. Scaling commutes with $C$:

$$
T\bigl(C(a,b)\bigr)=T(a,0)=(2a,0)=C(2a,2b)=C\bigl(T(a,b)\bigr).
$$

The leftover $(0,4)$ is sent to $(0,8)$, which is the leftover of $(6,8)$.

A non-instance. Let $S$ swap coordinates, $S(a,b)=(b,a)$, and keep $D=C$. Then $S(C(3,4))=S(3,0)=(0,3)$, while $C(S(3,4))=C(4,3)=(4,0)$. The two routes disagree, so Theorem A-T5 does not apply. Directly: $S$ of the leftover $(0,4)$ is $(4,0)$, while the leftover of $S(3,4)=(4,3)$ is $(0,3)$. Leftovers are not transported by an arbitrary linear map.

The companion predicate `maps_commute` checks $TC=DT$ on exact rational matrices. The notebooks compute both sides of Theorem A-T5 and compare them.

### 4. Leftover classes and the cokernel

Fix a projection $C:V\to V$. The cokernel of $C$, as an endomorphism, is the quotient module $V/\operatorname{im} C$ (Mac Lane 1998). Two vectors $x,y$ determine the same class in that quotient exactly when $x-y$ lies in the image.

#### Theorem A-T6 — leftover classes match the cokernel

If $C\circ C=C$, then

$$
x-y\in\operatorname{im} C
\quad\text{if and only if}\quad
\mathrm{residual}(C,x)=\mathrm{residual}(C,y).
$$

**Proof.** By Theorem A-T4, $x-y$ lies in the image if and only if $C(x-y)=x-y$. Linearity rewrites the right-hand side as $Cx-Cy=x-y$, which rearranges to $x-Cx=y-Cy$. This is Lean `Coda.A.quotient_residual_iff`. □

In the picture, $(3,4)-(5,4)=(-2,0)=C(-2,0)$, and both leftovers are $(0,4)$. $(3,4)-(3,5)=(0,-1)$ does not lie in the image, and the leftovers are $(0,4)$ and $(0,5)$.

The representative $\mathrm{residual}(C,x)$ of the class of $x$ lies in $\ker C$ by Theorem A-T2. Different leftover vectors are different classes. Because $r = I-C$ vanishes on $\operatorname{im} C$, it induces a canonical representative map $s : V / \operatorname{im} C \to V$, defined by $s([x]) = x-Cx$, whose image lies in $\ker C$. If $q : V \to V / \operatorname{im} C$ is the quotient map, then $q \circ s = \mathrm{id}$. Thus the induced residual representative map is a section of $q$, and it identifies $V / \operatorname{im} C$ canonically with $\ker C$ (Lean `Coda.A.quotient_section`). In Lean 4, this structure is mechanized over additive commutative groups with additive homomorphisms (`Coda.A.LinearMap`), proving well-definedness and uniqueness without requiring field scalars for these projection identities.

#### Theorem A-T7 — unique induced map on the quotient

Let $R\subseteq V$ be a submodule and $f:V\to W$ a linear map with $R\subseteq\ker f$. Then there exists a unique linear map $g:V/R\to W$ such that $g\circ\pi=f$, where $\pi:V\to V/R$ is the quotient map.

**Proof.** Existence is the ordinary factorisation of a linear map through a quotient on which it vanishes (Mac Lane 1998): $g(\pi(x))=f(x)$ is well-defined because $\pi(x)=\pi(x')$ implies $x-x'\in R\subseteq\ker f$, so $f(x)=f(x')$. Uniqueness: every class in $V/R$ is $\pi(x)$ for some $x$, so $g$ is determined on every class by $f(x)$. Linearity follows from $g([x]+[y])=f(x+y)=f(x)+f(y)$ and $g(a[x])=f(ax)=af(x)$. Lean `Coda.A.quotient_universal` establishes existence and uniqueness of the underlying function on a set quotient for additive groups. Its quotient carries no formalized scalar action, so the scalar-linearity assertion is proved here in prose; `quotient_universal_factor` checks finite rational matrix instances. □

Applied to $R=\operatorname{im} C$ and to a linear $f$ that vanishes on the image, the unique $g$ reads leftover classes. Theorem A-T6 says that those classes are the same data as the leftover vectors of a projection. In the computational companion, `quotient_universal_factor` requires $\pi$ to be surjective onto the declared quotient space ($\operatorname{rank}(\pi) = \operatorname{rows}(\pi)$) and verifies the absence of free parameters, preventing underdetermined non-unique factors.

The companion function `difference_in_image` decides $x-y\in\operatorname{im} C$ by an exact image-membership certificate, not by a floating-point rank.

### 5. A leftover is not a decision

The theorems above compute a vector, compare it with zero, place it in a kernel, transport it, and identify its class with a cokernel. None of those operations selects an action. In particular:

- leftover zero means $Cx=x$. It does not mean "accept $x$," "reject $x$," or "the original claim is settled";
- leftover nonzero means $Cx\neq x$. It does not mean "repair further," "halt," or "the original claim is false";
- a closed leftover in the sense of the discrete companion classifier of Section 6 is a vector whose next-stage image is zero and whose $\ell^1$ leftover against a declared repair subspace is positive (Carroll 2026, CODA-FOC). That is a diagnosis of a cochain. It is not a licence to treat the leftover as a source of the difference it records.

Residue is posterior to applying $C$. The formula $x-Cx$ mentions $C$ and $x$. It does not construct $x$, and it does not explain why $x$ was present before $C$ was applied. Calling the leftover an origin story confuses a difference computed after a correction with a generator of that difference.

#### Scope fence A-S1 — residual data are not decision or provenance data

The value $\mathrm{residual}(C,x)$, the predicate $\mathrm{residual}(C,x)=0$, and the class of $x$ in $V/\operatorname{im} C$ do not inhabit a decision record, and they do not supply an origin of $x$.

**Explication.** Definition A-D1 is a vector. Theorem A-T1 is an equality of vectors. Theorem A-T6 is an equality of classes in a quotient. None of those mathematical types is a decision record (Carroll 2026, CODA-FDA). The formula $x-Cx$ is defined only after $C$ and $x$ are given, so it is not a construction of $x$. Definitions A-D1–A-D2 and Theorems A-T1–A-T7 supply no decision map and no origin map.

The Lean file `T03ToyAnomalonWitness.lean` formalizes a constructible pure-residual toy witness (`toy_anomalon_exists`) within the declared finite taxonomy. That witness is constructible by direct definition in the toy model; it is not an unproved foundational axiom and does not claim an independently constructed cofiber or physical particle.

### 5.1. Declared boundary and finite cokernel retention

#### Historical commitment A-T8 — retired from the active account

A-T8 remains in the historical record. It is not a theorem, and it is not part of the active foundational account. Its formula was

$$\mathrm{Real}_0=\text{Primitive Difference}\cup\text{Structure}.$$

ANA-666 One does not supply that partition. Primitive Difference in the formula already names a nonzero obstruction posterior to a declared evaluation. It is not a witnessed difference supplied before evaluation, and it is not `Aleph.Obstruction.O`. Structure, in that historical note, names what persists, composes, stabilizes, or records that obstruction. The formula is not a hypothesis of A-T1 through A-T7 or of A-T9. The former theorem label was withdrawn on 2026-09-23.

#### Theorem A-T9 — finite cokernel retention

Let $V=\mathbb Q^n$ and $W=\mathbb Q^m$ for finite nonnegative integers $n,m$,
with the coordinate $\ell^1$ norm on $V$. Let $d_0:W\to V$ be a rational linear
map and define $\Phi_1([x])=\min_{f\in W}\|x-d_0f\|_1$.
Let $C:V\to V$ be rational linear with $C^2=C$ and
$\operatorname{im}C=\operatorname{im}d_0$. Then:

1. $\Phi_1([x])>0\iff x\notin\operatorname{im}d_0\iff x-Cx\ne0$.
2. For every $f\in W$, $\mathrm{residual}(C,x-d_0f)=\mathrm{residual}(C,x)$
   and $\Phi_1([x-d_0f])=\Phi_1([x])$.
3. Under the isomorphism $\ker C\cong V/\operatorname{im}C$, the class of $x$
   corresponds to $x-Cx$.

If $d_1d_0=0$, $d_1x=0$, and $\Phi_1([x])>0$, this is a closed leftover in
the finite cochain classification of Section 6.

**Proof.** Minimizing the finite coordinate $\ell^1$ norm is a feasible rational
linear program bounded below by zero: introduce variables $t_i$ with
$-t_i\le(x-d_0f)_i\le t_i$ and minimize $\sum_i t_i$.
A finite rational linear program with a finite optimum attains that optimum at
a rational solution. Thus the minimum is zero exactly when $x=d_0f$ for some
$f\in\mathbb Q^m$; otherwise it is positive. By A-T4 and the equality of the
images, $x\in\operatorname{im}d_0$ exactly when $Cx=x$. For (2),
$Cd_0f=d_0f$ makes the residual of $d_0f$ vanish, and translation by $f$ only shifts the representative without altering the residual while reindexing all repairs in the minimization. Part (3) is A-T6. □

The earlier A-T9 was withdrawn on 2026-09-23 because it omitted
$\operatorname{im}C=\operatorname{im}d_0$ and claimed invariance under arbitrary
optimization. Its counterexample is $V=W=\mathbb Q$, $C=I$, $d_0=d_1=0$,
$x=1$: the quotient distance is $1$ but $x-Cx=0$. Also, $\ker C$ is related
to the quotient by an isomorphism, not a literal inclusion.

Three quantities stay distinct when $\operatorname{im} C=\operatorname{im} d_0$. The class $[x]\in V/\operatorname{im} C$ is an element of a quotient. The vector $x-Cx\in\ker C$ is one representative of that class, the section of the chosen projection. The number $\min_f\|x-d_0 f\|_1$ is a magnitude. A-T9 identifies the class with $x-Cx$. It does not say that this representative realizes the minimum norm.

**Regression.** Let $C:\mathbb Q^2\to\mathbb Q^2$ be $C(a,b)=(a+2b,0)$. Then $C^2=C$, and $\operatorname{im} C=\{(t,0):t\in\mathbb Q\}$. For $x=(0,1)$,

$$
Cx=(2,0),\qquad x-Cx=(-2,1),\qquad \|x-Cx\|_1=3.
$$

The distance from $x$ to $\operatorname{im} C$ is $\min_t |t|+1=1$, attained at $t=0$. A canonical representative relative to this projection is not a minimum-norm representative. If $d_0$ is chosen so that $\operatorname{im} d_0=\operatorname{im} C$, A-T9 still gives $\Phi_1([x])>0$ and $x-Cx\neq 0$, while $\Phi_1([x])=1\neq 3=\|x-Cx\|_1$.

**Evidence scope.** `code/a/tests/test_a_t9_retention.py` checks this counterexample,
the running example, and seeded finite rational instances. A-T9 has a prose
proof and finite computational checks, with no single Lean declaration.
Register storage and administrative terminal routing are additional application
policies and are not conclusions of A-T9.

### 6. Computational companion

The companion module `code/a/coda_a_core.py` computes $\mathrm{residual}(C,x)$ on exact rational matrices, tests $CC=C$, tests $TC=DT$, and decides image membership of $x-y$ by an exact certificate. Arithmetic is exact rational; floats and booleans in scalar position raise `TypeError`.

On the running example,

$$
C=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
x=\begin{pmatrix}3\\4\end{pmatrix},\qquad
\mathrm{residual}(C,x)=\begin{pmatrix}0\\4\end{pmatrix}.
$$

Scaling by $2$ commutes with $C$ and sends the leftover to $(0,8)$. The swap map does not commute, and the two leftover computations disagree as in Section 3.

The same module also classifies a finite cochain leftover against a declared repair matrix $d_0$ and an optional next map $d_1$, using the exact $\ell^1$ quotient solver of the companion obstruction calculus (Carroll 2026, CODA-FOC). Prior to mathematical classification, the classifier computes the exact $\ell^1$ quotient distance (`LinearRepairProblem.quotient_l1_distance`) against the declared coboundary subspace; it never reports hardcoded or sentinel numbers. For administrative states (`RefusedClosure`, `LiftRequired`), `quotient_distance` is strictly absent (`None`). That classifier returns one of five labels: absorbed (quotient distance $0$), closed leftover ($d_1x=0$ and strictly positive distance), open leftover ($d_1x\neq 0$ and strictly positive distance), a pending-lift flag (distance `None`), or an explicit refusal (distance `None`). Those labels are a discrete diagnosis. They are not Theorems A-T1–A-T7, and they are not a decision. Substituting an $\ell^2$ projection leftover for the $\ell^1$ quotient, or substituting $x+Cx$ for $x-Cx$, is a fault the tests are written to kill.

Lean files in `lean4/`:

- `Foundations.lean` — factor and fiber foundation lemmas;
- `A.lean` — core mechanization of Theorems A-T1–A-T7, internal direct-sum splitting $V = \operatorname{im} C \oplus \ker C$ (`direct_sum_decomposition`, `direct_sum_unique`), and induced quotient section;
- `D01D02Records.lean` — records for a discrete leftover/absorbed/open taxonomy;
- `T01AnomalonTerminal.lean` — taxonomy properties of the anomalon terminal;
- `T02ResidualNonCreation.lean` — toy-level residual non-creation firewall;
- `T03ToyAnomalonWitness.lean` — constructible toy witness within the finite taxonomy;
- `Algebra.lean` — wraps reconstruction Theorems A-T1–A-T7, splitting, and quotient section;
- `Core.lean` — re-exports the files above and checks axioms;
- `Census.lean` — complete axiom census and verification replay across all 73 declarations.

The declarations and their precise scope are listed in the claim ledger. `lean4/axiom_report.txt` records the current named-declaration census, not an assertion that its results prove broader prose claims. Replay `lake build` and the entrypoint axiom queries with the pinned toolchain for the current sources. Standard kernel axioms such as `propext` and `Quot.sound` are distinguished from unproved custom axioms.

Adversarial tests include: leftover $(0,4)$ on the running projection; a nilpotent correction whose leftover is not killed; a commuting scale and a non-commuting swap; two vectors with the same leftover class and two with different classes; float rejection; and cochain condition $d_1 d_0 = 0$ validation.

### 7. Limitations

A-T1–A-T7 are dimension-independent algebraic statements; the Lean quotient result for A-T7 establishes the underlying unique function, while scalar linearity is established in prose. A-T9 and the Python quotient-distance solver require finite rational coordinate spaces with the coordinate $\ell^1$ norm. A-T8 remains a historical commitment. It is not a hypothesis of the active account.

A cofiber of a closure functor is not constructed. Bicategories, higher simplicial duality, and an independent physical anomalon are not proved here. The toy witness in `T03ToyAnomalonWitness.lean` establishes existence only by construction within the finite toy taxonomy.

A leftover is a vector. Each additional statement uses the hypotheses displayed with it.

### References

1. S. Axler, *Linear Algebra Done Right*, 3rd ed., Springer, 2015. [doi:10.1007/978-3-319-11080-6](https://doi.org/10.1007/978-3-319-11080-6)
2. S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, 1998. [doi:10.1007/978-1-4757-4721-8](https://doi.org/10.1007/978-1-4757-4721-8)
3. J. H. Carroll, *The Finite Obstruction Calculus: Exact quotient diagnostics, dual witnesses, two-stage coherence, and transport (CODA-FOC)*, 2026. [versioned repository source](https://github.com/dbccpage/the_symbol_game/blob/44aff3782df7aa58a7ffc88e063a5643fd26a428/omega_engine_atlas/coda_atlas/F005_coda/foc/paper.md)
4. J. H. Carroll, *Finite Descent Authority: Packets, Pipelines, and Seven Halt Guards: A proposal is not a decision (CODA-FDA)*, 2026. [versioned repository source](https://github.com/dbccpage/the_symbol_game/blob/44aff3782df7aa58a7ffc88e063a5643fd26a428/omega_engine_atlas/coda_atlas/F005_coda/fda/paper.md)
5. N. Jacobson, *Basic Algebra I*, 2nd ed., W. H. Freeman, 1985. [https://www.worldcat.org/isbn/0716714809](https://www.worldcat.org/isbn/0716714809)

<a id="part-or"></a>

## CODA-OR (was ANA-105)

### Abstract

Two overlapping pairs glue to a unique triple exactly when they agree on the
shared slot. A comparison envelope organizes such gluings, limits, and
completions. Membership in that envelope is not standing. An empty support
sieve — no incoming arrow that both carries source standing and a certificate
— is a hard refusal. A limit candidate missing a local terminalizer has no
limit standing. Diagram squares are labelled in four ways by leftover and
closure: strict commute, exact repair, closed leftover, or open leftover.
Exact repairs are closed because $d_1 d_0=0$. A global “omniversal” object is
not assumed.

### Introduction

It is easy to treat a completed diagram as a certified object. You form a
limit, you fill a square, you adjoin a comparison node, and you talk as if
the new node inherited every receipt the old nodes had. This paper separates
the diagram from the receipts.

A picture. Two pairs $(a,b)$ and $(b',c)$ want to become a triple $(a,b,c)$.
They glue if and only if $b=b'$. If one pair ends in `false` and the other
starts in `true`, there is no triple. That is gluing, not standing.

A second picture. Four squares in a one-dimensional cochain $C^0=C^1=C^2=\mathbb{Q}$:

1. raw defect $0$ — strict commute;
2. raw defect $3$, repair map $d_0=1$, next map $d_1=0$ — exact repair,
   leftover $0$;
3. raw defect $3$, $d_0=0$, $d_1=0$ — closed leftover $3$;
4. raw defect $3$, $d_0=0$, $d_1=1$ — open leftover $3$.

The theory is refuted by any of: a unique glue of incompatible overlaps; an
envelope member treated as standing with an empty support sieve; a limit
candidate with no local terminalizer treated as standing; an exact repair
that is not closed; an $\ell^2$ leftover substituted for the $\ell^1$
quotient on a classified square.

This paper does not prove a bicategory of all comparison systems, and it does
not construct a global terminal object of all regimes.

### Notation

- Pairs $(a,b)\in A\times B$ and $(b',c)\in B\times C$ are *compatible* when
  $b=b'$.
- An *enriched environment* is finite dimensions and matrices $d_0\colon C_0\to C_1$,
  $d_1\colon C_1\to C_2$ with $d_1 d_0=0$ exactly.
- A *raw defect* $\delta$ is a column in $C_1$.
- $\Phi_1([\delta])$ is the cheapest $\ell^1$ leftover after adding $d_0\alpha$.
- A *support arrow* into $X$ names a source, whether that source has standing,
  and an optional certificate id.
- A *support sieve* of $X$ is the list of such arrows. It is empty when no
  arrow has both source standing and a certificate.
- A *comparison object* has an id, a weight class, a support sieve, and
  optional descent, verifier, and terminalizer names.

### 1. Gluing on an overlap

#### Definition OR-D1 — compatibility

Pairs $\mathrm{left}\in A\times B$ and $\mathrm{right}\in B\times C$ are
compatible when $\mathrm{left}.2=\mathrm{right}.1$.

#### Theorem OR-T1 — compatible pairs glue uniquely

If the pairs are compatible, there is a unique triple
$t\in A\times B\times C$ whose first two slots recover the left pair and
whose last two slots recover the right pair.

**Proof.** Take $t=(\mathrm{left}.1,\mathrm{left}.2,\mathrm{right}.2)$. The
overlap equality supplies the second projection. Any other triple with the
same projections equals $t$ componentwise. This is Lean `pair_gluing`. □

#### Theorem OR-T2 — a glue requires overlap

If some triple recovers both pairs, the pairs are compatible.

**Proof.** The shared $B$-slot is both $\mathrm{left}.2$ and $\mathrm{right}.1$.
This is Lean `gluing_requires_overlap`. □

#### Theorem OR-T3 — incompatible countermodel

There is no triple of type $\mathbf{1}\times\mathsf{Bool}\times\mathbf{1}$
recovering $(*,\mathsf{false})$ and $(\mathsf{true},*)$.

**Proof.** Apply OR-T2. This is Lean `incompatible_countermodel`. □

Three questions stay separate. Compatible overlap is the question OR-T1 and OR-T2 answer. Joint satisfiability of a family is a different question: each piece can be satisfiable while the family is not. Standing of a glued object is a third question. It asks for evidence and a separately supplied grant.

The elementary joint failure is $x=y$, $y=z$, and $z\neq x$. Each relation is satisfiable on its own. The three together are not. `fm/lean/Aleph/0.4.1.13.9.PairwiseGlobalObstruction.lean` records the Boolean form as `pairs_satisfiable` and `no_global_assignment`. Related finite owners are `fm/lean/Aleph/0.4.1.13.3.Gluing.lean` and `fm/lean/Aleph/0.4.1.13.6.FiniteSupportGluing.lean`. This note cites those files as the existing owners. They were not recompiled, and this paper does not rebuild them.

The same local-to-global split is the subject of the LGGR series, ANA-005 and ANA-090 through ANA-093. OR does not introduce a second local-to-global obstruction vocabulary.

### 2. Four labels for a square

#### Definition OR-D2 — square status

Given an enriched environment and a defect $\delta\in C_1$:

1. *Strict commute* if $\delta=0$;
2. *Exact repair* if $\delta\neq 0$ and $\delta=d_0\alpha$ for some $\alpha$;
3. *Closed leftover* if $\delta$ is not exact and $d_1\delta=0$;
4. *Open leftover* if $d_1\delta\neq 0$.

The calculator uses the $\ell^1$ leftover $\Phi_1([\delta])=0$ as the
numerical stand-in for exactness when $d_0$ is presented as a matrix.

#### Theorem OR-T4 — exact repairs are closed

If $\delta=d_0\alpha$, then $d_1\delta=0$.

**Proof.** $d_1 d_0=0$. This is Lean `exact_repair_is_closed`. □

So an open leftover cannot be exact. Strict commute is closed because
$d_1(0)=0$.

The four-row worked example of the introduction is the companion function
`reproduce_section_6a_worked_example`. Substituting $\ell^2$ for $\ell^1$ on
$A=(1,1,1)^T$, $x=(0,0,10)$ is a killed mutant.

### 3. Empty support is a refusal

#### Definition OR-D3 — standing of a comparison object

In the Lean core, standing of $X$ requires a nonempty support sieve, a local
terminalizer flag, and a descent-triplet flag. In the calculator,
`evaluate_comparison_authority` refuses an empty sieve (`R_empty_support`)
before it looks at descent, verifier, and terminalizer names, and refuses a
missing name triple (`R_no_terminalizer`) next.

#### Theorem OR-T5 — an empty sieve implies no standing

If the support sieve of $X$ is empty, $X$ has no standing.

**Proof.** Standing stores a proof that the sieve is nonempty. This is Lean
`empty_support_sieve_implies_zero_authority`. □

An arrow whose source lacks standing, or that lacks a certificate, is not
support. Those are Lean `uncredentialed_source_not_auth_supporting` and
`uncertified_arrow_not_auth_supporting`.

#### Theorem OR-T6 — envelope membership is not standing

There exists a comparison object — empty sieve, no local terminalizer, no
descent triplet — that has no standing. In particular, standing is not true
of every comparison object.

**Proof.** The uncredentialed witness. Absence of a terminalizer blocks
standing. This is Lean `completion_reflector_does_not_create_authority` and
`completion_membership_not_implies_authority`. □

Putting $X$ into the envelope is adjoining a node. It is not a receipt.

### 4. Limits still need a terminalizer

#### Definition OR-D4 — limit candidate

A limit candidate has a list of cone legs and a declared-terminalizer flag.
A leg is valid when its component has standing and its projection has a
certificate. Limit standing is: every leg valid, and the terminalizer flag
true.

#### Theorem OR-T7 — missing terminalizer, no limit standing

If the declared-terminalizer flag is false, the candidate has no limit
standing.

**Proof.** Limit standing stores that flag. This is Lean
`limit_missing_terminalizer_lacks_authority`. □

An invalid leg likewise blocks limit standing. This is Lean
`limit_invalid_leg_lacks_authority`.

#### Scope statement OR-T8 — refusal to assume a global omniversal object

The proposition “a global omniversal comparison object is assumed” is
definitionally false.

**Record.** It is defined as `False`. This is Lean `omniversal_not_assumed`. The definition refuses an assumption. It is not an impossibility theorem, and it is not a proof that no such object exists.

### 4.1 Finite Authority & Non-Terminal Computation (Paper 028)

This section synthesizes the non-terminal computation halting discipline from Paper 028 (*Finite Authority and Non-Terminal Computation*):

$$\boxed{ \text{Reasoning authority is not generated; it is terminalized.} }$$
$$\boxed{ \text{Universal symbol manipulation is not universal authority.} }$$

#### Scope fence OR-T9 — Reasoning Authority Non-Generation Fence

A proposal system $\mathcal{P}$ (e.g. an LLM, heuristic solver, or unconstrained hypothesis search) generating reasoning trajectories acquires no authority by virtue of generation depth, trace length, or heuristic confidence:
$$\forall \tau \in \operatorname{Traces}(\mathcal{P}), \quad \tau \not\Rightarrow \mathsf{Auth}(\tau).$$
An evaluation receipt records that a declared computation produced an outcome. A verified receipt records that a supplied verification contract was satisfied. Operational standing is a terminal together with the required operational guards. A grant is separately supplied permission. Scoped authority is operational standing together with the applicable grant conditions. A terminalizer that returns a result does not manufacture the grant. Semantic soundness remains a theorem under explicit hypotheses. The same vocabulary is used in FDA and GTLA.

#### Policy OR-T10 — Non-Terminal Computation Halting Discipline

*Retyped 2026-09-23.* OR-T10 is a declared policy, not a theorem: it constrains what a pipeline must do and has no proof. Its former evidence, `apps/coda/tests/test_high_dim_stress.py` as it then stood, never exhausted a budget, and that app checked its budget only between layers. The "> 3.0 s" figure belonged to one app configuration, not to the claim; it is **WITHDRAWN 2026-09-23**. `apps/coda` now ticks its budget on every solver pivot. Its tests `test_budget_exhaustion_inside_layer_one_refuses` and `test_budget_exhaustion_by_step_limit_refuses` check, on finite instances, that exhaustion refuses. They illustrate the policy; they do not prove it.

Any computation that fails to terminate at an admissible terminalizer within declared resource budgets (a time limit, a step limit) or whose candidate support sieve is empty ($\operatorname{Sieve}(E) = \varnothing$) must fail closed. ~~including runtime bounds ($> 3.0$s on high-dimensional instances)~~
$$\operatorname{BudgetExhausted}(p) \lor (\operatorname{Sieve}(E) = \varnothing) \implies \Pi^\sharp(p) = \mathsf{inr}(\operatorname{Refusal}(\mathbb{F}_{\mathrm{term}})).$$
The pipeline strictly refuses heuristic guessing, stochastic fallback, or majority-vote promotion.

### 5. Computational companion

The production module `code/or_/coda_or_core.py` classifies squares with an exact
rational $\ell^1$ leftover, refuses $d_1 d_0\neq 0$, refuses empty support
sieves, and refuses missing descent/verifier/terminalizer names. Floats and
booleans in scalar position raise `TypeError`. Protected skeletons raise on
unledgered mutation.

Lean files in `lean4/`:

- records for envelopes, sieves, and complexes;
- non-creation and support-sieve kernels — Theorems OR-T5–T6;
- square classification — Theorem OR-T4 and the four labels;
- limit standing — Theorems OR-T7–T8;
- `Algebra.lean` — wraps reconstruction Theorems OR-T1–T3;
- `Core.lean` — re-exports the files above.

There are no `sorry` stubs in those files. A bicategory of all comparison
systems is not claimed.

Adversarial tests include: empty sieve with names filled in; closed leftover
labelled as exact; $\ell^1$ versus $\ell^2$ leftover; $d_1 d_0\neq 0$ refused
at environment construction.

### 6. Limitations

Gluing is uniqueness of a triple of types, not a 2-categorical colimit. The
four labels are the zero / exact / closed / open split of a finite cochain
defect. The leftover solver, when used, measures leftover. Completing a
diagram does not mint a later policy.

### Formal target-binding correspondence

Lean `HasAuthority X` now includes `X.sieveTargetBound`: the sieve targets
`X.object_id` and every arrow targets that sieve. The old three-flag predicate
admitted an object `X`, sieve `Z` and supporting arrow into `Y`. The declarations
`old_flags_admit_mismatched_targets` and `mismatched_targets_have_no_authority`
record that counterexample and its rejection under the corrected predicate.
`bound_target_example_has_authority` supplies a valid finite example.

On records with valid nonblank names and declared weight class, Python with
`require_all_sources=False` checks the same support, local flags, and target
agreement. Python additionally validates its concrete string fields and returns
diagnostic payloads. Its default `require_all_sources=True` requires every arrow
to support standing. Lean's separate `LimitCandidate` record has its own cone-leg
predicate; this is not a full formal equivalence proof of the Python API.

### References

1. S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer,
   1998. <https://doi.org/10.1007/978-1-4757-4721-8>
2. P. Gabriel and M. Zisman, *Calculus of Fractions and Homotopy Theory*,
   Springer, 1967.
3. A. Grothendieck, “Technique de descente et théorèmes d'existence en
   géométrie algébrique,” Séminaire Bourbaki, 1959.
4. R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.

<a id="part-fda"></a>

## CODA-FDA (was ANA-107)

### Abstract

A proposal is not a decision. Standing, in this paper, is a recorded pair:
the pipeline actually produced a terminal $t$, and seven halt guards derived
from evidence all hold. The data that can support that pair is a five-field
packet $(K,E,V,\tau,\Lambda)$. Without a packet there is no standing. A
confidence score, a fluent paragraph, or a successful route does not inhabit
the pair. One of the seven guards may read leftover mass from an exact
rational cochain solver; that solver measures leftover, and is not a theorem
about where standing comes from. If the pipeline returns a terminal, it has a
history. If routing already refused, later stages cannot overwrite that
refusal. In the regime model, soundness of standing ($\mathsf{Standing}_R$) for truth is an
extra pair of hypotheses, and there is a countermodel when those hypotheses fail.
The operational pipeline record of Definition FDA-D2 is not connected to truth
without a declared sound regime embedding. The Python companion includes a policy evaluator over caller attestations and
a separate finite execution harness. The harness records every candidate,
checks certificates against a declared repair map, compares serialized skeleton
snapshots, reads a declared lift registry, and compares two execution traces.
These checks do not establish semantic verifier soundness. “Standing” is
an internal witness type in the declared formal setting. This work confers no
legal, institutional, safety, publication, or real-world authority.

### Introduction

It is easy to treat a fluent answer as a decision. A model writes a function,
attaches a confidence of $0.99$, and a downstream system ships it. Nothing in
that number says that a verifier ran, that the same evidence replays, that
every declared candidate was checked, or that leftover mass is zero. The
number is a score. Standing, as defined here, is not a score.

A picture. There is a proposal $p$: an answer, a patch, a classification,
analogous to proof-carrying code [2]. A *packet* is five pieces of finite data
that say what world you are in, which candidates are allowed, how they are
checked, how a check becomes a terminal, and what happens on failure. A
*pipeline* is four maps in order — route, descend, verify, terminalize — each of
which may refuse. Standing is inhabited only when the pipeline returns a left
injection $\mathsf{inl}(t)$ *and* seven derived halt guards hold of $t$. A supplied packet is represented by an optional input. If that input is
`none`, the corresponding supplied-standing type is empty (FDA-T2).

The theory is refuted by any of: an inhabitant of standing when no packet
exists; an inhabitant on a refusal branch; an inhabitant whose seven-guard
conjunction fails; a successful terminal with no intermediate history; a
routing error overwritten by a later success; a claim that operational standing
implies truth without a sound regime embedding and the two extra hypotheses of
Theorem FDA-T7; or a claim that the cochain leftover solver is an origin-of-standing theorem.

### Notation

- $p$ is a proposal. It is an input, not a decision.
- $K$ is a finite carrier: the context in which candidates live.
- $E$ is a family of admissible candidates over $K$.
- $V$ is a local verifier: given a carrier point and a candidate, it produces
  an evidence term, or fails.
- $\tau$ is a terminalizer: it turns evidence into a terminal outcome.
- $\Lambda$ is the failure discipline: continuation rules (refusal, lift, or
  rollback on the same carrier) specifying how non-promotion is handled, not a
  silent promotion. Verification failure itself is eliminated into a refusal
  branch by the pipeline error monad.
- $\mathbb{T}$ is the type of terminals; $\operatorname{Ref}$ is the type of
  refusals. The pipeline returns a sum $\mathbb{T}+\operatorname{Ref}$.
- $\mathsf{inl}(t)$ is the left injection: a terminal-branch value. $\mathsf{inr}(r)$
  is a refusal.
- $g_1,\ldots,g_7$ are seven halt guards, derived from a finite evidence
  record, not supplied as unbound booleans.
- $\mathsf{IsAuth}(t)$ is their conjunction.
- $\Phi_1([x])$ is the cheapest leftover of a defect $x$ after licensed linear
  repairs, as in the companion finite obstruction calculus [3].

A **five-field packet** is the tuple $(K,E,V,\tau,\Lambda)$.

### 1. Five-field packets

#### Definition FDA-D1 — packet

A packet consists of

$$
K,\qquad
E\colon K\to\mathrm{Type},\qquad
V\colon (k:K)\to E(k)\to\mathrm{Type},
$$

$$
\tau\colon \{k:K\}\to\{e:E(k)\}\to V(k,e)\to\mathbb{T},\qquad
\Lambda\colon \{k:K\}\to (e:E(k))\to V(k,e)\to\mathrm{Type}.
$$

In words: $K$ says where you are; $E$ says which candidates may be tried
there; $V$ is the check; $\tau$ is the exit into a terminal; $\Lambda$ is
what continuation rules are indexed by successful verifier witnesses. The Lean
record is `DescentPacket`. The Python record is `DescentPacket` with string
and immutable candidate-ID tuple fields. Runtime validity requires nonblank
carrier/verifier/terminalizer/discipline names and a nonempty tuple of distinct,
nonblank candidate IDs. The Lean record itself allows empty types and does not
encode these runtime validity or finiteness conditions.

The Python companion refuses invalid fields or a missing packet before building
a successful result. This runtime validation is separate from the Lean packet
type, which has an inhabitant with carrier `Empty` for every terminal type.

The five fields are the standing-facing data. They are not the eight-field
trace packet of the obstruction calculus. A projection from a richer trace
record to this five-field packet is a separate witness, not an identification
of field names.

### 2. Standing is a dependent pair

A sealed pipeline, given a packet and a proposal, returns either a terminal or
a refusal:

$$
\Pi^\sharp
\colon
\mathrm{Packet}\to\mathrm{Proposal}\to\mathbb{T}+\operatorname{Ref}.
$$

The reconstruction companion writes the same idea as four staged maps, each
valued in an error monad:

$$
\mathrm{route}\colon P\to S+F,\quad
\mathrm{descend}\colon S\to P\to X+F,
$$

$$
\mathrm{verify}\colon S\to X\to E+F,\quad
\mathrm{terminalize}\colon S\to X\to E\to\mathbb{T}+F.
$$

The composite `run` tries them in that order and stops at the first refusal.

#### Definition FDA-D2 — standing

Standing of a proposal $p$ against a packet and a pipeline is the dependent
pair (in the sense of Martin-Löf [1]):

$$
\mathsf{Standing}(p)
:=
\Sigma(t:\mathbb{T})
\bigl(
\Pi^\sharp(\mathrm{packet},p)=\mathsf{inl}(t)
\ \wedge\
\mathsf{IsAuth}(t)
\bigr).
$$

In words: there is a terminal $t$, the pipeline actually produced that $t$
(not a refusal, not a guessed label), and the seven halt guards hold of $t$.
The Lean record is named `Authority`. It has three fields: `terminal`, a path
equality `terminalizerPath`, and `isAuth`. The packet and the proposal are
indices of the record, not optional attachments.

A generated candidate may carry a claimed terminal and even a valid guard
witness. It is a different type. It has no pipeline path, so it is not
standing.

### 3. Seven guards derived from evidence

#### Definition FDA-D3 — derived guards

Let $H$ be a finite evidence record with the following fields: whether the
pipeline accepted the run; whether replay was deterministic; a non-negative
rational residual mass; whether the declared skeleton projection has the same canonical value at each stage boundary; which
candidate identifiers were verified against declared candidates; how many
lifts are pending; whether a refusal is active. The seven guards are *derived*:

1. $g_1$ `accepted` — the pipeline accepted the run.
2. $g_2$ `deterministic` — replay of the same evidence is identical.
3. $g_3$ `zero_residual_mass` — residual mass is exactly $0$.
4. $g_4$ `skeleton_preserving` — canonical snapshots of the declared skeleton
   projection agree at all measured stage boundaries. The default projection is
   the whole routed state. This does not observe transient changes between checks.
5. $g_5$ `exhaustive` — all declared candidate identifiers in $E$ are verified,
   and at least one candidate was declared. Checking zero of zero is not exhaustive.
6. $g_6$ `no_pending_lift` — the pending-lift count is $0$.
7. $g_7$ `no_refusal` — no active refusal sits on the result.

Then

$$
\mathsf{IsAuth}(t)
:\iff
g_1(t)\wedge g_2(t)\wedge g_3(t)\wedge g_4(t)\wedge g_5(t)\wedge g_6(t)\wedge g_7(t).
$$

The preferred companion entry `evaluate_authorization` takes evidence and
calls `derive_guards`. It does not accept $\mathsf{IsAuth}$ as a single
boolean. A compatibility helper accepts a pre-built seven-tuple for tests;
that helper is not a licence to skip derivation.

#### Theorem FDA-T1 — one failed guard kills standing

If $\neg\mathsf{IsAuth}(\mathrm{guards}(t))$, then there is no standing
record whose terminal equals $t$.

**Proof.** A standing record supplies `isAuth : IsAuth (guards terminal)`.
Transport along the assumed equality of terminals. Contradiction. This is
Lean `failed_guard_non_creation`. □

In the companion, flipping any one evidence field so that its derived guard
fails makes `inhabited` false. The tests do this for each of the seven.

### 4. No packet, no standing

#### Theorem FDA-T2 — no supplied packet, no standing

Let the supplied input have type `Option (DescentPacket Terminal)`.
`SuppliedAuthority input p` contains a packet, an equality
`input = some packet`, and `Authority` for that packet and proposal.
Then `SuppliedAuthority none p` is empty.

**Proof.** An inhabitant supplies `none = some packet`, contradicting the
disjoint constructors of `Option`. This is Lean
`missing_supplied_packet_non_creation`. □

The retained historical theorem `uniform_non_creation` assumes that the entire
packet type is empty. That hypothesis is impossible here: choose carrier
`Empty` and define every dependent field by empty elimination. It is not the
formal model of an absent supplied input. Runtime nonblank names and candidate
validation are additional Python conditions, not consequences of FDA-T2.

#### Theorem FDA-T3 — no terminal path, no standing

If every terminal $t$ satisfies $\Pi^\sharp(\mathrm{packet},p)\neq\mathsf{inl}(t)$,
then standing is empty for that packet and proposal.

**Proof.** An inhabitant supplies a path equality to $\mathsf{inl}(t)$. This
is Lean `authority_non_construction`. □

#### Corollary FDA-C1 — a refusal is not standing

If $\Pi^\sharp(\mathrm{packet},p)=\mathsf{inr}(r)$, then standing is empty.

**Proof.** The sums $\mathsf{inl}$ and $\mathsf{inr}$ are disjoint. Apply
FDA-T3. This is Lean `refusal_non_creation`. □

#### Theorem FDA-T4 — a generated candidate is not standing

Let $c$ be a generated candidate with terminal $t_c$ and a valid guard
witness. If the pipeline does not return $\mathsf{inl}(t_c)$, then no standing
record has terminal $t_c$.

**Proof.** A standing record with that terminal would give a path equality,
contradicting the missing path. This is Lean `authority_non_generation`. □

### 5. Fluency and confidence are not standing

The standing type of Definition FDA-D2 has three ingredients: a terminal, a
pipeline path, and $\mathsf{IsAuth}$. It has no field for a logit, a
benchmark score, a majority vote, a routing success flag, or the fluency of a
paragraph. A number in $[0,1]$ cannot inhabit a dependent pair that does not
mention it.

In the companion, `evaluate_authorization` accepts an optional
`logit_confidence` and discards it. With `packet = None` and confidence
$999/1000$, the result is `inhabited = False` and refusal code `R_nopacket`.
The same refusal occurs if the packet is present but invalid (empty carrier).
Green guards do not help: the missing-packet branch is taken first.

That is the whole claim. Fluency can be useful as a search heuristic. It is
not a path equality, and it is not seven derived guards.

### 6. Residual mass from a leftover calculator

Guard $g_3$ needs a non-negative rational residual mass. One lawful source of
that number is the leftover of a finite linear cochain problem solved via exact
linear programming duality (Schrijver [4], Boyd and Vandenberghe [5]), as
constructed in the companion finite obstruction calculus (CODA-FOC [3]). Let
$d_0$ be a repair matrix with rational entries, $x$ a defect vector, and $w$ a
strictly positive rational weight vector. Set

$$
\Phi_1([x])
=
\min_f\,\|x+d_0 f\|_{1,w}.
$$

When $x$ lies in the image of $d_0$, the leftover is $0$ and $g_3$ can hold.
When it does not, the leftover is positive and $g_3$ fails. The companion
function `compute_cochain_residual_quotient` calls `LinearRepairProblem` and
returns an exact rational primal–dual certificate for the unweighted norm
($w_i=1$); the implementation has no general weight-vector argument. A two-row example:

- $d_0=(1,-1)^T$, $x=(2,-2)^T=2\cdot d_0$: leftover $0$.
- $d_0=(1,-1)^T$, $x=(1,1)^T$: leftover $2$ in unweighted $\ell^1$.

#### Proposition FDA-P1 — the solver is not an origin theorem

Attaching $\Phi_1([x])$ to the residual-mass field of the evidence record
feeds guard $g_3$. It does not construct a cochain of standing, does not
prove that standing originates in homology, and does not replace the path
equality of Definition FDA-D2. The leftover calculator may be correct as a
leftover calculator and still not be a theorem about the origin of standing.

The companion also stamps small diagnostic rationals on refusal branches
($1$ for no packet, $1/2$ for a failed $g_3$, $1/5$ for other guard
failures, $0$ for inhabited standing). Those stamps are labels in the
Python result object. They are not $\Phi_1$.

### 7. Reconstruction: history, refusal, soundness, countermodel

The reconstruction file supplies a four-stage pipeline and a small regime
record. A regime $R$ has four predicates: `verifies`, `recordedGrant`,
`truth`, and `entitled`. Standing in that language is

$$
\mathsf{Standing}_R(g,p)
:\iff
\bigl(\exists e.\ R.\mathrm{verifies}(p,e)\bigr)
\ \wedge\
R.\mathrm{recordedGrant}(g,p).
$$

Observation (a factor through a collapsing map) is a different type. It is
not this conjunction.

#### Theorem FDA-T5 — a terminal has a history

If $\mathrm{run}(p)=\mathsf{ok}(t)$, then there exist a sector $s$, descended
data $x$, and evidence $e$ such that

$$
\mathrm{route}(p)=\mathsf{ok}(s),\quad
\mathrm{descend}(s,p)=\mathsf{ok}(x),
$$

$$
\mathrm{verify}(s,x)=\mathsf{ok}(e),\quad
\mathrm{terminalize}(s,x,e)=\mathsf{ok}(t).
$$

**Proof.** Unfold `run`. Each of the first three stages is a match on `ok` /
`error`. An `error` branch makes `run` return `error`, contradicting
`ok(t)`. The remaining branch is the witness. This is Lean
`terminal_has_history`. □

#### Theorem FDA-T6 — routing refusal persists

If $\mathrm{route}(p)=\mathsf{error}(f)$, then $\mathrm{run}(p)=\mathsf{error}(f)$.

**Proof.** Unfold `run`. The first match returns `error(f)`. Later stages are
not called. This is Lean `routing_refusal_persists`. □

#### Theorem FDA-T7 — standing is sound under two extra hypotheses

Assume

$$
\forall p,e.\ R.\mathrm{verifies}(p,e)\Rightarrow R.\mathrm{truth}(p),
$$

$$
\forall g,p.\ R.\mathrm{recordedGrant}(g,p)\Rightarrow R.\mathrm{entitled}(g,p).
$$

If $\mathsf{Standing}_R(g,p)$, then $R.\mathrm{truth}(p)$ and
$R.\mathrm{entitled}(g,p)$.

**Proof.** Standing supplies some $e$ with `verifies` and a recorded grant.
Apply the two hypotheses. This is Lean `standing_sound`. □

The two hypotheses are not supplied by inhabiting the pair. They are extra.
The theorem is an implication, not a verifier-soundness proof.

#### Connection between Operational Standing (FDA-D2) and Regime Standing ($\mathsf{Standing}_R$)

Definition FDA-D2 defines standing $\mathsf{Standing}(p)$ as an internal operational
pipeline record: a dependent pair of a terminal $t\in\mathbb{T}$, a pipeline path
equality $\Pi^\sharp(\mathrm{packet},p)=\mathsf{inl}(t)$, and the conjunction
$\mathsf{IsAuth}(t)$ of seven derived halt guards. In contrast, $\mathsf{Standing}_R(g,p)$
in this section models an epistemic and entitlement regime over abstract verification,
grant, truth, and entitlement predicates.

The words in this connection are not interchangeable.

| Term | Meaning in this section |
| --- | --- |
| EvaluationReceipt | A declared computation produced an outcome. |
| VerifiedReceipt | A supplied verification contract was satisfied. |
| OperationalStanding | FDA-D2: a terminal and the required operational guards exist. |
| Grant | Separately supplied permission. The terminal does not manufacture it. |
| ScopedAuthority | Operational standing and the applicable grant conditions both hold. |
| SemanticSoundness | A theorem under explicit soundness hypotheses, as in FDA-T7. |

FDA's seven guards are `accepted`, `deterministic`, `zero_residual_mass`, `skeleton_preserving`, `exhaustive`, `no_pending_lift`, and `no_refusal`. Aleph's `SevenGuards` in `fm/lean/Aleph/0.8.6.0.3.AuthorityFirewall.lean` is `replayHash`, `matchingReplay`, `terminalizer`, `exhaustive`, `zeroDefect`, `descentWitness`, and `fresh`. Sharing the number seven does not identify the records. `asserted_guards_not_evidence` shows an all-green Aleph guard tuple beside the false claim `1 = 2`. `no_guard_truth_decoder` shows that no function of that tuple reproduces every Boolean claim. Neither countermodel is an adapter from FDA-D2 to Aleph.

Theorem FDA-T7 proves soundness strictly for the regime predicate $\mathsf{Standing}_R(g,p)$
under explicit verifier-soundness and grant-soundness hypotheses within $R$. The supplied
Lean formalization does not connect the operational FDA-D2 record to $\mathsf{Standing}_R$.
This distinction is mathematically essential: a constant-success operational pipeline with
all seven halt guards trivially true can inhabit FDA-D2 while an unrelated regime $R$ has
everywhere-false verification, grant, and truth predicates. In that disjoint scenario, both
soundness hypotheses of Theorem FDA-T7 hold vacuously for $R$, yet this vacuous regime
soundness confers no truth or entitlement on the operational FDA-D2 inhabitant.

To connect operational standing to regime soundness, a system must declare an explicit
regime embedding $R_\Pi$. The canonical embedding sets:

$$
R_\Pi.\mathrm{verifies}(p,e)
:\iff
\exists s,x.\ \mathrm{route}(p)=\mathsf{ok}(s)\ \wedge\ \mathrm{descend}(s,p)=\mathsf{ok}(x)\ \wedge\ \mathrm{verify}(s,x)=\mathsf{ok}(e),
$$

$$
R_\Pi.\mathrm{recordedGrant}(t,p)
:\iff
\Pi^\sharp(\mathrm{packet},p)=\mathsf{inl}(t)\ \wedge\ \mathsf{IsAuth}(t).
$$

By Theorem FDA-T5 (`terminal_has_history`), an operational execution that reaches $\mathsf{inl}(t)$
with all guards satisfied supplies the intermediate evidence $e$ that inhabits
$\mathsf{Standing}_{R_\Pi}(t,p)$. Under this canonical embedding, semantic soundness of that
reached terminal is a sufficient implication: if the stage verifier is semantically sound
($\mathrm{verify}(s,x)=\mathsf{ok}(e)\implies R_\Pi.\mathrm{truth}(p)$) and the terminal
authorization grant is sound ($\Pi^\sharp=\mathsf{inl}(t)\wedge\mathsf{IsAuth}(t)\implies R_\Pi.\mathrm{entitled}(t,p)$),
then the reached terminal is sound for $p$. The converse is not claimed. A verifier can fail
on a proposal that never reaches an authorized terminal, so every authorized terminal can be
sound while the stage verifier is not sound on the whole proposal space. A converse would
need reachability and coverage hypotheses that this manuscript does not supply.
Absent such a declared and validated regime embedding, FDA-D2 operational standing certifies
deterministic host completion and guard satisfaction only; it does not establish semantic
truth, verifier soundness, or institutional authority.

#### Theorem FDA-T8 — untrusted verifier countermodel

There exists a regime $R$ on the unit type such that $\mathsf{Standing}_R$
holds and $R.\mathrm{truth}$ fails.

**Proof.** Take `verifies` constantly true, `recordedGrant` constantly true,
`truth` constantly false, and `entitled` constantly true. Standing holds by
the unit evidence and the unit grant. Truth is false. This is Lean
`untrusted_verifier_countermodel`. □

So: standing without a sound verifier is not truth. The countermodel is
deliberately trivial. That is the point. Nothing in the pair requires the
verifier to track truth.

A bicategorical packaging of the same stages — a displayed bicategory of
finite authorization systems, Kleisli pasting of refusals — has been
sketched in companion notes. No bicategory axioms, pasting theorem, or
Kleisli soundness result is proved here.

### 7.5 Authority Firewall Synthesis & Verification Limits

This section synthesizes the foundational results established across the 007_AUTHORITY_FIREWALL monograph series (Papers 004, 005, 027, 030):

> **Status of FDA-T9 to FDA-T12 (retyped 2026-09-23).** The ledger cited four Lean declarations for these items: `GTFDA.coproduct_separation`, `GTFDA.role_non_impersonation`, `GTFDA.authority_gap_fence` and `GTFDA.authority_typing_boundary`. None of them exists in `lean4/Coda/Fda/GtfdaAuthorityCore.lean`, and the Lean claim map covers FDA-D1 to FDA-T8 only. Those pointers are **WITHDRAWN 2026-09-23**. Each item below states what does back it. The headings keep their numbers, so citations to them still resolve.

#### Policy FDA-T9 — residual outcomes require an explicit promotion rule

*Status.* The refusal-branch result FDA-C1 is proved. The earlier categorical
claim that constructor disjointness implies an empty set of natural
transformations is withdrawn as false.

The terminal convention separates an authority constructor from a residual
constructor. The package declares no rule that converts a residual outcome
into standing; constructing standing still requires the path and guards of
FDA-D2. This is a restriction of the declared interface.

Constructor disjointness does not prohibit maps between summands. For a concrete
countermodel, take the category with one object and only its identity and two
constant singleton functors. There is one natural transformation between those
functors, although the two singleton injections into their coproduct remain
distinct. FDA-C1 therefore supports refusal-branch exclusion, not a general
categorical no-map theorem.

#### Policy FDA-T10 — Role Non-Impersonation & Rubber-Stamp Prohibition (Paper 004)

*Status.* A declared role contract, not a theorem. The nearest Lean result is FDA-T4 (`GTFDA.authority_non_generation`): a generated candidate without a terminalizer path is not standing.

Proposals and evidence evaluations do not constitute authority:
$$\boxed{ p \in \mathcal{P} \not\Rightarrow \mathsf{Auth}(p) }$$
Under the declared Omega role contracts, the six tower positions ($\partial, \mathbb{A}, \chi, \mathfrak{O}, \kappa, \Lambda\Omega$) form non-identifiable roles. An internal proposer generating candidates $p \in \mathcal{P}$, an evaluator computing $\Phi_1$, or a transport functor computing $\tau^\sharp$ cannot impersonate an authority terminal. Any pipeline configuration where a proposal process serves as terminal authority for its own output is strictly prohibited (rubber-stamp prohibition).

#### Scope fence FDA-T11 — The Authority Gap & Exactness Fraud Criterion (Paper 005)

*Status.* A non-implication plus a routing policy. This paper defines no semantic-correctness predicate, so the non-implication is a scope fence, not a theorem. The routing sentence is a policy.

A vanishing quotient defect does not imply semantic correctness:
$$\Phi_1(\Omega) = 0 \not\Rightarrow \text{Semantic Correctness}$$
A degenerate observation can conceal distinctions that the selected quotient
does not measure. No observer-erasure theorem is proved in this package.
External institutional licensing is a separate application policy; the FDA
runtime does not model or confer such a license.

#### Scope fence FDA-T12 — Verification Limits & Authority Typing Boundary (Paper 030)

*Status.* A scope fence. The formal content nearest to it is FDA-T7 (standing is sound only under explicit verifier-soundness and grant-soundness hypotheses) and FDA-T8 (a countermodel without them).

The package does not formalize verifier adequacy, an external authority root,
or a general impossibility theorem for self-auditing. Its precise result is
FDA-T7's conditional implication and FDA-T8's countermodel without soundness
hypotheses. The labels `ContractAuthority`, `VerifierScopedAuthority`, and
`SemanticAuthority` are policy vocabulary, not additional Lean witness types.

### 8. Computational companion

The production module `code/fda/coda_fda_core.py` validates five-field packets,
derives the seven guards from evidence, refuses a missing packet even at
high confidence, and optionally attaches an exact rational leftover
certificate to guard $g_3$. Arithmetic on residual mass is exact rational;
floats and booleans in scalar position raise `TypeError`.

The separate `code/fda/coda_fda_pipeline.py` executes the four stages. Its constructor
requires an exact repair matrix and a callback exposing the finite pending-lift
registry. A skeleton projection defaults to the whole routed state. Each
candidate's descent, witness, and independently checked certificate are recorded;
the residual policy is the maximum distance over every declared candidate.
A positive distance blocks terminalization. The terminal uses the first candidate
and its own certificate. Missing measurements, malformed certificates, state
changes at measured boundaries, active lifts, and skipped replay block operational
authorization.

The canonical trace serializes the packet, proposal, repair map, all stage events,
all candidates, certificates, measured skeletons and lift IDs. Its SHA-256 digest
is recomputable from that payload using sorted, compact, UTF-8 JSON. Container
types are tagged, so user dictionaries cannot impersonate numeric encodings.
The selected evidence is rechecked against its stored snapshot after later
candidates run. A hash checks integrity of recorded data, not
authenticity or truth. Replay compares two complete execution payloads under the
same declared callbacks. Callback definitions, skeleton projection, lift-registry
completeness, and external state are explicit model assumptions.

Lean files in `lean4/`:

- `GtfdaAuthorityCore.lean` — bounded standing core: packet, guards, standing
  record, and definitional emptiness theorems FDA-T1–T4;
- `FDA.lean` and `Algebra.lean` — wraps reconstruction
  for FDA-T5–T8;
- `Core.lean` — re-exports the files above.

There are no `sorry` stubs in those files. The reconstruction theorems use
the ordinary Lean kernel. They do not prove that any particular verifier is
sound, and they do not prove an origin-of-standing cochain.

Adversarial tests include: empty carrier; missing packet with confidence
$999/1000$; each single-guard failure; zero declared candidates; float
rejection; strict boolean type enforcement; candidate identifier set binding;
forged certificate rejection; leftover $0$ and leftover $2$ on the two-row
cochain example.

### 9. Limitations

The packet carrier and candidate types in Lean are unrestricted `Type u`
fields; the Lean mechanization establishes definitional structure laws, not
finiteness bounds. The leftover solver is linear and finite-dimensional.
Lean proves definitional emptiness and the reconstruction implications
above. It does not prove verifier soundness, semantic packet soundness, or
an origin-of-standing cochain. The leftover calculator of Section 6 is a
leftover calculator. The policy evaluator consumes caller attestations. The separate execution
harness checks finite records and declared callbacks at stage boundaries. Neither
establishes semantic verifier soundness, absence of undeclared external work, or
determinism beyond the two compared runs.

### References

1. P. Martin-Löf, *Intuitionistic Type Theory*, Bibliopolis, 1984.
2. G. C. Necula, “Proof-carrying code,” in *POPL*, 1997.
3. J. H. Carroll, *The Finite Obstruction Calculus: Exact quotient diagnostics,
   dual witnesses, two-stage coherence, and transport (CODA-FOC)*, 2026. <https://doi.org/10.5281/zenodo.20195157>
4. A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986.
5. S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University
   Press, 2004. <https://web.stanford.edu/~boyd/cvxbook/>

<a id="part-gtla"></a>

## CODA-GTLA (was ANA-109)

### Abstract

This note is a spine, not a new calculus. Six companion papers already do six
different jobs: measuring an obstruction leftover, recording standing,
transporting a picture, comparing overlaps, reading a shadow, and computing a
leftover vector. A leftover class is not standing. The Lean in this package
records presentations, spans, traces, and a firewall on declared finite
records. Theorems that live in FOC, FDA, MUR, OR, CS, and A are cited there,
not re-proved here. The package includes the vendored `Coda.A` residual algebra used by its wrappers; the other companion results remain external citations.

### Introduction

It is easy to treat six desks as one machine. You measure a leftover, you
move a picture, you glue two pairs, you look at a blurry photo, and you talk
as if any one of those had answered the standing question. They have not.

A picture. Six jobs, six papers:

1. **Obstruction** (FOC). A defect is a vector you may change only by adding
   a licensed linear repair. What cannot be cancelled is a leftover number.
2. **Standing** (FDA). Standing is a recorded pair: a pipeline actually
   produced a terminal, and seven halt guards derived from evidence all hold.
   A proposal is not that pair.
3. **Transport** (MUR). A commuting square says: look after the move, or move
   after the look. Collisions travel. The square is not target standing.
4. **Comparison** (OR). Two overlapping pairs glue to a unique triple exactly
   when they agree on the shared slot. Glue is not a grant.
5. **Shadow** (CS). A fine look can be forgotten to a coarse one. Four
   Boolean pairs share two first coordinates; the first coordinate does not
   determine the second. A blurry photo is not the original.
6. **Leftover** (A). A linear correction $C$ applied to $x$ leaves
   $x-Cx$. That vector is zero if and only if $Cx=x$. A leftover is not a
   decision and not an origin story.

This package does not invent a seventh calculus that absorbs those six. It
records how a finite evaluator may call them in order, and it records the
one sentence the six jobs already separate: a leftover class is not standing.

The theory is refuted by any of: a leftover class treated as standing; a
commuting square treated, by itself, as target standing; a unique glue of
incompatible overlaps treated as a grant; a coarse look treated as recovering
the forgotten bit; a closed leftover routed to the standing branch of the
finite evaluator below; or a bicategory of all comparison systems claimed as
a theorem of this note.

### Notation

- FOC, FDA, MUR, OR, CS, and A are the six companion papers cited in the
  references. Q and the CS–Q bridge are later notes; they are not jobs of
  this spine.
- A *finite presentation* is a named finite carrier $V$ together with a
  symmetric, zero-on-diagonal table of nonnegative differences.
- A *comparison span* from $P_1$ to $P_2$ is an intermediate carrier $M$
  with maps $M\to V_1$ and $M\to V_2$, together with a nonnegative
  *span cost*.
- A *trace* is a span plus a step count and a nonnegative *work cost*.
  Forgetting the work leaves the span.
- $\Phi_1([x])$ is the cheapest first-stage leftover of a defect $x$ after
  licensed linear repairs, as in FOC. $\Gamma_2([d_1 x])$ is the cheapest
  next-stage leftover. Those numbers live in FOC, not here.
- Standing, as in FDA, is a dependent pair: a terminal actually produced,
  and seven derived halt guards. This note does not re-prove that pair.
- A *leftover class* is the class of a vector in the cokernel of a
  projection, as in A. It is a class in a quotient, not a standing record.

The FDA guard identifiers are g₁ `accepted`, g₂ `deterministic`, g₃ `zero_residual_mass`, g₄ `skeleton_preserving`, g₅ `exhaustive`, g₆ `no_pending_lift`, and g₇ `no_refusal`. These names refer to `coda_fda_core.derive_guards` in the separate FDA package. They are requirements on evidence for the selected terminal. The app firewall uses a different checklist. Aleph `SevenGuards` in `fm/lean/Aleph/0.8.6.0.3.AuthorityFirewall.lean` is a third record: `replayHash`, `matchingReplay`, `terminalizer`, `exhaustive`, `zeroDefect`, `descentWitness`, `fresh`. The shared count is not an identification. `asserted_guards_not_evidence` and `no_guard_truth_decoder` are countermodels for that Aleph record.

A **finite pipeline record** in this package is a declared tuple of flags
and leftover numbers: whether a candidate list is nonempty, whether a coarse
look matches a forgotten fine look, whether declared overlaps agree, the two
leftover numbers, and whether a standing licence flag is set. The evaluator
below reads that tuple. It does not construct the six companion theorems.

### 1. Six jobs, cited not re-proved

Each job has a home paper. This section names the job and points. It does
not replay the proofs.

#### Obstruction — FOC

A defect is a vector. Licensed repairs add vectors from a declared image
$\operatorname{im}d_0$. The leftover $\Phi_1([x])$ is the cheapest weighted
$\ell^1$ distance from $x$ to that image. A dual vector that annihilates
the whole repair subspace certifies a positive leftover. Three labels
exhaust a well-posed input: exact repair, coherent residual, or nonclosed
defect. The labels classify the vector. They do not choose an action.
See FOC Theorems FOC-T1–T4.

#### Standing — FDA

A proposal is not a decision. Standing is inhabited only when a five-field
packet exists, a four-stage pipeline returns a left injection
$\mathsf{inl}(t)$, and seven halt guards derived from evidence hold of $t$.
A confidence score is not that pair. One of the seven guards may read
leftover mass from the FOC solver; that solver measures leftover. See FDA
Definitions FDA-D1–D2 and Theorems FDA-T1–T7.

#### Transport — MUR

A transport is a commuting square: $q(F(x))=\bar F(p(x))$. Two such squares
paste. If $p(x)=p(y)$, the images still collide. A later function of the
observation cannot split a collision. The square is a certificate that the
move is compatible with looking. It is not, by itself, a standing record in
the target. See MUR Theorems MUR-T1–T4.

#### Comparison — OR

Pairs $(a,b)$ and $(b',c)$ glue to a unique triple if and only if $b=b'$.
An empty support sieve is a hard refusal. Four square labels — strict
commute, exact repair, closed leftover, open leftover — are diagnoses of a
defect, not grants. See OR Theorems OR-T1–T4.

#### Shadow — CS

A fine look forgotten along $\mathrm{forget}$ is a coarse look. Fibre
constancy on the coarse fibres implies fibre constancy on the fine fibres.
Four Boolean pairs collapse onto two first coordinates; the second
coordinate does not factor through the first. A written limit is a name, not
an answer. See CS Theorems CS-T1–T5.

#### Leftover — A

$\mathrm{residual}(C,x):=x-Cx$. That leftover is zero if and only if
$Cx=x$. If $C$ is a projection, the leftover lies in $\ker C$, and leftover
of leftover is leftover. A linear map that commutes with two corrections
carries leftovers to leftovers. Two vectors have the same leftover if and
only if they differ by a vector in $\operatorname{im}C$. A leftover is not
a decision and not an origin story. See A Theorems A-T1–T7 and Proposition
A-P1.

| Job | Home paper | What this package does |
|---|---|---|
| Obstruction leftover $\Phi_1,\Gamma_2$ | FOC | Reads declared numbers; Python may call the FOC solver |
| Standing pair | FDA | Reads a licence flag; does not inhabit FDA `Standing` |
| Transport square | MUR | Not re-proved |
| Overlap glue | OR | Boolean `gluingSucceeded`; not OR-T1 |
| Coarse/fine look | CS | Boolean `refinementConsistent`; not CS-T3 |
| Leftover vector $x-Cx$ | A | Leftover constructor; the Lean file carries `Coda.A` |

Those six jobs remain six jobs. Composing them in a finite evaluator does
not identify leftover with standing, glue with a grant, or a shadow with
the original.

### 2. Local records: presentations, spans, traces

What this package adds is small. It records finite presentations, comparison
spans, traces, and an evaluator on declared finite records. The Lean
namespace is `CodaGtla`. The Lean carriers are types with decidable equality and a
difference table valued in $\mathbb{N}$.

#### Definition GTLA-D1 — finite presentation

The Lean presentation record is a type $V$ of carrier points, with decidable
equality, and a map $\mathrm{diff}:V\to V\to\mathbb{N}$ such that
$\mathrm{diff}(x,x)=0$ for every $x$. The Lean record is
`CodaGtla.Presentation`.

Finiteness is an explicit Python restriction, not a field of the Lean record.
The Python companion also asks the table to be symmetric and the carrier to
be inhabited. Those extra checks are implementation contracts, not extra
Lean axioms.

#### Definition GTLA-D2 — comparison span

A comparison span from $P_1$ to $P_2$ is an intermediate type $M$, maps
$M\to P_1.V$ and $M\to P_2.V$, and a span cost in $\mathbb{N}$. The Lean
record is `CodaGtla.ComparisonSpan`.

The *diagonal span* on $P$ takes $M=P.V$ and both maps equal to the
identity, with cost $0$. Composition of spans $S_1:P_1\to P_2$ and
$S_2:P_2\to P_3$ is the pullback set of pairs $(m_1,m_2)$ with matching
middle point, with cost the sum of the two costs.

#### Theorem GTLA-T1 — diagonal cost is zero

The diagonal span has cost $0$.

**Proof.** By definition of `diagSpan`. This is Lean
`CodaGtla.diagSpan_cost_zero`. □

#### Theorem GTLA-T2 — composite cost is subadditive

The cost of a composite span is at most the sum of the costs.

**Proof.** In this record the composite cost *is* the sum, so the inequality
is reflexivity of $\le$ on $\mathbb{N}$. This is Lean
`CodaGtla.compSpan_cost_subadditive`. □

The inequality is recorded because a coarser cost, or a cost that dropped
duplicates in the pullback, would still have to obey it. This package does
not prove a bicategory of all comparison systems, and it does not identify
these spans with the gluing theorem of OR. OR-T1 is about pairs in
$A\times B$ and $B\times C$. The span record is a finite diagram with a
cost. They are neighbours, not the same theorem.

#### Definition GTLA-D3 — trace

A trace from $P_1$ to $P_2$ is a step count, a work cost in $\mathbb{N}$,
and an underlying span. The Lean record is `CodaGtla.Trace`. The identity
trace has zero steps, zero work, and the diagonal span. Composition adds
steps, adds work, and composes the underlying spans. *Erasure* forgets steps
and work and returns the span.

#### Theorem GTLA-T3 — identity work is zero

The identity trace has work cost $0$.

**Proof.** By definition of `idTrace`. This is Lean
`CodaGtla.idTrace_work_zero`. □

#### Theorem GTLA-T4 — erasure preserves identity

Erasing the identity trace yields the diagonal span.

**Proof.** By definition. This is Lean `CodaGtla.eraseTrace_id`. □

#### Theorem GTLA-T5 — erasure preserves composition

Erasing a composite trace yields the composite of the erased spans.

**Proof.** By definition. This is Lean `CodaGtla.eraseTrace_comp`. □

So work can be positive while the underlying span is a round-trip of cost
zero. That is a two-level accounting on these records. It is not a theorem
that every groupoid embeds, and it is not a claim that computational effort
is a physical observable. The Python companion exhibits the accounting on
the finite groups $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}/3\mathbb{Z}$ as
worked examples.

### 3. A leftover class is not standing

The six jobs already separate leftover from standing. This package records
the separation on a finite evaluator, so a reader can see it fail in the
way the tests are written to fail.

#### Definition GTLA-D4 — three terminal kinds

A terminal of the finite evaluator is exactly one of:

- a standing branch, labelled `authorized` in the Lean inductive;
- a closed-leftover branch, labelled `closedResidual`;
- a refusal branch, labelled `refused`.

The three predicates `IsAuth`, `IsAnomalon`, and `IsRefused` read those
constructors. The names in the code are historical. The residual constructor
stores an identifier and a natural-number distance; it does not itself
construct a quotient class from A. The authorized constructor likewise
does not construct an FDA standing record.

#### Definition GTLA-D5 — finite pipeline record

A pipeline input is a declared tuple

$$
(\texttt{sieveNonEmpty},\
\texttt{refinementConsistent},\
\texttt{gluingSucceeded},\
\Phi_1,\
\Gamma_2,\
\texttt{licenseGranted}).
$$

The evaluator `evaluatePipeline` reads the tuple in order: empty candidate
list refuses; inconsistent refinement or failed glue refuses; positive
next-stage leftover refuses; zero first-stage leftover with the licence
flag set takes the standing branch; zero first-stage leftover with the
licence flag unset refuses; a positive first-stage leftover with zero
next-stage leftover takes the leftover branch.

Those flags are inputs. The evaluator does not prove FOC duality, FDA
standing soundness, OR gluing uniqueness, or CS fibre constancy. It copies
declared answers.

#### Theorem GTLA-T6 — empty sieve is a refusal

If `sieveNonEmpty` is false, the evaluator returns a refusal.

**Proof.** The first branch of `evaluatePipeline` is that check. This is
Lean `CodaGtla.pipeline_empty_sieve_refused`. □

That is the OR empty-sieve job, cited not re-proved: an empty support
sieve is a hard refusal (OR). Here the sieve is a Boolean on a finite
record.

#### Theorem GTLA-T7 — a leftover class is not standing

If the candidate list is nonempty, refinement and glue flags are true,
the next-stage leftover is zero, and the first-stage leftover is
positive, the evaluator returns a closed leftover, not a standing
branch.

**Proof.** After the refusal checks, the remaining case with
$\Phi_1>0$ is `closedResidual`. This is Lean
`CodaGtla.pipeline_closed_residual_anomalon`. □

That is the A job, cited not re-proved: leftover of a projection is a
vector in a kernel, and a leftover is not a decision (A-T1, A-P1). The
finite evaluator records the same refusal to treat a positive leftover as
a yes.

#### Theorem GTLA-T8 — the three kinds are pairwise disjoint

No terminal is both a standing branch and a leftover class, both a
standing branch and a refusal, or both a leftover class and a refusal.

**Proof.** Case analysis on the inductive. This is Lean
`CodaGtla.auth_disjoint_anomalon`, `auth_disjoint_refused`, and
`anomalon_disjoint_refused`. □

Disjoint constructors are not a conservation law for a tower. They are
the statement that this inductive has three different constructors.

#### Theorem GTLA-T9 — zero leftover without a licence is not standing

There is a pipeline record with $\Phi_1=0$, licence flag false, whose
output is a refusal and not a standing branch.

**Proof.** Take a nonempty sieve, consistent refinement, successful glue,
both leftover numbers zero, and `licenseGranted=false`. The evaluator
hits the unlicensed zero-leftover refusal. This is Lean
`CodaGtla.non_promotion_firewall`. □

Zero leftover means, in FOC, that the defect already lies in the repair
image. In A, leftover zero means $Cx=x$. Neither sentence is a standing
record. FDA standing still needs a packet, a pipeline path, and seven
guards. The licence flag in this finite record is a declared stand-in for
that pair, not a proof of FDA-T7.

#### Theorem GTLA-T10 — the same leftover numbers can disagree on standing

There are two pipeline records with equal $\Phi_1$ and equal $\Gamma_2$
such that one lands in the standing branch and the other does not.

**Proof.** Take both leftover numbers zero, both sieves nonempty, both
refinement and glue flags true. Set the licence flag true on the first
record and false on the second. This is Lean
`CodaGtla.observation_collision_distinct_authority`. □

FDA already exhibits an observation collision: two states can look the
same and disagree on standing (FDA-04, cited). CS already exhibits four
dots that share a first coordinate and disagree on the second (CS-T3,
cited). The finite evaluator records the same pattern on leftover
numbers: $\Phi_1$ and $\Gamma_2$ do not determine the standing branch.
The same pair of records is an instance of `Aleph.Obstruction.O`: the report is the diagnostic pair, and the demand is standing. Equal reports with unequal standing are an obstruction on those supplied terms. The obstruction does not create a grant.

A licensed zero-leftover record does take the standing branch of this
evaluator (Lean `pipeline_licensed_exact_authorized`). That is a clause
of the finite `if`. It is not FDA standing, and it is not a theorem that
zero leftover creates a grant. The interesting clauses are Theorems
GTLA-T7 and GTLA-T9: leftover is not a yes, and zero leftover is not a
yes either.

### 4. When the layers disagree

The six jobs can agree or disagree. Disagreement is data, not a bug to be
averaged away. OR already forbids averaging conflicting detectors. This
section lists the finite disagreements the companion actually runs.

**Empty list versus leftover.** An empty candidate list refuses before
any leftover is computed. The obstruction desk never sits. That is
Theorem GTLA-T6.

**Failed glue versus leftover.** If declared overlaps disagree, the
evaluator refuses. The leftover numbers are not consulted. Comparison
failed; obstruction is not asked to paper over it.

**Open leftover versus closed leftover.** A positive next-stage leftover
is a nonclosed defect in FOC. The evaluator refuses. A positive
first-stage leftover with zero next-stage leftover is a coherent FOC
residual. The evaluator records that diagnostic label. Its relation to an
A projection requires the hypotheses stated in Section 4.3. Those are different
constructors (Theorem GTLA-T8).

**Closed leftover versus standing.** Theorem GTLA-T7. The leftover desk
returns a class. The standing desk is not thereby inhabited.

**Zero leftover versus standing.** Theorem GTLA-T9. The obstruction desk
returns zero. The standing desk still needs its own pair.

**Same leftover, different standing.** Theorem GTLA-T10. Two records can
share $\Phi_1$ and $\Gamma_2$ and disagree on the licence flag. Looking
at the leftover numbers cannot tell them apart.

The Python companion runs these cases as exact rational matrices. One
worked triple:

1. Defect $(1,-1)$ with repair map $d_0=(1,-1)^\top$ and next map
   $d_1=(1,1)$, licence flag true: first-stage leftover $0$, standing
   branch of the finite evaluator.
2. Defect $(1,1)$ with the zero repair map and zero next map, licence
   flag false: first-stage leftover $2$, leftover branch.
3. Empty candidate list: refusal, no leftover computed.

The first case is not a proof that leftover zero is standing. It is the
evaluator reading a declared licence flag. Drop that flag and the same
defect is a refusal (Theorem GTLA-T9). Treat case 2 as a yes, and the
tests fail.

### 4.3 Coalesced Synthesis of the Six Foundational Invariant Boundaries

This monograph integrates the foundational results established across the Finite Obstruction Calculus series (Papers 004, 005, 027, 028, 029, 030):

1. **Role Non-Impersonation Program (Paper 004):** Proposals are not authority ($p \in \mathcal{P} \not\Rightarrow \mathsf{Auth}(p)$). The six governance tower positions ($\partial, \mathbb{A}, \chi, \mathfrak{O}, \kappa, \Lambda\Omega$) form non-identifiable roles; internal evaluators cannot serve as terminal authority for their own outputs (rubber-stamp prohibition).
2. **The Authority Gap & Exactness Fraud (Paper 005):** A vanishing quotient defect does not imply semantic correctness ($\Phi_1 = 0 \not\Rightarrow \text{Truth}$). Observers erase defects rather than repairing them (Lemma O1). An exact zero defect without a matching declared licence routes to $\mathbb{F}_{\mathrm{term}}$ (`REFUSED`) in this package, by GTLA-T9.
3. **Coproduct Separation Theorem (Paper 027):** The terminal certificate type splits as a coproduct $\mathbb{T} = \mathbb{T}_{\mathsf{auth}} \oplus (\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}})$. No residual or diagnostic outcome inhabits the authority summand in the declared sum type. ~~The proposed absence of natural transformations from residual data to authority (OPEN).~~ *(WITHDRAWN 2026-09-28: the inference from disjoint coproduct constructors to an empty set of natural transformations is false in general; countermodel: two constant singleton functors admit a unique natural transformation while their coproduct injections remain distinct.)* Constructor disjointness (Theorems GTLA-T8 and FDA-C1) is retained; promotion restrictions from residual outcomes to standing are an interface policy of the declared system. A stronger categorical no-map statement would require additional hypotheses not supplied here.
4. **Finite Authority & Non-Terminal Computation (Paper 028):** Reasoning authority is not generated; it is terminalized. Syntactic symbol manipulation is not standing authority. Exhaustion of a declared time or step budget, or empty candidate support sieves, is required by the external policy to fail closed into $\mathbb{F}_{\mathrm{term}}$ (`REFUSED`). The finite GTLA evaluator has no timer or unbounded-loop implementation.
5. **Historical register note (Paper 029):** The formula $\mathrm{Real}_0 = \text{Primitive Difference} \cup \text{Structure}$ stays in the historical record. It is not an active foundational partition, and ANA-666 One does not supply it. Primitive Difference in that formula already names a nonzero obstruction posterior to a declared evaluation. ~~Non-zero coherent obstructions ($\Phi_1 > 0, \Gamma_2 = 0$) are irreducible in the cokernel $V / \operatorname{im}(C)$ and must be locked into the Anomalon register without smoothing.~~ *(WITHDRAWN 2026-09-23: $C$ and $d_0$ were unrelated. The printed $\Gamma_2$ in that withdrawn sentence is also ambiguous: ANA-110's $\Gamma_2$ is raw closure $\|d_1 h\|_1$, while ANA-108's $\Gamma_2$ is repaired closure $\min_u\|d_1 x+a_2 u\|_1$.)* With $C$ idempotent and $\operatorname{im} C = \operatorname{im} d_0$, a class with $\Phi_1 > 0$ has non-zero leftover $x - Cx$, and no repair from $\operatorname{im} d_0$ changes it (CODA-A Theorem A-T9, restated 2026-09-23). That leftover need not be a minimum-norm representative. Retaining such a class in a register is a declared policy. The policy does not create authority.
6. **Verification Limits & Authority Typing (Paper 030):** Verifiers face the elaboration-is-not-auditing obstruction (C4 irreducible trust root). Authority is strictly typed as `ContractAuthority` and `VerifierScopedAuthority`; `SemanticAuthority` is UNAVAILABLE without an external ground-truth oracle.

### 5. Computational companion

The production module `code/gtla/coda_gtla_core.py` stores finite presentations
and spans, adds trace work, and runs the finite evaluator on exact
rational matrices. Arithmetic is exact rational; floats and booleans in
scalar position raise `TypeError`. The FOC leftover numbers, when the
glue flag is true, are delegated to the shipped $\ell^1$ quotient solver
of the obstruction companion. Substituting an $\ell^2$ leftover, granting
the standing branch on leftover zero without the licence flag, or routing
a closed leftover to the standing branch, is a fault the tests are
written to kill.

The Lean is the modules in `lean4/Coda/Gtla/` and `lean4/Coda/Shared/`, with no imports beyond the
prelude. In order it holds:

- the reconstruction foundations and the vendored `Coda.A` residual algebra,
  so this package can *cite* those identities; it does not re-prove them;
- presentations, spans, traces and the three terminal constructors
  (Definitions GTLA-D1–D4);
- Theorems GTLA-T1–T5;
- the finite evaluator (Definition GTLA-D5) and Theorems GTLA-T6–T7;
- Theorems GTLA-T8–T10;
- axiom audits for the declarations above.

Its header maps each GTLA identifier to its Lean declaration.

There are no `sorry` stubs in that file. The local theorems use the
ordinary Lean kernel. Bicategories, H3'' glue of overlapping shadows, and
a general linear-programming duality theorem are not proved here.

Adversarial tests include: identity span cost zero; empty sieve refusal;
closed leftover not standing; zero leftover without a licence flag not
standing; two records with equal leftover numbers and unequal standing
branches; float rejection.

#### 5.1 Finite evidence boundaries and routing

Profiles must have equal lengths. With a structured cover, gluing checks
every shared coordinate of nonempty supplied charts, including intersections omitted from the optional
overlap-flag table. The returned global domain and section restrict to all
local sections. Without a cover, tuple indices are the declared common
domain. A caller-supplied flag cannot certify inconsistent values.

Both quotient distances are computed exactly whenever the FOC stage runs.
A skipped stage records absent distances. Terminalization rechecks its
stage records against the input. Full-record digests bind the input matrices,
profiles, sections, witnesses, token fields and outcomes; they do not
authenticate those records. `AuthorityToken` is a declared model licence,
with subject and scope checks. Its validity field and opaque signature label
are assumptions; no external signature verification is implemented.

| First applicable condition | Local output |
|---|---|
| Empty sieve, inconsistent refinement, failed gluing, or mismatched stage evidence | Refusal; skipped distances absent |
| Successful earlier stages and $\Gamma_2>0$ | Refusal with computed distances |
| Successful earlier stages, $\Phi_1=\Gamma_2=0$, matching declared licence | Authorized constructor in the model |
| Successful earlier stages, $\Phi_1=\Gamma_2=0$, no matching declared licence | Refusal |
| Successful earlier stages, $\Phi_1>0$, $\Gamma_2=0$ | Closed residual with exact dual certificate, independently of licence |

The historical `execute_two_rule_repair_loop` name now returns a repair or
positive-residual report. It supplies no extended carrier and no enumeration
of tied minimizers; `ties_retained=None` records that unevaluated obligation.

#### 5.2 A bounded two-row cycle quotient

The Python bicomplex has $0\le p\le2$ and $0\le q\le1$, exact rational
matrices, horizontal square-zero laws, and anticommuting horizontal/vertical
maps. For an $\omega\in C^{0,1}$ with $d_h\omega$ in the image of $d_v$,
solve $d_v\eta=-d_h\omega$. The target of the resulting class is

$$E_2^{2,0}=\ker(d_v^{2,0})/d_h^{1,0}(\ker(d_v^{1,0})).$$

Anticommutation and $d_h^2=0$ put $d_h\eta$ in the numerator. Two choices of
$\eta$ differ by a vertical cycle, so their outputs differ by a displayed
boundary. Replacing $\omega$ by a vertical boundary change changes $\eta$
by a horizontal image and does not change this class. This justifies the
bounded cycle quotient used by `certify_d2_quotient_bounds`. Inputs and
optional fluxes outside the required kernels are rejected.

By contrast, $[d_h\eta;0]=D_1[\eta;\omega]$ is always a total-complex
boundary. Its distance modulo $\operatorname{im}D_1$ is zero and cannot
measure the E2 class. The earlier positive triangle example used an invalid
flux and is withdrawn. The canonical triangle has a zero E2 target quotient.

A genuine finite nonzero example takes all six component spaces to be
$\mathbb Q$, $d_h^{0,1}=d_h^{1,0}=d_v^{1,0}=1$, and every other map zero.
All four bicomplex identities hold. For $\omega=1$, $\eta=-1$, the E2
boundary space is zero, and the class $-1$ has exact quotient distance $1$.
The test checks the primal and dual witnesses as well as the total-boundary
identity. This is a bounded two-row example, not a general spectral-sequence
construction. Counting faces through degree two gives no proof that
truncation preserves cohomology or that LP enumeration is polynomial-time.

### 6. Limitations & Explicit Nonclaims

The local theorems are equalities and case splits on declared finite
records. They hold for those records. They are not theorems of FOC, FDA,
MUR, OR, CS, or A. Those papers keep their own theorems.

This note does not prove a bicategory of comparison systems, a simplicial
duality, an origin of leftover, or a standing record from a leftover
class. Q and the CS–Q bridge are later notes: metric completion and
Lipschitz access are not jobs of this spine.

A leftover class is a class in a quotient. Standing is a recorded pair.
Theorem GTLA-T7 is the whole claim of the spine: those are different
jobs.

### References

1. J. H. Carroll, *The Finite Obstruction Calculus: Exact quotient
   diagnostics, dual witnesses, two-stage coherence, and transport
   (CODA-FOC)*, 2026.
2. J. H. Carroll, *Finite Descent Authority: Packets, Pipelines, and Seven
   Halt Guards: A proposal is not a decision (CODA-FDA)*, 2026.
3. J. H. Carroll, *Meta & Universal Re-Presentation: Commuting
   Squares, Composition, and Irreversible Forgetting: A commuting square is
   not target standing (CODA-MUR)*, 2026.
4. J. H. Carroll, *Omniversal Re-Presentation: Re-Presentations Transport
   Rules (CODA-OR)*, 2026.
5. J. H. Carroll, *The Continuum Shadow: Continuum Re-presentations that
   Descend to the Finite Calculus (CODA-CS)*, 2026.
6. J. H. Carroll, *The Continuum Shadow to Continuum Bridge: Finite completion
   and enclosure (CODA-CS-Q)*, 2026.
7. J. H. Carroll, *The Continuum: Continuum Representations via Completion
   and Enclosure (CODA-Q)*, 2026.
8. J. H. Carroll, *The Anomalon: Residuals, Kernels, and Cokernels
   (CODA-A)*, 2026.
9. S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed.,
   Springer, 1998. <https://doi.org/10.1007/978-1-4757-4721-8>
10. S. Axler, *Linear Algebra Done Right*, 3rd ed., Springer, 2015.
    <https://doi.org/10.1007/978-3-319-11080-6>

---

## Two Rules consolidation — 2027-01-01 (TRC)

Source evidence: the 20-round Symbol Game experiment, frozen at
`22e3409a931efa6075da462b3f92f74f60acf1c1`
(`experiments/sg0/the_two_rules/expedition_i/`, PR #1970):
20 settled rounds, 12 parsed responses, 9 executed finite checks,
3 refused checks, 8 rounds without an executed check.
`AuthorityEffect: None` throughout. The experiment did **not**
establish exhaustiveness of the two rules, a third primitive rule,
or the emergence of GR or QM. Exhaustiveness of R1/R2 remains
**OPEN**.

Canonical owner of the shared mathematics consolidated here:
`fm/lean/Aleph/TwoRulesConsolidation.lean`
(`Aleph.TwoRulesConsolidation`, Lean core only), together with the
pre-existing owners it references and does not restate:
`Aleph.Obstruction` (descent to the realized-report quotient),
`Aleph.Refinement` (`Joint`, `joint_kernel_iff_inter`,
`factors_trans`), `AlephCore.RepairMinimality`
(`demand_change_ne_obstruction_removal`),
`AlephCore.ExecutableObstructionSearch`, and
`FutureFaithfulCompression` (future faithfulness for partial
tables).

### When has an obstruction actually been removed?

An obstruction `O(p, d)` is removed only by a repair of the report
(or of the carrier, under declared transport) that preserves the
demand `d`: the TR-017 separation, owned by ANA-000-ALEPH
(`TwoRulesConsolidation.tr017_*`,
`demand_change_keeps_original_obstruction`; Bool instance
`AlephCore.RepairMinimality.demand_change_ne_obstruction_removal`).
Consequences for this paper's existing machinery:

- **Typed residuals.** A residual produced under a changed demand,
  evaluator, carrier, legal-operation set, acceptance criterion,
  coverage or evidence version is a residual *of the new terms*.
  It does not close the old obligation.
- **Demand preservation** is a hypothesis to be checked, not a
  default: descent is `ker(p) subset ker(d)` on the declared terms
  (TRC-A01).
- **Representation transport.** A certificate belongs to its
  original terms. Transport to different terms needs its own
  descent/transport evidence (cf. MUR descent squares); silent
  transfer is the STALE-CERTIFICATE failure mode (crosswalk in
  ANA-000 `operads_and_antibodies.md`).
- **Repair costs.** The abstract faithful repair `(p, d)` exists
  independently of the cost of acquiring the missing distinction;
  neither existence nor a changed-demand success is a cost receipt
  for the original repair.
- **Refusal and unresolved obligations.** Refusal and U status are
  host dispositions (TRC-N02): they keep an obligation open and
  honestly labelled; they neither discharge it nor negate the
  existence of a repair.
- **Evidence vs authority.** Nothing here changes
  `AuthorityEffect: None`. A checked finite example is evidence
  about its finite table, not authority over a universal claim.
