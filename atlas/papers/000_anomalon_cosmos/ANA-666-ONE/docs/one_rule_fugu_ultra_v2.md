# Verdict

The strongest absolute claim is false.

An obstruction does not, in general, determine a unique minimum repair. It may determine:

- no repair;
- several incomparable repairs;
- a torsor or moduli space of repairs with no canonical point;
- or, in favorable cases, a universal repair.

The strongest nonvacuous rule is therefore relative:

\[
\boxed{\text{Construct the universal admissible repair, if it exists; otherwise stop or branch.}}
\]

“Admissible,” “preserved,” and the direction of comparison must be specified independently of the desired result. This rule unifies many free extensions, quotients, reflections, completions, lifts, and observational minimizations. It does not generate its own admissibility conditions.

---

# 1. The single candidate rule

Let

\[
U:\mathcal A\to\mathcal C
\]

be a functor. Interpret:

- \(\mathcal C\): current presentations and permitted comparisons;
- \(\mathcal A\): presentations satisfying the new commitments;
- \(U\): forgetting the new structure.

For \(X\in\mathcal C\), define its repair category

\[
\operatorname{Rep}_U(X)=(X\downarrow U).
\]

An object is a pair

\[
(A,\eta),\qquad \eta:X\to U(A).
\]

A morphism

\[
(A,\eta)\longrightarrow(B,\theta)
\]

is a map \(h:A\to B\) satisfying

\[
U(h)\circ\eta=\theta.
\]

Restrictions such as “\(\eta\) must be injective,” “these reports must factor,” or “these operations must be preserved” can be imposed by taking an independently specified subcategory.

## Universal admissible repair

A repair is universal when \(\operatorname{Rep}_U(X)\) has an initial object

\[
(LX,\eta_X).
\]

Thus, for every admissible repair \(f:X\to U(A)\), there is a unique map

\[
\bar f:LX\to A
\]

such that

\[
U(\bar f)\eta_X=f.
\]

There are exactly three relevant outcomes:

1. **An initial object exists.**  
   The repair is canonical up to unique isomorphism.

2. **The repair category is empty.**  
   The commitments are jointly inconsistent.

3. **It is nonempty but has no initial object.**  
   Repairs exist, but no canonical least repair is determined. Construction must branch, preserve the family of possibilities, or stop.

For erasure, form the category of safe quotients \(q:X\twoheadrightarrow Y\), with arrows \(h:Y\to Z\) satisfying \(q_Z=hq_Y\). Its terminal object, when it exists, is the maximally forgotten presentation. Equivalently, take an initial object in the opposite comparison category.

Thus initiality can serve as the single formal rule only after a comparison direction has been supplied. Contravariant duality prevents that direction from being derived from comparison alone.

Initiality replaces a scalar cost function, but it does not eliminate preference: the morphisms encode what “no more structure than” means.

---

# 2. Minimum commitments

The rule requires at least:

1. A metatheory with judgments, identity, equality, and composition.
2. A category, type theory, sketch, or similar doctrine of presentations.
3. A current presentation \(X\).
4. A direction of comparison.
5. An independently specified class of admissible repairs.
6. The observations, operations, or consequences that must be preserved.
7. A domain over which the universal property quantifies.
8. Existence of the required universal object.

It does not require natural-number iteration, a scalar objective, or a universal carrier merely to be stated.

To make the rule effective, one additionally needs some combination of:

- effective syntax;
- decidable or semidecidable obstruction certificates;
- computable quotients, colimits, and completions;
- smallness or accessibility assumptions;
- choice or specified witnesses;
- possibly transfinite iteration.

Those are additional commitments, not consequences of the rule.

---

# 3. Strongest general theorems

## 3.1 Universal repair is exactly an adjunction

**Theorem.** Suppose a universal repair \((LX,\eta_X)\) is specified for every \(X\in\mathcal C\). Then these objects extend uniquely to a functor

\[
L:\mathcal C\to\mathcal A
\]

and

\[
L\dashv U.
\]

Conversely, the unit of any adjunction \(L\dashv U\) supplies these initial objects.

### Proof

For \(f:X\to Y\), define \(Lf\) as the unique map satisfying

\[
U(Lf)\eta_X=\eta_Yf.
\]

Identity and composition follow from uniqueness. Initiality gives natural bijections

\[
\operatorname{Hom}_{\mathcal A}(LX,A)
\cong
\operatorname{Hom}_{\mathcal C}(X,U(A)).
\]

Conversely, the unit \(\eta_X:X\to ULX\) of an adjunction has precisely this universal property. ∎

Therefore “lift” and “forget” are often related by

\[
L\dashv U.
\]

They are generally not inverses:

- \(X\to ULX\) need not be injective;
- \(LUA\to A\) need not be an isomorphism;
- \(U\) may have no left adjoint;
- \(U\) may instead also have a right adjoint \(U\dashv R\).

For diagrams, restriction along \(i:J\to K\),

\[
i^*:[K,\mathcal C]\to[J,\mathcal C],
\]

forgets part of a diagram. When the relevant limits and colimits exist,

\[
\operatorname{Lan}_i\dashv i^*\dashv\operatorname{Ran}_i.
\]

Left and right Kan extension are universal lifts of forgotten diagrammatic data. Their existence and the choice between them are not automatic.

---

## 3.2 General descent theorem

Let \(F:X\to R\) be an effective epimorphism in a category with kernel pairs. Let

\[
K \mathrel{\substack{\xrightarrow{p_1}\\[-2mm]\xrightarrow[p_2]{}}} X
\]

be its kernel pair.

**Theorem.** A unique \(\widehat T:R\to R\) satisfying

\[
\widehat T F=FT
\]

exists exactly when

\[
FTp_1=FTp_2.
\]

### Proof

Necessity follows from \(Fp_1=Fp_2\). For sufficiency, \(F\) is the coequalizer of its kernel pair, so \(FT\) factors uniquely through \(F\). ∎

In `Set`, effective epimorphisms are surjections, and the condition becomes

\[
F(a)=F(b)\Longrightarrow F(Ta)=F(Tb).
\]

Thus, for surjective \(F\), this condition is necessary and sufficient for a unique \(\widehat T\).

If \(F\) is not surjective, the condition gives a unique operation on \(F(X)\). Values outside \(F(X)\) are not determined.

Consequently,

\[
F(a)=F(b),\qquad F(Ta)\ne F(Tb)
\]

is a complete obstruction certificate: no descended operation can exist.

If \(F\) is not an effective epimorphism, agreement on its kernel pair need not be sufficient. This identifies one precise point where extra categorical structure enters.

---

## 3.3 Observational completion

Let a monoid \(M\) act on \(X\), and let the protected reports be

\[
F_e:X\to R_e,\qquad e\in E.
\]

Define

\[
x\approx y
\iff
\forall e\in E,\ \forall m\in M,\quad
F_e(m\cdot x)=F_e(m\cdot y).
\]

Equivalently, define the behavior map

\[
\beta:X\longrightarrow\prod_{e\in E}R_e^M,
\qquad
\beta(x)(e,m)=F_e(m\cdot x).
\]

Then

\[
x\approx y\iff\beta(x)=\beta(y).
\]

### Theorem: largest stable observational equivalence

The relation \(\approx\) is:

1. an equivalence relation;
2. invariant under the \(M\)-action;
3. contained in every protected report kernel;
4. the largest \(M\)-invariant equivalence relation contained in
   \[
   \bigcap_e\ker F_e.
   \]

### Proof

It is an equivalence relation because it is the kernel of \(\beta\).

If \(x\approx y\), then for all \(m,n,e\),

\[
F_e(m\cdot(n\cdot x))
=
F_e((mn)\cdot x)
=
F_e((mn)\cdot y)
=
F_e(m\cdot(n\cdot y)),
\]

so \(n\cdot x\approx n\cdot y\).

Now suppose \(K\) is \(M\)-invariant and \(K\subseteq\ker F_e\) for every \(e\). If \(xKy\), then \(m\cdot x\;K\;m\cdot y\), and hence

\[
F_e(m\cdot x)=F_e(m\cdot y).
\]

Therefore \(K\subseteq\approx\). ∎

The quotient

\[
Q=X/{\approx}
\]

has canonical operations and reports

\[
m\cdot[x]=[m\cdot x],
\qquad
\bar F_e([x])=F_e(x).
\]

It is the coarsest refinement of the original report equivalence that supports all admitted future operations.

### Universal property

Let \(q:X\twoheadrightarrow Y\) be any surjective equivariant realization, with reports \(G_e:Y\to R_e\) satisfying

\[
F_e=G_eq.
\]

If \(q(x)=q(y)\), then for every \(m,e\),

\[
F_e(m\cdot x)
=G_e(m\cdot q(x))
=G_e(m\cdot q(y))
=F_e(m\cdot y).
\]

Hence \(x\approx y\). There is therefore a unique equivariant report-preserving map

\[
k:Y\to Q,\qquad k(q(x))=[x],
\]

such that

\[
kq=\pi:X\to Q.
\]

Thus \(Q\) is terminal among stable quotient realizations. It contains exactly the distinctions forced by protected future observations.

### Forced distinction

If

\[
F_e(m\cdot x)\ne F_e(m\cdot y)
\]

for some \(e,m\), then every admissible realization must distinguish \(x\) from \(y\).

This result requires neither finite \(X\) nor a finite transformation monoid. It is the general mechanism behind Myhill–Nerode minimization and behavioral equivalence.

---

## 3.4 Exact criterion for safe forgetting

Let

\[
q:X\twoheadrightarrow Y
\]

be a proposed erasure, and let \(p_i:X\to P_i\) be protected reports.

**Theorem.** The report \(p_i\) survives exactly when it factors through \(q\):

\[
p_i=\bar p_iq.
\]

In `Set`, this is equivalent to

\[
\ker q\subseteq\ker p_i.
\]

Therefore the maximal safe erasure is the quotient by

\[
\bigcap_i\ker p_i.
\]

If operations must also survive, all transformed reports \(p_i\circ m\) must be protected. Their common kernel is precisely the observational relation above.

So, in this setting:

\[
\boxed{\text{Forget exactly the distinctions invisible to every protected future context.}}
\]

---

## 3.5 Symmetry obstruction

Suppose a group \(G\) acts on a set of repairs. Any canonical selection invariant under the admitted symmetries must be a fixed point.

Therefore,

\[
\text{no fixed repair}\quad\Longrightarrow\quad
\text{no symmetry-preserving canonical repair}.
\]

For example, no rule can choose an element of every nonempty set naturally under bijections. Applied to \(\{0,1\}\), invariance under the transposition would require the chosen element to be fixed, but neither is.

Categorically, the corresponding output may be a torsor, groupoid, or moduli object rather than a selected point.

---

# 4. Do all the obstructions reduce to one mechanism?

They share the language of failed factorization, lifting, or realization.

Given a square

\[
\begin{array}{ccc}
A & \xrightarrow{u} & E\\
\downarrow i && \downarrow p\\
B & \xrightarrow{v} & Y,
\end{array}
\]

a lift is \(d:B\to E\) satisfying

\[
di=u,\qquad pd=v.
\]

The listed phenomena can be organized as follows:

| Phenomenon | Mathematical form |
|---|---|
| Collision | A map fails to factor through a quotient. |
| Missing image | A function fails a lifting problem against \(\varnothing\to1\). |
| Composition | A filler exists after forgetting structure but not in the structured category. |
| Selection | Fillers exist, but no equivariant filler exists. |
| Joint preservation | The joint repair category is empty. |
| Erasure | A protected map no longer factors through the quotient. |
| Descent/gluing | Local fillers exist but are incompatible on overlaps. |
| Diagonalization | The claimed completed representation generates an element outside itself. |

This is a common formal vocabulary, not one existence theorem.

A weak factorization system can guarantee factorizations and characterize them through lifting, but the factorization system itself is supplied structure. The small-object argument additionally requires:

- chosen generating maps;
- cocompleteness;
- smallness assumptions;
- often transfinite composition.

Its factorization need not be minimal or reflective. Algebraic variants add chosen fillers as explicit data.

---

# 5. Counterexamples to stronger claims

## 5.1 Smallest categorical obstruction

Let \(\mathcal R\) have one object \(r\) and two endomorphisms \(1,e\), with \(e^2=e\). Its only object is not initial because there are two maps \(r\to r\).

Thus a nonempty repair category with only one candidate object can still lack a universal repair because comparison is not unique.

A discrete category with two objects gives the other elementary failure: two incomparable repairs and no initial object.

---

## 5.2 First meaningful failure: adding an unspecified witness

Let

\[
U:\mathbf{Set}_{\ne\varnothing}\hookrightarrow\mathbf{Set}
\]

be the inclusion of nonempty sets.

If \(U\) had a left adjoint, the free nonempty set over \(\varnothing\) would be initial in \(\mathbf{Set}_{\ne\varnothing}\).

No such object exists. If \(I\) were initial, choose \(i\in I\). There would be two distinct constant functions

\[
I\to\{0,1\},
\]

contradicting uniqueness.

Therefore:

\[
\boxed{\text{The requirement “some witness exists” does not determine a free witness.}}
\]

If one instead uses pointed sets, the construction

\[
X\longmapsto X+1
\]

is free. But this succeeds by adding a **chosen** witness. Designation is a new commitment.

This is where the strongest theory first fails: before arithmetic, topology, or physics.

---

## 5.3 Incomparable minimum repairs

Order the nonempty subsets of \(\{a,b\}\) by inclusion. Both

\[
\{a\},\qquad\{b\}
\]

are minimal repairs, but neither is least.

“Choose a minimal repair” therefore does not define a canonical operation.

---

## 5.4 A set-theoretic lift may fail algebraically

The quotient

\[
\mathbb Z\to\mathbb Z/2\mathbb Z
\]

has set-theoretic sections. It has no group-homomorphic section.

A homomorphism \(\mathbb Z/2\mathbb Z\to\mathbb Z\) would have to send the nonzero element to an element of order two, but \(\mathbb Z\) has no such nonzero element.

Thus “a lift exists” has no definite meaning until the allowed morphisms are fixed.

---

## 5.5 Separate commitments need not coexist

Let the candidate set be \(\{0,1\}\), with constraints

\[
A_0=\{0\},\qquad A_1=\{1\}.
\]

Each is separately satisfiable, but

\[
A_0\cap A_1=\varnothing.
\]

There is no general local-to-global principle for commitments.

When the joint repair category is empty, mathematics can expose inconsistency. It cannot determine which commitment should be abandoned unless priorities are supplied.

---

## 5.6 Local lifts need not glue

Consider

\[
p:\mathbb R\to S^1,\qquad p(t)=e^{it}.
\]

The identity of \(S^1\) has local continuous lifts on arcs. It has no global lift \(s:S^1\to\mathbb R\). Otherwise

\[
p_*\circ s_*=\operatorname{id}_{\mathbb Z}
\]

on fundamental groups, while \(\pi_1(\mathbb R)=0\), making the left side zero.

Likewise, the Hopf fibration has local sections but no global section, with the obstruction detected by a nonzero Chern class.

Even when a cohomological obstruction vanishes, the set of trivializations may be a torsor rather than a canonically pointed set. The obstruction can determine existence without determining a solution.

---

## 5.7 Contravariant duality

Passing to opposite categories exchanges:

- initial and terminal objects;
- products and coproducts;
- free and cofree objects;
- left and right Kan extensions.

Comparison alone cannot select a direction. A polarity—extension versus erasure, input versus output, covariant versus contravariant—must be admitted.

---

## 5.8 Construction histories need not commute

On subsets of \(\{a,b,c\}\), define

\[
C(S)=
\begin{cases}
S\cup\{b\},&a\in S,\\
S,&a\notin S,
\end{cases}
\]

and

\[
D(S)=
\begin{cases}
S\cup\{c\},&b\in S,\\
S,&b\notin S.
\end{cases}
\]

Both are monotone, inflationary, and idempotent. But

\[
C(D(\{a\}))=\{a,b\},
\]

while

\[
D(C(\{a\}))=\{a,b,c\}.
\]

Sequential repairs can depend on history. Order independence requires a commutation theorem or a jointly generated closure.

---

## 5.9 Analytic structure is not forced by algebraic structure

Let \(c_{00}\) be the vector space of finitely supported real sequences. It supports both

\[
\|x\|_1=\sum_n|x_n|
\]

and

\[
\|x\|_2=
\left(\sum_n|x_n|^2\right)^{1/2}.
\]

Their completions are \(\ell^1\) and \(\ell^2\), with different analytic properties.

The algebraic vector space does not determine its norm, topology, measure, or completion. Completion is universal only after a uniformity or norm has been supplied.

---

## 5.10 Diagonalization

For any proposed enumeration

\[
e:X\to 2^X,
\]

define

\[
d(x)=1-e(x)(x).
\]

Then \(d\) is not in the image of \(e\). No set enumerates all of its own predicates.

Evaluation, negation, and self-reference are supplied commitments. Once supplied, however, they prohibit a same-level completed self-representation. A repair requires stratified universes, partial truth predicates, or indefinite extension. The same diagonal can then recur at the new level.

---

## 5.11 Undecidability

In sufficiently expressive effective formalisms:

- theoremhood is not generally decidable;
- program equivalence is undecidable;
- no algorithm detects every semantic obstruction;
- a sound effective arithmetic theory cannot decide every arithmetical truth.

Therefore no autonomous system for arbitrary Lean mathematics can be simultaneously total, sound, complete, and terminating. It must be partial, heuristic, interactive, or restricted to decidable fragments.

---

## 5.12 Limits of finite generation

A countable formal language has only countably many finite descriptions, while there are continuum many isomorphism types of countable graphs.

A finite theory can define a large class, including uncountably many structures. It cannot individually and canonically specify every member of that class. An effective construction can only output computably presentable structures.

---

# 6. Repairs that preserve explanatory power

The theory can be repaired without becoming tautological.

## 6.1 Algebraicize existential data

Replace “a filler exists” with “a chosen filler is part of the structure.” This often restores free constructions.

This must be recorded as an additional commitment; existence and designation are different.

## 6.2 Retain branches or moduli

If no initial repair exists, preserve a weakly initial family, groupoid, torsor, stack, or moduli space rather than selecting arbitrarily.

The ambiguity itself may be the correct mathematical output.

## 6.3 Solve commitments jointly

Construct the category satisfying all commitments before repairing. Do not assume separately defined reflectors commute.

## 6.4 Make revision priorities explicit

When commitments conflict, an inconsistent core can be produced. Choosing which commitment to remove requires an extra priority, cost, probability, authority, or empirical criterion.

## 6.5 Record obstruction certificates

Useful certificates include:

- collision pairs;
- failed lifting squares;
- nonzero cohomology classes;
- automorphism/fixed-point obstructions;
- proofs that a repair category is empty;
- proofs that it lacks an initial object;
- undecidability reductions.

## 6.6 Stratify self-reference

Use levels of syntax, semantics, universes, or truth predicates instead of demanding a completed self-containing presentation.

## 6.7 Require independent admissibility

A supplementary operation is explanatory only if it is specified uniformly, is invariant under isomorphism, and predicts cases not used to define it.

Adding exactly the operation needed to obtain a desired answer reproduces the trivial encoding

\[
x\mapsto(x,f(x))
\]

and has no explanatory power.

---

# 7. What can and cannot be generated

Universal constructions explain why a structure is necessary **for a supplied task**. They do not explain why that task was admitted.

| Structure | Conditional universal account | Independently supplied |
|---|---|---|
| Distinction/sameness | Kernels of protected observations; behavioral equivalence | Which observations and contexts count |
| Counting | Natural-numbers object; initial \(1+(-)\)-algebra | The categorical doctrine and existence of that algebra |
| Composition | Free category on a graph | The graph and category axioms |
| Identity/inversion | Unit completion, localization, group completion | Which operations or arrows require identities/inverses |
| Algebra | Free model of a signature and equations | The signature and equations |
| Symmetry | Automorphism group or group object | Which transformations are admitted |
| Topology | Initial/final topology generated by probes | The probes and continuity requirement |
| Geometry | Metric completion, spectrum, incidence reconstruction | Metric, algebra, locality, or incidence data |
| Probability | Distribution/valuation monad; convex completion | Scalars, events, normalization, additivity |
| Complex numbers | \(\mathbb R[x]/(x^2+1)\) with its designated root | The real field and the root requirement |
| Hilbert space | Completion of an inner-product space | Scalars, involution, positivity, inner product |

For example, finite sets have products and coproducts but no natural-numbers object. An initial algebra for \(1+(-)\) would, by Lambek’s lemma, require a finite set \(N\) with

\[
1+N\cong N,
\]

which is impossible.

Similarly, dagger compact structure does not uniquely determine complex Hilbert spaces. `Rel`, finite-dimensional real Hilbert spaces, and complex Hilbert spaces satisfy substantial common categorical axioms while representing different theories.

There is therefore no theorem of the form

\[
\text{distinction}
\Longrightarrow
\text{arithmetic}
\Longrightarrow
\text{topology}
\Longrightarrow
\text{complex Hilbert space}
\]

without substantial intermediate commitments and uniqueness results.

What the rule cannot generate from itself includes:

- the comparison direction;
- the admissible observations;
- the lawful operations;
- the protected commitments;
- symmetry-breaking data;
- priorities among incompatible objectives;
- existence axioms for universal constructions.

---

# 8. Consequences for physics

The rule provides useful conditional accounts of structures already used in physics:

- relational observations as protected reports;
- coarse-graining as quotienting;
- gauge choices as local lifts;
- contextuality as failure of a global section;
- curvature as obstruction to path-independent transport;
- holonomy as retained obstruction data;
- renormalization as iterated coarse-graining and reparameterization;
- information-theoretic no-go theorems as consequences of a chosen process structure.

It does not uniquely generate physical reality.

## Specific limitations

- A process order gives precedence, not quantitative duration. Duration requires clocks or an additive comparison into a temporal quantity.
- Operational probes may generate topology or geometry, but the probes and locality laws must be supplied.
- Noether’s theorem requires differentiable dynamics, an action principle, and a symmetry of that action.
- A monoidal category does not determine whether composition is classical, stochastic, relational, or quantum.
- Dagger compactness does not uniquely select complex Hilbert space.
- Contextuality requires a measurement scenario and empirical compatibility data.
- Gleason-type probability theorems require event structure, additivity, dimension, and noncontextuality assumptions.
- Curvature and holonomy require a bundle or transport law.
- Renormalization requires scale and a specified coarse-graining transformation.
- Consistency or topology may quantize some charges, but most coupling constants remain parameters in a moduli space.

One must distinguish:

1. **Mathematical representation:** a physical theory has a mathematical model.
2. **Structural derivation:** some mathematical features follow from stated assumptions.
3. **Physical prediction:** the model assigns outcomes not inserted as assumptions.
4. **Empirical law:** observations support those predictions.

Universal obstruction repair contributes primarily to the first two.

The missing bridge consists of:

- an operational identification with preparations, interventions, and outcomes;
- a state and dynamics;
- a probability rule;
- calibration and boundary/initial conditions;
- empirical evidence selecting one coherent model over alternatives.

Thus this is not, by itself, a theory of everything.

---

# 9. The self-developing representation

Let \(P\) be a poset of representations, ordered by preservation of protected capability, and let

\[
C:P\to P
\]

be a repair operator.

## Conditional convergence theorems

- If \(C\) is inflationary and idempotent, one repair step stabilizes.
- If \(C\) is monotone and inflationary and \(P\) satisfies the ascending-chain condition, finite iteration stabilizes.
- If \(P\) is a complete set-sized lattice, transfinite iteration
  \[
  x_0=x,\qquad
  x_{\alpha+1}=C(x_\alpha),\qquad
  x_\lambda=\bigvee_{\beta<\lambda}x_\beta
  \]
  eventually stabilizes and yields the least fixed point above \(x\).
- If \(C\) is Scott-continuous and the relevant \(\omega\)-joins exist, the \(\omega\)-chain suffices.
- If repairs are multivalued, the process branches.
- If the repair category is empty, it fails.
- If repair is nonmonotone, cycles are possible.
- If different repair operators do not commute, the result is history-dependent.
- If each new representation creates new diagonal obligations, the process may continue indefinitely.

Complete lattices, joins, ordinals, and continuity are additional commitments. They are not consequences of the obstruction rule.

For a Lean corpus, one possible ideal relation is

\[
x\approx y
\iff
\text{every protected well-typed context observes }x,y\text{ identically}.
\]

Exact contextual equivalence is generally undecidable. An implementation must therefore use a declared finite, semidecidable, or approximate family of contexts.

## Rigorous evidence for abstraction discovery

Evidence should include:

1. Machine-checked obstruction certificates.
2. Machine-checked proofs that a refinement resolves them.
3. A universal or minimality theorem relative to a declared comparison category.
4. Type- and proof-preserving translations between the original corpus and the new representation.
5. Conservative interpretation or successful proof replay.
6. Prediction of held-out representation failures before their repair is supplied.
7. Ablations showing that deleting the discovered distinction breaks the predicted capability.
8. Explicit handling of order dependence and branching.
9. An explicit complexity measure if “smaller” is claimed.

“Smaller” may mean fewer primitives, shorter descriptions, lower proof complexity, or lower consistency strength. These are different objectives. Without choosing one, “a substantially smaller foundation” has no mathematical content.

---

# 10. Compact Lean implementation

I do not have a Lean compiler available in this environment, so the following is not claimed as compilation-verified. It is written for Lean 4 using only `Init`, with no `sorry`, `admit`, or added axioms.

It formalizes:

- descent and the collision obstruction;
- sufficiency given an explicit section;
- finite generated behavior;
- the largest stable observational relation;
- the behavioral quotient and induced operations.

```lean
import Init

namespace Aleph

universe u v w

/-- `T` preserves the observational kernel of `F`. -/
def Stable {X : Type u} {R : Type v}
    (F : X → R) (T : X → X) : Prop :=
  ∀ ⦃a b : X⦄, F a = F b → F (T a) = F (T b)

/-- A total operation on reports through which `T` descends. -/
def Descends {X : Type u} {R : Type v}
    (F : X → R) (T : X → X) : Prop :=
  ∃ t : R → R, ∀ x : X, t (F x) = F (T x)

theorem descends_stable {X : Type u} {R : Type v}
    (F : X → R) (T : X → X) :
    Descends F T → Stable F T := by
  intro h
  cases h with
  | intro t ht =>
      intro a b hab
      calc
        F (T a) = t (F a) := (ht a).symm
        _ = t (F b) := congrArg t hab
        _ = F (T b) := ht b

theorem collision_no_descend {X : Type u} {R : Type v}
    (F : X → R) (T : X → X) {a b : X}
    (same : F a = F b)
    (different : F (T a) ≠ F (T b)) :
    ¬ Descends F T := by
  intro h
  exact different (descends_stable F T h same)

/-- Construct a descended operation from a chosen section. -/
def descendBySection {X : Type u} {R : Type v}
    (F : X → R) (T : X → X) (s : R → X) : R → R :=
  fun r => F (T (s r))

theorem descendBySection_spec {X : Type u} {R : Type v}
    (F : X → R) (T : X → X) (s : R → X)
    (section : ∀ r : R, F (s r) = r)
    (stable : Stable F T) :
    ∀ x : X, descendBySection F T s (F x) = F (T x) := by
  intro x
  change F (T (s (F x))) = F (T x)
  exact stable (section (F x))

theorem stable_descends_of_section {X : Type u} {R : Type v}
    (F : X → R) (T : X → X) (s : R → X)
    (section : ∀ r : R, F (s r) = r)
    (stable : Stable F T) :
    Descends F T := by
  exact ⟨descendBySection F T s,
    descendBySection_spec F T s section stable⟩

/-- Execute a finite word of admitted operations. -/
def run {Op : Type w} {X : Type u}
    (step : Op → X → X) : List Op → X → X
  | [], x => x
  | o :: os, x => run step os (step o x)

/-- Equality under every generated future operation. -/
def BehEq {Op : Type w} {X : Type u} {R : Type v}
    (step : Op → X → X) (F : X → R)
    (a b : X) : Prop :=
  ∀ os : List Op, F (run step os a) = F (run step os b)

theorem beh_refl {Op : Type w} {X : Type u} {R : Type v}
    (step : Op → X → X) (F : X → R) (a : X) :
    BehEq step F a a := by
  intro os
  rfl

theorem beh_symm {Op : Type w} {X : Type u} {R : Type v}
    (step : Op → X → X) (F : X → R) {a b : X}
    (h : BehEq step F a b) :
    BehEq step F b a := by
  intro os
  exact (h os).symm

theorem beh_trans {Op : Type w} {X : Type u} {R : Type v}
    (step : Op → X → X) (F : X → R) {a b c : X}
    (h₁ : BehEq step F a b)
    (h₂ : BehEq step F b c) :
    BehEq step F a c := by
  intro os
  exact (h₁ os).trans (h₂ os)

theorem beh_report {Op : Type w} {X : Type u} {R : Type v}
    (step : Op → X → X) (F : X → R) {a b : X}
    (h : BehEq step F a b) :
    F a = F b := by
  exact h []

theorem beh_step {Op : Type w} {X : Type u} {R : Type v}
    (step : Op → X → X) (F : X → R)
    (o : Op) {a b : X}
    (h : BehEq step F a b) :
    BehEq step F (step o a) (step o b) := by
  intro os
  exact h (o :: os)

/--
Every relation preserved by the admitted operations and invisible
to the report is contained in behavioral equality.
-/
theorem beh_largest {Op : Type w} {X : Type u} {R : Type v}
    (step : Op → X → X) (F : X → R)
    (Rel : X → X → Prop)
    (invisible : ∀ ⦃a b : X⦄, Rel a b → F a = F b)
    (closed :
      ∀ (o : Op) ⦃a b : X⦄,
        Rel a b → Rel (step o a) (step o b))
    {a b : X} (hab : Rel a b) :
    BehEq step F a b := by
  intro os
  induction os generalizing a b with
  | nil =>
      exact invisible hab
  | cons o os ih =>
      exact ih
        (a := step o a)
        (b := step o b)
        (closed o hab)

def behSetoid {Op : Type w} {X : Type u} {R : Type v}
    (step : Op → X → X) (F : X → R) : Setoid X where
  r := BehEq step F
  iseqv := {
    refl := fun a => beh_refl step F a
    symm := fun h => beh_symm step F h
    trans := fun h₁ h₂ => beh_trans step F h₁ h₂
  }

def BehaviorQ {Op : Type w} {X : Type u} {R : Type v}
    (step : Op → X → X) (F : X → R) :=
  Quotient (behSetoid step F)

/-- Every admitted operation acts on the behavioral quotient. -/
def liftStep {Op : Type w} {X : Type u} {R : Type v}
    (step : Op → X → X) (F : X → R) (o : Op) :
    BehaviorQ step F → BehaviorQ step F :=
  Quotient.map (step o) (by
    intro a b h
    exact beh_step step F o h)

/-- The original report factors through the behavioral quotient. -/
def observe {Op : Type w} {X : Type u} {R : Type v}
    (step : Op → X → X) (F : X → R) :
    BehaviorQ step F → R :=
  Quotient.lift F (by
    intro a b h
    exact beh_report step F h)

end Aleph
```

# Final answer

There is one strong **relative** rule:

\[
\boxed{\text{Take the universal admissible comparison, if one exists.}}
\]

It explains, relative to declared observations, operations, and comparisons:

- which distinctions are forced;
- which erasures are safe;
- when a free extension or reflection is canonical;
- when lift and forget form an adjunction;
- when commitments are inconsistent;
- and when construction must refuse to choose.

There is no corresponding absolute rule that generates its own commitments.

The first decisive failure is the demand for an unspecified witness. Nonempty sets have no free object over the empty set. More generally, an obstruction determines its extension exactly when its repair category has an initial object. Otherwise it determines only a constraint, branch family, torsor, moduli space, or inconsistency certificate.

What has not been admitted is precisely what the rule cannot manufacture:

- which observations matter;
- which operations are lawful;
- which comparisons define minimality;
- which direction is intended;
- which commitments have priority;
- how symmetry is broken;
- and, for physics, which coherent mathematical model is empirically realized.

“Lift. Forget.” is therefore a powerful calculus of relative necessity and obstruction. It is not, by itself, one generative law for mathematics or the universe.

