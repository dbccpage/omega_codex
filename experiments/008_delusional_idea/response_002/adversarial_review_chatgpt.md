# Adversarial Review of Fugu Max 2
## Failure extraction and mathematical antibody specification

**Overall verdict: REJECT as a foundational reconstruction. RETAIN selected mathematical witnesses.**

Fugu has produced a reasonably cautious account of underdetermination, but it has not solved the assigned problem. More importantly, several of its counterexamples do not refute the propositions they purport to refute.

Its central methodological failure is that it repeatedly substitutes a weaker mathematical question for a stronger physical question, solves the weaker question, and treats that result as a limitation on the stronger research program.

This is precisely the behavior that an antibody system should detect.

I reviewed all seven supplied files, including the three versions of the research note, both Lean files, the Python checker and the main-result summary. I independently executed the finite Python checks.

---

# 1. Executive adjudication

| Research objective | Result | Verdict |
|---|---|---|
| New foundational mathematics | Elementary fiber factorization | FAILED |
| Containerless construction | Partial operational ledger | NOT ESTABLISHED |
| Elimination of a common carrier | Central theorem assumes a common carrier | FAILED |
| Derivation of special relativity | Imports standard SR | FAILED |
| Derivation of general relativity | Imports classical metric and GR | FAILED |
| Derivation of quantum mechanics | Imports amplitudes, operators and Born rule | FAILED |
| Explanation of Bell correlations | Correct PR-box counterexample | PARTIAL |
| Relativistic–quantum overlap | Standard conditional trace formula | PARTIAL |
| Dynamical gravitational overlap | No construction | FAILED |
| Minimal experimental architecture | Informal lower bounds | UNPROVED |
| Twelve alternative foundations | Descriptions rather than constructions | FAILED |
| Hundredfold computational improvement | Deliberately weak baseline | FAILED |
| Formal verification | Two elementary, uncompiled Lean theorems | INCOMPLETE |
| Adversarial countermodels | Mixed validity and relevance | PARTIAL |
| Novel predictive result | None | FAILED |

Fugu acknowledges many of these limitations in its main-result summary. That is good epistemic practice, but acknowledging a failure does not satisfy the original research requirement. 

---

# 2. The standard for every mathematical attack

Before reviewing individual failures, establish what constitutes a legitimate counterexample.

Suppose a proposed theorem is:

\[
P_1\land P_2\land\cdots\land P_n\implies C.
\]

A legitimate counterexample must exhibit a model \(M\) such that:

\[
\boxed{
M\models P_1\land\cdots\land P_n\land\neg C
}
\]

If the counterexample violates even one premise, it does not refute the theorem.

It may establish that a premise is necessary, that a different theorem is false, or that the theorem has limited applicability. Those are distinct results.

## 2.1 Attack classification

| Attack class | Required result |
|---|---|
| **REFUTATION** | All premises hold; conclusion fails. |
| **INDEPENDENCE** | Remaining premises hold; targeted premise fails. |
| **UNDERDETERMINATION** | Two admissible models satisfy the same demands but disagree on the target. |
| **NON-NECESSITY** | A successful admissible construction omits the allegedly necessary structure. |
| **NON-SUFFICIENCY** | The proposed structure exists but does not deliver the claimed result. |
| **CIRCULARITY** | The conclusion is already encoded in the premises or construction. |
| **EQUIVALENCE** | The proposed novelty is equivalent to an existing construction. |
| **SCOPE FAILURE** | The result concerns a weaker or different proposition. |
| **TYPE FAILURE** | The mathematical objects being compared are not of compatible types. |
| **RESOURCE FAILURE** | The claimed improvement fails under equivalent computational obligations. |
| **PHYSICAL FAILURE** | The mathematical model does not reproduce the required operational prediction. |
| **VERIFICATION FAILURE** | The evidence does not establish the claimed verification status. |

Fugu repeatedly conflates the first five categories.

---

# 3. Attack on the central theorem

Fugu's central result is:

\[
q=\bar q\circ p
\quad\Longleftrightarrow\quad
p(x)=p(x')\Rightarrow q(x)=q(x').
\]

It describes this as a limit on what records determine. 

## F001 — Missing inhabitation condition

**Severity: Mathematical error in the headline theorem.**

Let

\[
X=\varnothing,\qquad R=\{0\},\qquad Y=\varnothing.
\]

The functions

\[
p:X\to R,\qquad q:X\to Y
\]

both exist.

Fiber constancy holds vacuously:

\[
\forall x,x'\in X,\quad
p(x)=p(x')\Rightarrow q(x)=q(x').
\]

But no function

\[
\bar q:R\to Y
\]

exists.

Therefore, the advertised equivalence is false as an unrestricted theorem.

Fugu correctly introduces an inhabitation qualification in the detailed discussion, but omits it from the main-result equation and final compressed result.

**Antibody AB-001 — Empty-type attack**

Every universally quantified construction must be tested against:

\[
\varnothing,\quad \mathbf 1,\quad \mathbf 2.
\]

Check existence, uniqueness, vacuity, surjectivity and inhabited codomains.

---

## F002 — Incorrect uniqueness qualification

Fugu says that uniqueness on all reports requires surjectivity.

Surjectivity is sufficient, but it is not necessary in general.

Take

\[
X=\{0\},\qquad R=\{0,1\},\qquad Y=\{*\}.
\]

Let \(p(0)=0\).

The map \(p\) is not surjective, but exactly one decoder \(R\to Y\) exists.

**REFUTED:** Surjectivity is necessary for uniqueness in every instance.

The corrected statement is that surjectivity guarantees uniqueness independently of the codomain's additional structure.

**Antibody AB-002 — Necessary versus sufficient**

Every occurrence of *must*, *requires*, *only if* and *necessary* triggers an independent reverse-implication test.

---

## F003 — The common-carrier contradiction

Fugu attacks projection obstruction for presupposing a common domain \(X\).

Its replacement theorem is defined using:

\[
p:X\to R,\qquad q:X\to Y.
\]

It has retained exactly the structure it identified as problematic.

This is not a logical contradiction if \(X\) is merely mathematical metalanguage. But it is a failure to construct the requested alternative.

Fugu has not eliminated the common carrier. It has renamed it a set of possible histories.

**Antibody AB-003 — Structural reintroduction**

If a construction claims to eliminate structure \(S\), inspect every replacement object for:

- Isomorphic copies of \(S\).
- Equivalent universal properties.
- Encoded versions of \(S\).
- Quantification over completed families of \(S\).
- Dependence on an externally supplied \(S\).

Elimination of terminology does not establish elimination of structure.

---

## F004 — The theorem does not produce a prediction

The theorem assumes the continuation function \(q\) already exists.

The physical problem is to determine \(q\).

These are different problems.

Fugu solves:

\[
(p,q)\longmapsto
\text{whether }q\text{ factors through }p.
\]

The research assignment asks for something resembling:

\[
(\text{local receipts},\text{comparison laws})
\longmapsto q.
\]

The former is a verification problem. The latter is a reconstruction problem.

**Antibody AB-004 — Target already supplied**

Inspect whether the desired output appears in the input signature.

A theorem that checks an already supplied answer is not automatically a theorem that discovers the answer.

---

## F005 — Exact prediction is confused with probabilistic prediction

Consider:

\[
X=\{0,1\},\qquad p(x)=0,\qquad q(x)=x.
\]

Fugu correctly establishes that no deterministic decoder recovers \(q(x)\) from \(p(x)\).

Now equip \(X\) with the uniform distribution.

The report nevertheless supports an exact probabilistic prediction:

\[
P(q=0\mid p=0)=P(q=1\mid p=0)=\frac12.
\]

The deterministic factorization obstruction remains, but probabilistic prediction is possible.

This distinction is central to quantum mechanics.

Fugu's theorem does not characterize prediction in general. It characterizes exact deterministic recoverability.

**Antibody AB-005 — Prediction-type preservation**

Distinguish at least:

| Prediction type | Target |
|---|---|
| Deterministic | Individual outcome |
| Probabilistic | Outcome distribution |
| Statistical | Estimated distribution |
| Expectational | Expected observable |
| Interval-valued | Admissible bounds |
| Relational | Correlation or compatibility |
| Counterfactual | Response under an alternative intervention |

A failure in one prediction class must not be generalized to all others.

---

## F006 — Failure to distinguish existence from computation

Fiber constancy may establish the existence of a decoder.

It does not establish that the decoder is:

- Computable.
- Efficiently computable.
- Constructively definable.
- Continuous.
- Measurable.
- Physically implementable.

For example, let \(p=\mathrm{id}_{\mathbb N}\) and let \(q\) be the characteristic function of the halting set.

Fiber constancy holds automatically.

A set-theoretic decoder exists, but no total computable decoder exists.

This is particularly important for Aleph IR.

**Antibody AB-006 — Existence-to-execution barrier**

No transition from mathematical existence to algorithmic implementation without an explicit computational theorem.

---

## F007 — Missing preservation of additional structure

Take the continuous surjection

\[
p:[0,2\pi)\to S^1,\qquad p(t)=e^{it}.
\]

Let

\[
q(t)=t.
\]

The map \(p\) is bijective, so fiber constancy holds.

The unique decoder is the angle function on the circle with a discontinuity at the identified endpoint.

Thus a set-theoretic decoder exists, but a continuous decoder does not.

Fugu's theorem does not address the preservation of topology, dynamics, probability or composition.

**Antibody AB-007 — Category-sensitive factorization**

Every factorization theorem must declare its category:

\[
\mathbf{Set},\quad
\mathbf{Top},\quad
\mathbf{Meas},\quad
\mathbf{Vect},\quad
\mathbf{Grp},\ldots
\]

Existence in one category does not establish existence in another.

---

# 4. Audit of every supplied countermodel

Fugu supplies fifteen principal countermodel classes in Section 5 of the research note. 

The following adjudicates each against its intended target.

| ID | Fugu's counterexample | Verdict | Principal problem |
|---|---|---|---|
| C01 | Constant report, distinct continuations | PASS, restricted | Only deterministic recovery |
| C02 | Swapped identities of unlabeled records | FAIL | May be mere relabeling |
| C03 | Inconsistent three-bit parity cycle | PARTIAL | Overlap compatibility not explicitly constructed |
| C04 | PR box | PASS | Correctly refutes no-signalling sufficiency |
| C05 | Stochastic Hadamard surrogate | PASS, restricted | Only memoryless basis-transition model |
| C06 | Real Hadamard matrix | PASS, restricted | Single experiment only |
| C07 | Quaternionic/GPT alternatives | INCOMPLETE | No actual competing composite model |
| C08 | Unequal proper times in Minkowski space | PASS | Correctly separates aging from curvature |
| C09 | Curvature without Bell measurements | WEAK | Absence of experiment is not absence of contextuality |
| C10 | Bell violation in approximately flat laboratory | WEAK | Approximate flatness is not exact flatness |
| C11 | Polynomial perturbation of clock samples | FAIL against metric claim | Scalar interpolation is not metric reconstruction |
| C12 | Dropping either inconsistent constraint | PARTIAL | Repair ordering not defined |
| C13 | Cartesian product of reports | PASS, restricted | Encoding is not joint physical realization |
| C14 | Global quantum phase | PASS | Valid gauge-equivalence witness |
| C15 | Critical-pair conflict | FAIL | Nonconfluence does not imply no normal forms |
| C16* | PR and QM agree on selected contexts | INCOMPLETE | No explicit matching tables |

\*The final untested-demand example is counted separately here.

## 4.1 C02 — Identity counterexample does not establish distinct physical models

Suppose two records have labels \(A,B\).

Swapping the labels may produce an isomorphic representation of exactly the same relational structure.

Fugu has not exhibited two physically or operationally inequivalent identity assignments.

A stronger witness uses two stages:

\[
L_0=\{r_0,r_1\},\qquad L_1=\{s_0,s_1\}.
\]

Consider two candidate continuation relations:

\[
I_1=\{(r_0,s_0),(r_1,s_1)\},
\]

\[
I_2=\{(r_0,s_1),(r_1,s_0)\}.
\]

If the stage records have fixed distinguishable marks and a subsequent comparison can test which correspondence holds, the two relations generate distinct continuation demands while preserving the original stage reports.

Without those additional marks or demands, the difference may be gauge.

**Antibody AB-008 — Isomorphism rejection**

Two countermodels must be inequivalent under the declared admissible transformations, or disagree on a specified invariant observable.

---

## 4.2 C03 — Local satisfiability is not overlap compatibility

Fugu uses:

\[
A\oplus B=0,
\]

\[
B\oplus C=0,
\]

\[
C\oplus A=1.
\]

XORing the equations gives:

\[
0=1.
\]

That proves global inconsistency.

However, showing that each relation is individually satisfiable does not generally prove that its restrictions agree on overlaps.

In this particular example, the stronger claim can be repaired.

Define:

\[
p_{AB}(00)=p_{AB}(11)=\frac12,
\]

\[
p_{BC}(00)=p_{BC}(11)=\frac12,
\]

\[
p_{CA}(01)=p_{CA}(10)=\frac12.
\]

All singleton marginals are uniform.

There is no global distribution with these marginals, since every globally supported assignment would satisfy the inconsistent parity equations.

**PROVED after repair.**

**Antibody AB-009 — Explicit overlap receipts**

For every gluing counterexample, require:

\[
\rho_{ij}(s_i)=\rho_{ji}(s_j)
\]

on every declared overlap.

Local existence is not enough.

---

## 4.3 C04 — PR box

This is one of Fugu's strongest valid counterexamples.

\[
p(a,b\mid x,y)=
\begin{cases}
1/2,&a\oplus b=xy,\\
0,&\text{otherwise}.
\end{cases}
\]

The exact correlators are:

\[
(E_{00},E_{01},E_{10},E_{11})
=(1,1,1,-1).
\]

Consequently,

\[
S=4.
\]

Both local marginals are uniform.

**CHECKED:** I independently executed Fugu's exact Python implementation. The PR-box test passes. The implementation checks both marginal distributions and the CHSH expression. 

It establishes:

\[
\text{No-signalling}\not\Rightarrow
\text{quantum realizability}.
\]

It does not establish:

\[
\text{No-signalling}\not\Rightarrow
\text{every possible non-Hilbert reconstruction}.
\]

Retain this countermodel with its exact scope.

---

## 4.4 C05 — Hadamard versus classical stochastic transition

Fugu correctly obtains:

\[
H^2=I,\qquad P^2=P.
\]

But this excludes only a specific classical representation: a memoryless stochastic transition on the two reported basis outcomes.

A classical hidden-memory system can reproduce this finite experiment.

Let its internal state be:

\[
(b,k)\in\{0,1\}^2.
\]

Define the transformation

\[
T(b,k)=(b,1-k).
\]

The readout returns \(b\) when \(k=0\), and a fair random bit when \(k=1\).

Starting from \((b,0)\):

- After one application, the output distribution is uniform.
- After two applications, the output is \(b\).

This reproduces the tested \(H\) and \(H^2\) output distributions without amplitudes.

It does not reproduce arbitrary quantum mechanics, but it defeats the stronger assertion that this experiment alone forces amplitude-based ontology.

**Antibody AB-010 — Hidden-memory challenge**

Before concluding that classical computation is insufficient, test enlarged classical state spaces, history-dependent transitions and contextual readouts.

Declare any dimension, memory or compositional restrictions explicitly.

---

## 4.5 C06–C07 — Scalar-field reconstruction

The real Hadamard example correctly establishes that this particular experiment does not force complex amplitudes.

Fugu's quaternionic and GPT discussion, however, never constructs a competing multipartite theory with the same full experimental obligations.

A real matrix can be embedded into quaternionic matrices. That does not automatically establish that a quaternionic composite system reproduces all the required locality and Bell properties.

The missing distinction is:

\[
\text{single-system embedding}
\not\Rightarrow
\text{compositional equivalence}.
\]

**Antibody AB-011 — Composition extension**

Every equivalence or counterexample established for an isolated system must be retested under:

- Sequential composition.
- Parallel composition.
- Shared preparation.
- Ancillary systems.
- Local measurement.
- Discarding subsystems.

---

## 4.6 C09 — Curvature without Bell contextuality

Fugu states that classical clocks can traverse curved spacetime without entangled measurements.

This does not establish that the underlying physical systems lack contextuality.

It establishes that the chosen experimental protocol does not exhibit contextuality.

A stronger mathematical countermodel is:

\[
(M,g)\quad\text{with}\quad R_{\mu\nu\rho\sigma}\neq0,
\]

combined with a product-state measurement model:

\[
\rho_{AB}=\rho_A\otimes\rho_B.
\]

Then:

\[
p(a,b\mid x,y)=p_A(a\mid x)p_B(b\mid y),
\]

and therefore

\[
|S|\leq2.
\]

This exhibits nonzero curvature together with a Bell-local experimental sector.

**Antibody AB-012 — Non-observation is not negation**

Distinguish:

\[
\neg\operatorname{Observed}(P)
\]

from

\[
\operatorname{Observed}(\neg P)
\]

and from

\[
\neg P.
\]

---

## 4.7 C10 — Bell violation in flat spacetime

Fugu appeals to approximately flat laboratory spacetime.

That is not an exact counterexample to a proposition involving zero curvature.

A mathematically exact witness is available within the fixed-background quantum model:

\[
M=\mathbb R^{1,3},\qquad g=\eta,
\]

with

\[
R_{\mu\nu\rho\sigma}=0
\]

and a Bell state

\[
|\Phi^+\rangle=
\frac{|00\rangle+|11\rangle}{\sqrt2}.
\]

Choose:

\[
A_0=Z,\quad A_1=X,
\]

\[
B_0=\frac{Z+X}{\sqrt2},\qquad
B_1=\frac{Z-X}{\sqrt2}.
\]

Then:

\[
S=2\sqrt2.
\]

This is an exact counterexample within the admitted test-system model.

It is not a self-consistent solution of full dynamical quantum gravity with backreaction.

**Antibody AB-013 — Exact versus approximate witness**

An approximately satisfied premise does not refute an exact implication unless a robustness theorem is supplied.

---

## 4.8 C11 — Polynomial interpolation does not establish metric underdetermination

Fugu uses:

\[
g(t)=f(t)+\epsilon\prod_i(t-t_i).
\]

The functions agree at the sampled times.

This correctly establishes nonuniqueness of unrestricted scalar interpolation.

It does not directly establish nonuniqueness of:

- Lorentzian metrics.
- Physically admissible clock histories.
- Einstein-equation solutions.
- Metrics satisfying fixed boundary conditions.
- Geometries modulo diffeomorphism.

There is also a smaller mathematical error: Fugu states that both functions are polynomials without first restricting \(f\) to be polynomial.

A stronger geometric witness can be constructed.

Take a finite collection of recorded worldlines and comparison paths contained in a region \(K\).

Choose a smooth function \(\chi\) supported in an open region disjoint from \(K\).

Define:

\[
g_0=\eta,
\]

\[
g_1=e^{2\epsilon\chi}\eta.
\]

The metrics agree on a neighborhood of every recorded path.

For a suitable \(\chi\), \(g_1\) has nonzero curvature somewhere, whereas \(g_0\) is flat.

They are therefore not isometric.

All specified path-local observations can remain identical while the unobserved geometry differs.

**Important restriction:** This construction concerns admissible Lorentzian metrics. It does not automatically preserve a fixed vacuum Einstein equation or fixed matter dynamics.

**Antibody AB-014 — Domain-preserving perturbation**

A perturbation counterexample must remain inside the original admissible model class, including its equations, regularity, boundary conditions and physical constraints.

---

## 4.9 C12 — Incomparable repairs

Fugu uses:

\[
x=0,\qquad x=1.
\]

Dropping either constraint produces a consistent system.

That can demonstrate two incomparable repairs under a specified ordering of retained constraints.

But Fugu does not define the ordering.

Its suggestion that merely enlarging the outcome space repairs the contradiction is also false if \(0\neq1\) and both equations retain their meanings.

No larger set makes one element equal to two distinct elements.

**Antibody AB-015 — Repair-order declaration**

Every claim of minimality, maximality, optimality or incomparability requires an explicitly defined order or cost function.

---

## 4.10 C13 — Cartesian products

Fugu correctly observes that:

\[
R_A\times R_B
\]

provides a common mathematical encoding.

But it does not follow that the product supports a compatible global physical realization.

For example, the product of all potential Bell outcome alphabets exists:

\[
\{-1,+1\}^4.
\]

A probability measure reproducing the four Bell-violating context distributions need not exist on that product.

Therefore:

\[
\boxed{
\text{Carrier existence}
\neq
\text{Compatible realization existence}
}
\]

This is a crucial distinction for the containerless program.

**Antibody AB-016 — Packaging versus realization**

A product, coproduct, category, presheaf or universal encoding is not automatically a solution of the compatibility constraints imposed on it.

---

## 4.11 C14 — Global phase

The global-phase example is valid:

\[
|\psi'\rangle=e^{i\theta}|\psi\rangle.
\]

For every ordinary quantum effect \(E\),

\[
\langle\psi'|E|\psi'\rangle
=
\langle\psi|E|\psi\rangle.
\]

It correctly refutes the assertion that every representational distinction is operationally meaningful.

However, it must not be generalized to relative phase.

Retain this witness.

---

## 4.12 C15 — Critical-pair conflict and normal forms

This is a significant failure because it directly concerns Aleph IR.

Consider:

\[
a\to b,\qquad a\to c.
\]

Assume \(b,c\) are irreducible and distinct.

The system is terminating but nonconfluent.

Both \(b\) and \(c\) are normal forms.

Therefore:

\[
\text{Nonconfluence}
\not\Rightarrow
\text{absence of normal forms}.
\]

Moreover, a deterministic strategy can choose \(b\) as a preferred result.

Whether this strategy preserves all required distinctions is a separate question.

Fugu also claims that a local conflict certificate may be cheaper than normalization without establishing a cost comparison.

**Antibody AB-017 — Rewrite-property separation**

Treat the following as distinct properties:

| Property | Meaning |
|---|---|
| Termination | No infinite reduction sequence |
| Weak normalization | At least one normalizing sequence |
| Strong normalization | Every reduction sequence terminates |
| Confluence | Divergent reductions can be joined |
| Unique normal form | At most one reachable irreducible result |
| Canonicalization | A chosen representative of an equivalence class |
| Semantic preservation | Required observations remain invariant |
| Computational economy | Resource improvement under a defined benchmark |

Never substitute one for another.

---

## 4.13 C16 — Agreement on tested contexts

Fugu claims PR and quantum correlations can agree on selected contexts and disagree on an omitted context.

It does not provide the actual tables.

The claim can be repaired using a shared uniformly random bit:

\[
a=b=\lambda,\qquad
P(\lambda=0)=P(\lambda=1)=\frac12.
\]

This classical correlation is also quantum-realizable.

Its correlators are:

\[
(1,1,1,1).
\]

The PR box has:

\[
(1,1,1,-1).
\]

The two agree exactly on the first three context distributions and disagree on the fourth.

This is a valid underdetermination witness.

**Antibody AB-018 — Matched observation table**

Every two-model underdetermination result must supply an explicit equality table for all admitted observations and at least one exact disagreement on the target.

---

# 5. Audit of Fugu's ten foundational attacks

Fugu's attacks on H1–H10 are mostly arguments about possibility, not mathematical refutations.

| Hypothesis | Fugu's attack | Adjudication |
|---|---|---|
| H1: Witnessed distinction is primitive | Multiple interpretations of distinction | Does not refute primitivity relative to a specified calculus |
| H2: Obstruction drives construction | Multiple possible repairs | Refutes uniqueness of repair, not obstruction-driven construction |
| H3: Lift and Forget are fundamental | Alternative vocabulary | Does not demonstrate structural elimination |
| H4: Projection obstruction explains physics | Standard factorization criterion | Valid criticism of explanatory overreach, not refutation of the research program |
| H5: Local-to-global failure is fundamental | Different mechanisms share diagrams | Does not exclude a deeper common mechanism |
| H6: Stable normal forms are desirable | Reduction may erase phase | Attacks an incorrectly specified normal form |
| H7: One and Aleph are necessary | Other constructions might work | No alternative satisfying the same obligations |
| H8: Finite foundations are preferable | Continuum models can compress data | Valid qualification; no general comparative result |
| H9: Mathematical unification is necessary | Local predictions can be stated independently | Does not establish consistency of overlapping dynamics |
| H10: Containerless foundations are correct | Conventional manifold model | A competing representation, not proof of ontological necessity |

These attacks reveal an additional general antibody.

## AB-019 — Attack the actual proposition

For example:

\[
\text{Obstruction drives construction}
\]

does not mean:

\[
\text{Every obstruction uniquely determines its repair}.
\]

The latter is strictly stronger.

Refuting it does not refute the former.

Likewise, a demand-relative stable normal form is not defined to preserve arbitrary distinctions. It is defined to preserve the admitted ones.

Showing that an incorrectly chosen quotient erases phase does not refute correctly specified demand-preserving normalization.

---

# 6. Failure of the twelve alternative foundations

Fugu was asked to explore twelve mathematical approaches by constructing actual objects and finding their decisive failures.

Instead, it provides twelve brief descriptions.

| Approach | Missing mathematical work |
|---|---|
| Point-free geometry | Explicit frame, valuation and competing clock structures |
| Algebraic QFT | Actual local net and reconstruction test |
| Operational probabilistic theory | State spaces, effects and composite rules |
| Relational QM | Defined record-matching and transformation law |
| Categorical QM | Concrete category, morphisms and evaluated diagram |
| Noncommutative geometry | Actual spectral triple and computed invariant |
| Synthetic differential geometry | Concrete model and local reconstruction |
| Process matrices | Explicit process operator and evaluated probabilities |
| Constructive foundations | Actual constructive reconstruction or impossibility proof |
| Resource-sensitive logic | Defined calculus and operational semantics |
| Sheaves and stacks | Explicit descent diagram with overlap maps |
| Quantum reference frames | Concrete frame transformation and invariant prediction |

None receives a serious mathematical construction.

Furthermore, identifying a structure that an approach does not automatically derive is not equivalent to demonstrating that the approach cannot derive it under additional admissible conditions.

**Antibody AB-020 — Construction receipt**

A candidate approach cannot receive a mathematical verdict without:

\[
(\text{definitions},\text{instance},\text{operations},
\text{evaluated demand},\text{failure witness}).
\]

A description of a mathematical field is not an attempted construction.

---

# 7. Special relativity audit

## 7.1 Differential aging calculation

Fugu's calculation is correct:

\[
\tau_A=10\text{ years},
\]

\[
\tau_B=10\sqrt{1-0.8^2}
=6\text{ years}.
\]

Therefore:

\[
\Delta\tau=4\text{ years}.
\]

**PASS — Conditional standard-physics calculation.**

## 7.2 Missing reconstruction

Fugu introduces:

- Inertial frames.
- Homogeneity.
- Isotropy.
- Ideal clocks.
- Invariant signal speed.
- Lorentzian metric.
- Coordinate time.
- Spatial separation.
- A prescribed trajectory.

These are substantial independent admissions.

The report does not derive Lorentz transformations from the ledger.

It also does not construct the actual local signal receipts from which the ships reconstruct their relative kinematics.

## 7.3 Unjustified exclusion of alternative geometries

The statement that Euclidean spacetime lacks an invariant causal speed is too broad.

A Euclidean mathematical representation can encode Lorentzian causal structure through additional fields or relations.

What is excluded is a particular physical interpretation of Euclidean metric geometry without the additional causal structure.

**Antibody AB-021 — Representation versus invariant structure**

Exclude the mathematical model with its full operational interpretation, not merely the notation or underlying carrier.

## 7.4 Missing comparison protocol

Fugu calculates proper time using a conventional chart. It does not specify the complete operational procedure by which the ships identify the departure and reunion records.

The comparison relation is assumed.

For a containerless construction, this relation is part of the problem.

**Antibody AB-022 — Comparison provenance**

Every cross-system comparison must identify the receipt, protocol or admitted relation that licenses it.

---

# 8. General relativity audit

## 8.1 Numerical calculation

The weak-field expression is:

\[
\frac{\Delta\tau}{\tau}
\simeq\frac{gh}{c^2}.
\]

Using \(g=9.81\,\mathrm{m/s^2}\), \(h=1\,\mathrm m\) and \(T=86400\,\mathrm s\):

\[
\Delta\tau\simeq9.43\times10^{-12}\,\mathrm s.
\]

The reported value of \(9.43\) ps is correct.

## 8.2 Gravitational redshift is not a curvature witness

Fugu recognizes this distinction.

However, its proposed minimal experiment subsequently treats a potential or trajectory contrast as sufficient for the gravitational component.

That is inadequate if the target is to exhibit genuinely curved spacetime rather than accelerated motion.

For example, the Rindler metric

\[
ds^2=
-\left(1+\frac{ax}{c^2}\right)^2c^2dt^2
+dx^2+dy^2+dz^2
\]

has position-dependent clock rates but zero Riemann curvature.

A proper-time contrast alone does not distinguish SR from GR curvature.

**Antibody AB-023 — Discriminating gravitational witness**

Require an observable that excludes the relevant flat-spacetime alternatives, such as a suitably controlled tidal or local curvature-sensitive transport measurement.

## 8.3 Holonomy qualification

Nontrivial global holonomy does not necessarily imply nonzero local curvature.

Flat connections on topologically nontrivial spaces can have nontrivial holonomy.

The relevant distinction is between sufficiently local contractible-loop holonomy and global topological holonomy.

**Antibody AB-024 — Local/global geometry separation**

Every curvature argument must distinguish:

\[
\text{local curvature},
\quad
\text{global holonomy},
\quad
\text{topology},
\quad
\text{coordinate effects}.
\]

## 8.4 Einstein dynamics

Fugu admits that it does not derive Einstein's equations.

It also does not construct any rival gravitational dynamics.

The usual assumptions of covariance, a metric and conserved stress-energy do not uniquely select Einstein gravity without further restrictions.

For example, higher-curvature theories can possess these properties.

**Antibody AB-025 — Competing dynamical laws**

A claimed derivation of a field equation must exclude competing laws satisfying the same declared premises.

---

# 9. Quantum mechanics and Bell audit

## 9.1 Missing quantum Bell construction

Fugu provides the PR box and states the quantum Tsirelson bound.

But the PR box is not a quantum model.

The assignment required an actual quantum experiment exhibiting Bell correlations.

It should have supplied at least one state, four local observables and the evaluated CHSH correlators.

The explicit Bell-state construction in Section 4.7 supplies that missing example.

## 9.2 Missing derivation of Tsirelson's bound

Fugu states:

\[
S\leq2\sqrt2.
\]

It does not derive it.

The standard operator argument uses:

\[
\mathcal B=
A_0\otimes(B_0+B_1)
+
A_1\otimes(B_0-B_1),
\]

with dichotomic observables satisfying

\[
A_i^2=B_j^2=I.
\]

Then:

\[
\mathcal B^2
=
4I-[A_0,A_1]\otimes[B_0,B_1].
\]

Since the commutator norms are at most \(2\),

\[
\|\mathcal B^2\|\leq8,
\]

and hence

\[
\|\mathcal B\|\leq2\sqrt2.
\]

This identifies some of the precise imported structure.

It still does not derive that structure from the primitive ledger.

**Antibody AB-026 — Acceptance equation is not a derivation**

Writing a known physical equation and labeling its assumptions does not satisfy a request to derive that equation.

---

# 10. The genuine overlap: the most important physical failure

Fugu proposes:

\[
p(a,b\mid x,y,\tau_A,\tau_B)
=
\operatorname{Tr}
\left[
(E^A_{a|x}(\tau_A)\otimes
E^B_{b|y}(\tau_B))\rho_{AB}
\right].
\]

This is a conventional quantum prediction formula with proper-time-dependent local effects.

It is not a new physical theory.

More importantly, Fugu does not evaluate it for a concrete state, Hamiltonians and measurement settings.

## 10.1 Missing observable dependence

Consider:

\[
|\Psi^+\rangle=
\frac{|01\rangle+|10\rangle}{\sqrt2}.
\]

Let each local system have energy gap \(\hbar\omega\).

After the two local proper-time evolutions, ignoring an overall phase:

\[
|\Psi(\phi)\rangle=
\frac{|01\rangle+e^{i\phi}|10\rangle}{\sqrt2},
\]

where

\[
\phi=\omega(\tau_B-\tau_A).
\]

Then:

\[
\langle X\otimes X\rangle=\cos\phi,
\]

\[
\langle Y\otimes Y\rangle=\cos\phi,
\]

\[
\langle Z\otimes Z\rangle=-1.
\]

Choose fixed measurement settings:

\[
A_0=X,\qquad A_1=Y,
\]

\[
B_0=\frac{X+Y}{\sqrt2},\qquad
B_1=\frac{X-Y}{\sqrt2}.
\]

For this experiment:

\[
\boxed{
S(\phi)=2\sqrt2\cos\phi
}
\]

Using Fugu's gravitational phase,

\[
\phi\simeq0.0593,
\]

gives

\[
S\simeq2.8235.
\]

This is a concrete effective overlap calculation that Fugu did not supply.

It remains conventional quantum mechanics on prescribed proper-time histories.

## 10.2 A second, decisive counterexample

The maximal CHSH value of this state remains

\[
S_{\max}=2\sqrt2
\]

for every \(\phi\), because the phase is generated by local unitary transformations.

The fixed-setting CHSH expression changes.

The entanglement and optimized Bell violation do not.

Thus:

\[
\text{Proper-time-induced phase change}
\not\Rightarrow
\text{change in intrinsic Bell nonlocality}.
\]

This distinction is absent from Fugu's report.

**Antibody AB-027 — Fixed observable versus optimized invariant**

Distinguish changes in measurement settings, reference frames, state representations and intrinsic physical invariants.

---

## 10.3 The Bell pair is not automatically two local phase clocks

Fugu proposes that the two local qubits of one Bell pair also serve as phase clocks.

For a maximally entangled Bell state,

\[
\rho_A=\rho_B=\frac I2.
\]

For any local unitary \(U\),

\[
U\frac I2U^\dagger=\frac I2.
\]

Consequently, neither local reduced state independently exhibits an observable phase evolution.

The relative phase may be recoverable through joint correlations, but the individual qubits are not automatically locally readable clocks.

This undermines Fugu's claimed minimal architecture.

**Antibody AB-028 — Subsystem observability**

Before attributing a physical function to a subsystem, calculate its reduced state and determine whether the demanded observable is accessible locally.

---

## 10.4 Missing synchronization and phase reference

The phase expression

\[
\phi=\omega\Delta\tau
\]

requires more than two elapsed-time numbers.

The experiment needs an admitted relationship between:

- Initial preparation phases.
- Local Hamiltonians.
- Measurement reference frames.
- Clock calibration.
- Transport of reference information.
- Final comparison.

Without those, a phase difference can be absorbed into a change of local measurement convention.

**Antibody AB-029 — Reference-resource accounting**

Every relational phase prediction must identify which physical or mathematical reference resources make the phase observable.

---

## 10.5 Missing backreaction

Fugu explicitly acknowledges that no gravitational degree of freedom or backreaction law was derived. 

This is not a minor omission.

It is the boundary between an effective relativistic quantum experiment and the deeper unification problem.

The construction never determines geometry from quantum matter, nor does it determine the joint evolution of geometry and quantum systems.

**Antibody AB-030 — Coupling versus substitution**

Distinguish:

\[
g\longmapsto U(\tau[g])
\]

from a coupled dynamical system:

\[
(g,\rho)\longmapsto(g',\rho').
\]

The first uses geometry as an external input.

The second requires a dynamical interaction law.

---

# 11. Computational audit

The Python program contains three finite checks and one parity-cycle benchmark.

The exact checks pass. The benchmark is much weaker than the report initially suggests.

## 11.1 Incorrect asymptotic complexity

Fugu claims:

\[
T_{\mathrm{base}}(n)=\Theta(n2^n).
\]

For its actual implementation and exact input family, that is not the tight bound under a unit-cost bit-operation model.

The baseline uses short-circuit evaluation:

```python
all(
    (((mask >> u) ^ (mask >> v)) & 1) == rhs
    for u, v, rhs in edges
)
```

Most assignments fail one of the earliest equality constraints.

The number of assignments reaching successive constraints decreases geometrically.

For the ordered cycle used by Fugu, the exact number of constraint evaluations is:

\[
2^n+2^{n-1}+\cdots+2
=
2^{n+1}-2.
\]

Thus:

\[
\boxed{
T_{\mathrm{base}}(n)=\Theta(2^n)
}
\]

in the stated unit-cost model.

Python's arbitrary-precision integer operations require separate bit-complexity accounting.

The exponential-versus-linear distinction remains, but Fugu's claimed tight complexity is incorrect.

---

## 11.2 The new solver is not a general solver

Its implementation ends with:

```python
assert (values[u] ^ values[v]) != rhs
return False, tuple(range(len(edges)))
```

The algorithm assumes that the closing constraint fails.

It cannot return a valid satisfiable result.

The implementation is therefore a specialized contradiction procedure for an already-known unsatisfiable input family. 

Consider:

```python
edges = [
    (0, 1, 0),
    (1, 2, 0),
    (2, 0, 0),
]
```

This system is satisfiable.

Fugu's exhaustive baseline returns `True`.

Its demand-propagation function raises an assertion error.

The algorithms do not implement equivalent general contracts.

**Antibody AB-031 — Contract equivalence**

Before benchmarking two algorithms, require:

\[
\forall x\in D,\quad
A(x)\equiv B(x)
\]

under the declared output semantics.

---

## 11.3 The baseline is intentionally incompetent

A parity graph can be solved using ordinary graph traversal or parity-aware union-find.

The relevant comparison is:

\[
O(n+m)
\quad\text{versus}\quad
O(n+m)
\]

for graph traversal on this input class.

Fugu acknowledges this limitation in the main-result file. 

No new computational mechanism has been demonstrated.

---

## 11.4 The benchmark family already reveals the answer

The generator constructs:

\[
x_i\oplus x_{i+1}=0
\]

along the path, followed by one inconsistent closing edge.

The contradiction is known from the generator.

A solver given that promise could return `UNSAT` without propagation.

If a certificate must be emitted, its construction and verification costs need separate accounting.

This is an example of a benchmark that rewards knowledge of its own generator rather than general problem-solving capability.

**Antibody AB-032 — Generator leakage**

A benchmark must include inputs whose answers are not trivially encoded by the benchmark's construction promise.

---

## 11.5 Certificate limitations

Fugu's verifier requires:

```python
degrees == [2] * n and rhs_parity == 1
```

This is a sufficient certificate for the restricted cycle family.

It is not a general parity-contradiction verifier.

For a general XOR contradiction certificate, the relevant requirement is that each variable occur an even number of times, not necessarily exactly twice.

The verifier also assumes the witness is the complete ordered edge list. finite_checks_and_benchmark.py

**Antibody AB-033 — Certificate generality**

A verifier's accepted proof language must be declared. Rejection of a valid certificate outside that language is not necessarily mathematical invalidity.

---

## 11.6 Assertions are not durable verification

The Python checks rely on `assert`.

Running Python with optimization can disable these checks:

```bash
python -O finite_checks_and_benchmark.py
```

The program can still print `PASS`.

A verification artifact should not silently disable its substantive checks under a standard runtime option.

**Antibody AB-034 — Verification bypass**

Verification success must depend on checks that remain active in the declared execution environment.

---

## 11.7 Resource accounting

The benchmark measures Python allocation peaks after the edge list has already been constructed.

It does not measure total process memory, input construction, general certificate search, Lean elaboration or the cost of maintaining the existing research corpus.

Its certificate size is measured in edge indices rather than serialized bits or bytes.

The hundredfold target has therefore not been met.

**Antibody AB-035 — Full resource boundary**

Every computational improvement must declare:

\[
\text{Input}+\text{preprocessing}+
\text{execution}+\text{certificate}+
\text{verification}.
\]

Compare equivalent boundaries.

---

# 12. Lean audit

Both Lean files contain essentially the same mathematical content.

Version 2 replaces the `rintro` tactic in the finite counterexample with explicit introduction and case analysis.

That is a tactic-level portability change, not an improvement in mathematical strength.

## 12.1 Only one direction is formalized

The main theorem is advertised as:

\[
\exists d,\ q=d\circ p
\quad\Longleftrightarrow\quad
\ker p\subseteq\ker q.
\]

The Lean code proves only:

\[
(\exists d,\ q=d\circ p)
\Longrightarrow
\ker p\subseteq\ker q.
\]

The sufficiency direction is absent.

So are:

- Decoder construction.
- Image-restricted factorization.
- Surjectivity qualification.
- Uniqueness.
- Empty-type counterexample.
- Constructive versus classical dependence.

## 12.2 The finite theorem is valid by inspection

The Boolean counterexample reduces to:

\[
d(\mathrm{false})=\mathrm{false},
\]

\[
d(\mathrm{false})=\mathrm{true}.
\]

This yields a contradiction.

The proof is mathematically sound by inspection.

## 12.3 Verification status is inconsistent

The report labels the Lean fragment `CHECKED` in its theorem discussion, while later stating that Lean was unavailable and the file was uncompiled.

The latter is the appropriate status.

The main-result file also explicitly states that it is uncompiled. 0_main_result.md

## 12.4 No actual axiom report

The commands:

```lean
#print axioms Operational.decoder_preserves_fibers
#print axioms Operational.finite_no_decoder
```

request an axiom report.

They do not constitute the resulting report.

No compiler output is supplied.

## 12.5 Formalization does not cover the research

Neither Lean file formalizes:

| Required mathematical content | Formalized? |
|---|---|
| Full factorization equivalence | No |
| Underdetermination theorem | No |
| PR-box no-signalling | No |
| CHSH classical bound | No |
| Tsirelson bound | No |
| Parity-cycle gluing | No |
| Hadamard composition | No |
| Metric underdetermination | No |
| Relational proper time | No |
| Quantum clock overlap | No |
| Computational complexity | No |

**Antibody AB-036 — Theorem-signature correspondence**

The formal theorem must match the prose theorem in premises, conclusion, quantification and mathematical scope.

**Antibody AB-037 — Compiler receipt**

A formal claim receives `CHECKED` only after actual successful compilation, with the toolchain, dependencies and axiom report recorded.

---

# 13. Attack on the partial operational ledger

Fugu proposes:

\[
L=(Q,\{O_q\},N,C).
\]

This is its replacement foundational object.

It has several unexamined assumptions.

| Component | Hidden commitment |
|---|---|
| \(Q\) | A completed collection of tested protocols |
| \(O_q\) | Outcome individuation and classification |
| \(N\) | Counting, repeated trials and record equivalence |
| \(C\) | Cross-record comparison and compatibility |
| \(\mu_q\) | Probability semantics and prediction |
| Protocol labels | Identity across experimental repetitions |
| Ledger extension | An admitted operation of adding records |
| Shared preparation | Cross-system provenance |
| Locality | A criterion distinguishing local from nonlocal records |

Fugu acknowledges some of these as mathematical admissions.

It does not derive any of them.

The ledger is therefore an interface for organizing observations, not a foundational construction from primitive distinction.

## F038 — Missing consistency semantics

The tuple \(L\) does not define:

- What constitutes a valid ledger.
- Which comparison constraints are admissible.
- When two ledgers are equivalent.
- How ledgers compose.
- Whether composition is associative.
- Whether contradictory ledgers are permitted.
- How new experimental demands extend a ledger.
- What makes a prediction compatible with it.

Without these, the proposed object cannot support the theorem demanded of it.

**Antibody AB-038 — Object completeness**

A new mathematical object requires its formation rules, equality, admissibility conditions, operations and semantics.

A tuple of named components is insufficient.

---

# 14. The deepest logical failure: underdetermination is model-relative

Fugu repeatedly argues that finite records cannot determine a unique continuation.

This is true for sufficiently unrestricted model classes.

It is false as a universal statement.

Suppose the admissible model class is:

\[
\mathcal M=\{f:\mathbb R\to\mathbb R
\mid f(t)=at+b\}.
\]

Two exact observations at distinct times uniquely determine \(a,b\).

Therefore they determine the entire continuation.

The correct theorem is not:

\[
\text{Finite observations}
\Rightarrow
\text{underdetermination}.
\]

It is:

\[
\boxed{
\exists M_1,M_2\in\mathcal M:
R(M_1)=R(M_2)
\land
Q(M_1)\neq Q(M_2)
}
\]

where \(\mathcal M\) is the declared admissible model class.

This returns us to a fundamental problem in Fugu's work: it attacks finite reconstruction without consistently specifying the class of admissible continuations.

**Antibody AB-039 — Model-class quantification**

No impossibility, uniqueness, reconstruction or underdetermination claim is admissible without its model class.

---

# 15. Consolidated antibody registry

These are the 40 antibodies extracted from the review.

| ID | Antibody | Rejection trigger |
|---|---|---|
| AB-001 | Empty-type attack | Vacuity or missing inhabitation |
| AB-002 | Necessary versus sufficient | Unjustified reverse implication |
| AB-003 | Structural reintroduction | Eliminated structure secretly retained |
| AB-004 | Target already supplied | Verification substituted for discovery |
| AB-005 | Prediction-type preservation | Deterministic and probabilistic conflation |
| AB-006 | Existence-to-execution barrier | Existence treated as computability |
| AB-007 | Category-sensitive factorization | Structure preservation omitted |
| AB-008 | Isomorphism rejection | Relabeling treated as inequivalent model |
| AB-009 | Explicit overlap receipts | Local satisfiability treated as compatibility |
| AB-010 | Hidden-memory challenge | Restricted classical model generalized |
| AB-011 | Composition extension | Single-system result generalized |
| AB-012 | Non-observation is not negation | Missing observation treated as absence |
| AB-013 | Exact versus approximate witness | Approximate premise used in exact refutation |
| AB-014 | Domain-preserving perturbation | Countermodel leaves admissible class |
| AB-015 | Repair-order declaration | Undefined optimality or incomparability |
| AB-016 | Packaging versus realization | Common encoding treated as compatible model |
| AB-017 | Rewrite-property separation | Normalization properties conflated |
| AB-018 | Matched observation table | Underdetermination without matching receipts |
| AB-019 | Actual-proposition attack | Stronger strawman refuted |
| AB-020 | Construction receipt | Description substituted for construction |
| AB-021 | Representation versus invariant | Notation confused with physical structure |
| AB-022 | Comparison provenance | Cross-system identity or comparison assumed |
| AB-023 | Gravitational discrimination | Redshift treated as curvature |
| AB-024 | Local/global geometry separation | Holonomy, curvature and topology conflated |
| AB-025 | Competing dynamical laws | Field equation declared uniquely forced |
| AB-026 | Acceptance equation barrier | Known equation presented as derivation |
| AB-027 | Observable versus invariant | Fixed-setting change treated as intrinsic |
| AB-028 | Subsystem observability | Global property attributed locally |
| AB-029 | Reference-resource accounting | Hidden phase or clock reference |
| AB-030 | Coupling versus substitution | External parameter treated as dynamical coupling |
| AB-031 | Contract equivalence | Unequal algorithms benchmarked |
| AB-032 | Generator leakage | Answer encoded in benchmark family |
| AB-033 | Certificate generality | Restricted verifier treated as universal |
| AB-034 | Verification bypass | Checks can be disabled silently |
| AB-035 | Full resource boundary | Incomplete performance accounting |
| AB-036 | Theorem-signature correspondence | Formal result weaker than prose |
| AB-037 | Compiler receipt | Uncompiled code labeled verified |
| AB-038 | Object completeness | Undefined semantics or operations |
| AB-039 | Model-class quantification | Unrestricted no-go generalization |
| AB-040 | Source-grounding requirement | Research corpus not actually inspected |

The final antibody is particularly relevant here.

Fugu explicitly states that it did not receive the research-corpus files. It therefore could not perform the requested attack on the actual One–Aleph development. Its attacks were directed against the prompt's descriptions of the program. cosmos_without_container_research_note_v3.html

That is an input limitation, not necessarily a fault of Fugu, but it invalidates any claim that the underlying consolidated mathematics was exhaustively reviewed.

---

# 16. Universal attack receipt

Every antibody should return the same structured mathematical receipt.

```yaml
attack_id:
target_claim_id:
source_location:

target:
  quantified_variables:
  mathematical_category:
  admissible_model_class:
  premises:
  conclusion:

attack:
  classification:
  targeted_premise:
  construction:
  countermodel:
  premise_preservation:
  conclusion_evaluation:
  observable_disagreement:
  equivalence_check:

verification:
  proof:
  exact_computation:
  formal_theorem:
  compiler_receipt:
  assumptions:
  resource_boundary:

adjudication:
  status:
  defeated_claim:
  surviving_claim:
  scope:
  minimality:
  unresolved_obligations:
```

The crucial fields are `premise_preservation` and `defeated_claim`.

A counterexample should not enter the permanent claim ledger merely because it appears mathematically plausible.

It must demonstrate exactly which proposition it defeats.

---

# 17. What survives Fugu's review

After removing unsupported generalizations, incomplete constructions and mismatched counterexamples, the following results survive.

| Result | Status |
|---|---|
| Deterministic factorization necessity | PROVED |
| Factorization sufficiency with appropriate conditions | PROVED mathematically, not formalized |
| Two-state deterministic non-recoverability | PROVED |
| Three-context parity obstruction | PROVED after explicit overlap repair |
| PR-box no-signalling and \(S=4\) | CHECKED |
| Hadamard versus memoryless stochastic composition | CHECKED |
| Real Hadamard does not force complex scalars | PROVED |
| Global phase operational equivalence | ESTABLISHED |
| Unequal proper times in flat spacetime | ESTABLISHED |
| Weak-field clock difference | Correct conditional calculation |
| Proper-time-induced quantum phase | ESTABLISHED effective result |
| Finite scalar interpolation underdetermination | PROVED with model-class qualification |
| Odd-parity cycle contradiction | CHECKED |
| Exponential enumeration versus linear propagation | Valid restricted complexity comparison after correction |

There is no surviving novel foundational theorem, no demonstrated hundredfold improvement against a competent baseline, and no derived physical law.

---

# 18. Final adjudication

The most consequential problem is not that Fugu made elementary mathematical mistakes. Those are repairable.

The deeper problem is **substitution of research obligations**:

\[
\begin{aligned}
\text{Reconstruction}&\longrightarrow\text{Factorization},\\
\text{Physical dynamics}&\longrightarrow\text{Record organization},\\
\text{Container elimination}&\longrightarrow\text{Container reinterpretation},\\
\text{Mathematical exploration}&\longrightarrow\text{Field descriptions},\\
\text{Unified prediction}&\longrightarrow\text{Imported effective formula},\\
\text{Computational breakthrough}&\longrightarrow\text{Brute-force comparison}.
\end{aligned}
\]

This suggests one overarching acceptance rule for the entire antibody system:

\[
\boxed{
\text{Valid result}
=
\text{Correct mathematics}
+
\text{Preserved premises}
+
\text{Satisfied original demand}
}
\]

Correct mathematics alone is insufficient.

Fugu's response is valuable primarily as adversarial training material. It provides numerous examples of how an intelligent mathematical system can remain locally correct while failing its global research obligation.

**Review limitations:** I inspected the seven submitted artifacts and independently ran the finite Python checks. I did not rerun the full timing benchmark or compile the Lean files because Lean was unavailable. The replacement countermodels and overlap calculation supplied above are mathematical derivations, not compiler-verified artifacts. The antibody identifiers and classifications are my proposed review standard; they have not yet been integrated into your research repository.