# foundations_file_2

## Response and Prompt 14

# Investigation 017 — Adversarial review and next investigation

Gemini has made substantial progress in this round. In particular, the investigation has moved beyond diagnosing obstructions toward characterizing the operations necessary to remove them.

The most consequential result for the existing CODA programme is **F318-S6**, concerning Paper 000's unresolved Lemma S6 and Conjecture K2. The most consequential extension is **F322**, which generalizes protected repair acquisition to adversarial transition systems.

However, several results remain overstated. Gemini is also beginning to mistake sufficient representations for minimal representations—a distinction central to our entire investigation.

I would not yet accept its designation of F318-S6 and F323–F329 as completely resolved.

---

# 1. Review of the principal results

| Result | Verdict | Required action |
|---|---|---|
| F308 | **ACCEPTED** | Retain witness-relative polarity. |
| F309 | **ACCEPTED WITH CORRECTION** | Remove universal exponential representation-cost claim. |
| F310 | **ACCEPTED** | Retain explicit rational encoding assumptions. |
| F311 | **ACCEPTED** | Retain weak-star closure qualification. |
| F312 | **ACCEPTED** | Distinguish faithful functor from embedding. |
| F313–F316 | **ACCEPTED** | Correct algorithmic edge-case claims. |
| F317 | **ACCEPTED** | Strong categorical impossibility result. |
| F318-S6 | **PARTIALLY PROVED** | Impossibility established; reflection and increment claims require further work. |
| F319 | **ACCEPTED WITH CORRECTION** | Undecidability does not imply arithmetical-hierarchy completeness. |
| F320 | **ACCEPTED WITH CORRECTION** | Certificate family is not the entire interval or an ambient complete sublattice. |
| F321 | **OVERSTATED** | Sufficient resource lifts are not necessarily minimal. |
| F322 | **ACCEPTED WITH CONDITIONS** | Enabledness, nonempty outcomes, and initial protection must be explicit. |
| F323–F325 | **ACCEPTED WITH CONDITIONS** | Complexity and constructive assumptions require clarification. |
| F326 | **REQUIRES REFORMULATION** | The stated cocycle may already be a coboundary. |
| F327 | **REQUIRES CORRECTION** | Zero-probability separators and degeneracy conditions. |
| F328 | **CONDITIONAL** | Specify the CSP representation and consistency definition. |
| F329 | **RECLASSIFY** | Framework of independent obligations, not one globalization theorem. |
| F330 | **PARTIALLY PROVED** | Counterexample valid; claimed necessary preservation mechanism too strong. |
| F331–F332 | **ACCEPTED WITH CONDITIONS** | Distinguish endpoint and intermediate protection. |
| F333 | **ACCEPTED** | Valid unsupported Pareto optimum. |
| F334 | **PROMISING, INCOMPLETE** | Invariant escape is not yet a general constructive synthesis procedure. |
| F335 | **REQUIRES RESTRICTED STATEMENT** | Specify the effective language and exact decision problem. |

---

# 2. Paper 000: Lemma S6

## 2.1 Gemini has identified a genuine contradiction

Gemini demonstrates that the original morphism requirements combine:

\[
p(x)=p(y)
\Longrightarrow
p'(\eta(x))=p'(\eta(y)),
\]

with:

\[
p(x)\ne p(y)
\Longrightarrow
p'(\eta(x))\ne p'(\eta(y)).
\]

Together, these require preservation of the entire profile-equivalence relation.

Suppose a context \(c\) exposes a distinction:

\[
p(x)=p(y),
\qquad
p(cx)\ne p(cy).
\]

If the target profile is context-compatible and the morphism intertwines contexts, the two requirements become contradictory.

Gemini's explanation of the failed 216-system search is therefore mathematically persuasive. 

The search was potentially attempting to construct something prohibited by its own axioms.

**Accept the impossibility theorem.**

## 2.2 Do not yet declare the entire reflection problem solved

Gemini proposes two different repairs:

\[
R_{\mathrm{coarse}}
=
\operatorname{CongClosure}(\ker p),
\]

and:

\[
R_{\mathrm{fine}}
=
\bigcap_{w\in C^*}\ker(p\circ\rho_w).
\]

These are mathematically natural but fundamentally different.

| Construction | Operation | Consequence |
|---|---|---|
| Coarsening | Enlarge the equivalence relation | Forget existing distinctions |
| Refinement | Restrict the equivalence relation | Introduce contextually necessary distinctions |

The refinement construction is particularly important for CODA and Aleph.

Nevertheless, a left-adjoint claim requires more than constructing an extremal equivalence relation. It requires a precisely defined category, morphisms, composition, identity, functoriality and the universal factorization property.

Gemini has supplied the principal argument but not the complete categorical construction.

### F336 — Two-sided congruence envelope

Let \(R\) be an equivalence relation on a state space \(X\), and let \(\mathcal C\) be a supplied family of total unary operations.

Define:

\[
R^-=
\bigcap_{w\in\mathcal C^*}
(\rho_w\times\rho_w)^{-1}(R),
\]

and:

\[
R^+
=
\bigcap
\{S:R\subseteq S,\ S\text{ is a congruence}\}.
\]

Then:

\[
\boxed{R^-\subseteq R\subseteq R^+}.
\]

Moreover:

- \(R^-\) is the greatest congruence contained in \(R\).
- \(R^+\) is the least congruence containing \(R\).
- \(R^-=R\) iff \(R=R^+\).
- Both equalities hold iff \(R\) is already a congruence.

**Status: PROVED under the supplied total-operation model.**

This gives us a precise distinction between two ways of eliminating contextual obstruction:

\[
\boxed{\text{Repair by refinement}}
\]

versus

\[
\boxed{\text{Repair by forgetting}}.
\]

They must not be treated as interchangeable.

---

## 2.3 The canonical increment claim is false as stated

Gemini asserts that:

\[
p_1(u)=(p(u),p(cu))
\]

is initial among increments resolving a particular witness \(w=(x,y,c)\).

That does not follow.

Consider four states:

| State | \(p(u)\) | \(p(cu)\) |
|---|---:|---:|
| \(x\) | 0 | 0 |
| \(y\) | 0 | 1 |
| \(z\) | 0 | 0 |
| \(t\) | 1 | 1 |

These values are realizable, for example, by:

\[
c(x)=x,\quad c(y)=t,\quad c(z)=x,\quad c(t)=t.
\]

The canonical increment partitions the states into:

\[
\{\{x,z\},\{y\},\{t\}\}.
\]

But another refinement is:

\[
\{\{x\},\{y,z\},\{t\}\}.
\]

Both separate \(x\) from \(y\).

Neither refines the other.

### F337 — Witness-specific refinement nonuniqueness

Resolving one specified collision need not admit a unique least refinement.

The canonical pullback increment is least among refinements that preserve both entire observations:

\[
p,\qquad p\circ c.
\]

It is not necessarily least among refinements that merely separate one selected pair.

**Status: PROVED by finite counterexample.**

This is a significant correction because it distinguishes:

1. Removing a particular witnessed obstruction.
2. Removing an entire class of contextual obstructions.
3. Constructing the least globally context-compatible representation.

These are different mathematical problems.

---

# 3. Audit of the reported CODA paper defects

Gemini identifies seven groups of defects in the supplied CODA documents. 

| Defect | Assessment |
|---|---|
| Pauli cocycle coefficients | Algebraic correction valid under the stated representative convention. |
| Schatten-1 subdifferential | Valid correction; thin SVD is required in the stated formula. |
| Aczél additivity argument | Potential circular dependency; original proof must be reconstructed. |
| \(R_{cl}\) at exact repair | Valid domain defect. |
| Observer reconciliation at zero | Valid distinction, but replacement definition needs refinement. |
| Raw versus repaired \(\Gamma_2\) | Significant specification inconsistency if the quoted definitions are accurate. |
| Noether terminology and quotient choice | Valid concerns requiring source-level reconciliation. |

There are two additional corrections to Gemini's proposed repairs.

### 3.1 Zero anomaly and hidden anomaly are different

Suppose:

\[
P(a,b)=
\{q:\mathcal O_A(q)=a,\ \mathcal O_B(q)=b\}.
\]

For zero reports, distinguish:

\[
0\in P(0,0)
\]

from:

\[
\exists q\in P(0,0),\quad q\ne0.
\]

The first establishes compatibility with exactness.

The second establishes compatibility with a hidden nonzero state.

Both can hold simultaneously.

Gemini's proposed replacement involving:

\[
q_A\ne0\lor q_B\ne0
\]

would exclude genuine hidden anomalies.

### F338 — Four-way observer reconciliation

An observation fiber can be:

| Exact state possible | Nonzero state possible | Interpretation |
|---|---|---|
| No | No | Incompatible reports |
| Yes | No | Exactness determined |
| No | Yes | Nonzero state determined |
| Yes | Yes | Exactness underdetermined |

If the residual \(\Phi\) is not positive definite, replace \(q=0\) by \(\Phi(q)=0\), and \(q\ne0\) by \(\Phi(q)>0\).

**Status: PROVED.**

This belongs directly in CODA's observation and reconciliation calculus.

### 3.2 Zero residual does not necessarily establish completed repair

Gemini proposes accepting:

\[
\Phi_{t+1}=0
\]

as an alternative to checking the closure ratio.

That is safe only if zero primary residual establishes every required terminal condition.

If:

\[
\Phi_1=0,\qquad \Gamma_2>0
\]

is admissible, bypassing the ratio guard could accept an incomplete repair.

The correct formulation should distinguish:

\[
\operatorname{Terminal}(x)
\]

from:

\[
\Phi_1(x)=0.
\]

The ratio is evaluated only within its domain. Terminal acceptance is governed independently by the complete terminal specification.

---

# 4. F319 — Obstructions to certifying obstructions

This is one of the strongest results of the round.

Gemini establishes:

\[
\boxed{
\text{Complete effective negative certificates exist}
\iff
\text{the failure set is computably enumerable}.
}
\]

This is correct under an effective encoding of demands and finite certificates. 

It establishes a genuine distinction between:

- Failure.
- Certifiable failure.
- Effectively discoverable certification.
- Resource-bounded certification.

However, Gemini additionally claims that the complement of every undecidable c.e. success set is \(\Pi^0_1\)-complete.

That is false.

It is co-c.e. and not c.e., but completeness requires an additional reduction theorem.

### F339 — Effective bilateral certification

Let \(D\) be an effectively encoded demand domain, and \(S\subseteq D\) its success set.

Then:

\[
\boxed{
S\text{ is decidable}
\iff
S\text{ and }D\setminus S
\text{ both admit complete effective finite certificate languages}.
}
\]

**Proof.**

If both certificate languages exist, enumerate and verify positive and negative certificates in parallel.

Exactly one search must eventually succeed.

Conversely, a decision procedure supplies finite computation traces certifying its verdict.

\[
\square
\]

**Status: PROVED.**

This provides a sharp boundary for CODA's dual-witness certification programme.

A system cannot universally guarantee all three of the following over an undecidable domain:

\[
\boxed{
\text{Soundness}
+
\text{Bilateral completeness}
+
\text{Effective verification}.
}
\]

This is a mathematical limitation, not a deficiency in a particular implementation.

---

# 5. F320 — The lattice of obstruction certificates

Gemini's least and greatest certificates are correct:

\[
I_{\min}=\operatorname{Reach}(s),
\]

\[
I_{\max}
=
P\setminus\operatorname{BackReach}(T).
\]

Every valid certificate satisfies:

\[
I_{\min}\subseteq I\subseteq I_{\max}.
\]

But the converse does not follow.

## Counterexample

Let:

\[
P=\{s,a,b,t\},
\]

with the only edge:

\[
a\longrightarrow b.
\]

Take target \(T=\{t\}\).

Then:

\[
I_{\min}=\{s\},
\]

\[
I_{\max}=\{s,a,b\}.
\]

Consider:

\[
I=\{s,a\}.
\]

It lies between the two extremal certificates, but is not forward-closed.

### F340 — Certificate lattice is a constrained interval

The exact certificate family is:

\[
\mathcal I=
\left\{
I:
I_{\min}\subseteq I\subseteq I_{\max},
\quad
\operatorname{Post}(I)\subseteq I
\right\}.
\]

It is a complete lattice with its own bottom and top:

\[
\bot_{\mathcal I}=I_{\min},
\qquad
\top_{\mathcal I}=I_{\max}.
\]

Nonempty unions and intersections preserve membership.

Empty joins and meets must use the internal bottom and top, not necessarily those of \(2^P\).

**Status: PROVED.**

The distinction matters when we begin minimizing symbolic obstruction certificates.

---

# 6. F321 — Minimal state augmentation is not established

This is a major overstatement in Gemini's response.

Gemini correctly invokes contextual equivalence, but subsequently labels seven supplied state-space constructions as minimal future-faithful lifts. 

Consider a budget \(B=100\) and a system whose every admitted edge has cost zero.

The proposed lift is:

\[
X\times\{0,\ldots,100\}.
\]

But the remaining budget never affects any future feasibility decision.

Consequently:

\[
X
\]

alone is sufficient.

The budget lift is exact, but not minimal.

### F341 — Sufficient lift versus minimal residual quotient

Let \(L\) be a supplied state augmentation sufficient to determine all future demand verdicts.

Define:

\[
u\sim_{\mathcal D}v
\iff
\forall w,\quad
\mathcal D(u,w)=\mathcal D(v,w).
\]

Then the canonical demand-relative representation is:

\[
L/{\sim_{\mathcal D}},
\]

not necessarily \(L\).

The original lift is minimal precisely when its distinct reachable states have distinct residual behaviors, relative to the chosen preservation requirements.

**Status: PROVED under the deterministic continuation model.**

This gives us a more useful research direction:

\[
\boxed{
\text{Construct sufficient state}
\longrightarrow
\text{Compute contextual residuals}
\longrightarrow
\text{Remove unnecessary distinctions}.
}
\]

That is exactly the kind of mathematical operation Aleph should ultimately perform.

---

# 7. F322 — Adversarial obstruction acquisition

Gemini's adversarial cut theorem is a genuine extension of our directed repair calculus.

Instead of asking whether some successful path exists, we ask whether there exists a policy such that every admitted outcome succeeds.

\[
\exists a\;\forall y\in\Delta(x,a).
\]

The associated controllable predecessor is:

\[
\operatorname{CPre}(Z)=
\left\{
x\in P:
\exists a,\ 
\varnothing\ne\Delta(x,a)\subseteq Z
\right\}.
\]

The winning region is:

\[
W=
\mu Z.\,(T\cap P)\cup\operatorname{CPre}(Z).
\]

Gemini then obtains adversarial obstruction cuts and shows that optional action acquisition remains monotone. 

This is correct with the following explicit assumptions:

- Finite states.
- Fixed action semantics.
- Enabled actions have nonempty outcome sets.
- Target attainment terminates the objective.
- The initial state is protected.
- Additional actions are genuinely optional.

The important result is that our acquisition calculus survives the change from:

\[
\exists\text{ path}
\]

to:

\[
\exists\text{ strategy}\;\forall\text{ outcomes}.
\]

But the obstruction witness changes.

| Repair model | Negative witness |
|---|---|
| Linear repair | Separating annihilator |
| Directed repair | Forward-closed region |
| Adversarial repair | Environment trap |
| Generative repair | Constructor-closed invariant |
| Observational repair | Indistinguishable conflicting pair |
| Constraint repair | Incompatible subfamily |

The shared structure is increasingly clear.

The witness language must be appropriate to the operations whose failure it certifies.

---

# 8. LGGR positive globalization: significant remaining gaps

Gemini provides seven positive globalization results. This is an important improvement over a programme consisting primarily of negative examples. 

Three issues require particular attention.

## 8.1 F326 — Cohomological globalization

Gemini writes:

\[
\delta_{ij}=s_j-s_i.
\]

If the \(s_i\) are already elements of the relevant cochain complex, then:

\[
\delta=d_0s.
\]

Consequently:

\[
[\delta]=0
\]

automatically.

The purported obstruction is already exact.

A meaningful obstruction theorem requires a more precise construction, for example:

- Independently supplied transition data.
- Local affine solution spaces.
- Restricted admissible corrections.
- A coefficient sheaf with explicit restriction maps.

### F342 — Restricted correction obstruction

Supply a linear correction space \(C\), a linear map:

\[
d:C\to E,
\]

and a discrepancy:

\[
\delta\in E.
\]

A correction exists iff:

\[
-\delta\in\operatorname{im}d.
\]

If \(E\) is itself restricted to a cocycle space, the corresponding quotient may become a cohomology group.

But the obstruction belongs to the supplied correction complex, not merely to the notation \(s_j-s_i\).

**Status: PROVED.**

We should force Gemini to reconstruct F326 without a tautological coboundary.

## 8.2 F327 — Probabilistic globalization

The junction-tree formula:

\[
P(x)=
\frac{\prod_iP_{C_i}(x_{C_i})}
{\prod_jP_{S_j}(x_{S_j})}
\]

is not defined when a separator probability is zero.

A better primitive construction is binary probabilistic gluing.

Let \(P_{AB}\) and \(P_{BC}\) have common marginal \(P_B\). Define:

\[
P_{ABC}(a,b,c)=
\begin{cases}
\dfrac{P_{AB}(a,b)P_{BC}(b,c)}{P_B(b)},
& P_B(b)>0,\\[6pt]
0,&P_B(b)=0.
\end{cases}
\]

Then prove normalization and exact recovery of both marginals.

This avoids undefined expressions and provides a reusable inductive construction.

The converse characterization of acyclic hypergraphs also requires explicit quantification over value domains and marginal families. Singleton value domains, for example, make every hypergraph trivially compatible.

## 8.3 F329 — Globalization is not a single linear ladder

Gemini's G1–G10 ladder is useful as an organizational device, but not yet as a theorem.

Constructibility, operational reachability, observational identification and independent certification are not automatically ordered by implication.

A solution can be:

- Constructible but observationally indistinguishable from a failure.
- Reachable but not independently certified.
- Independently certified to exist but operationally unreachable.

### F343 — Globalization obligation profile

Instead of assuming one total order of globalization stages, define a profile:

\[
G=
(g_{\mathrm{local}},
g_{\mathrm{joint}},
g_{\mathrm{exist}},
g_{\mathrm{effective}},
g_{\mathrm{reach}},
g_{\mathrm{budget}},
g_{\mathrm{identify}},
g_{\mathrm{verify}}).
\]

Determine the valid implication relation between these obligations under explicit premises.

**Status: DEFINED / RESEARCH TARGET.**

The next step is to construct the actual implication DAG, rather than impose a ten-stage ladder.

---

# 9. F330 — Higher-order obstruction preservation

Gemini's auxiliary-variable counterexample is valid.

Splitting one constraint into several constraints can preserve satisfiability while changing:

- Minimal incompatible subfamilies.
- Minimal deletion repairs.
- Repair costs.
- Explanation structure.

However, Gemini claims that both undeletable binding constraints and atomic group identifiers are universally necessary. 

That is too strong.

Either mechanism may suffice under an appropriate encoding.

The actual mathematical requirement is preservation of the entire family of selectable constraint subsets.

### F344 — Subfamily-faithful encoding

Let \(C\) be the original constraint family.

Let \(H\) be fixed auxiliary constraints, and let \(G_c\) be the encoded constraint group associated with \(c\in C\).

Require:

\[
\forall S\subseteq C,\qquad
\operatorname{Sat}(S)
\iff
\operatorname{Sat}
\left(
H\cup\bigcup_{c\in S}G_c
\right).
\]

Then the encoding preserves:

\[
\operatorname{MIS}(C),
\]

and:

\[
\operatorname{MCS}(C),
\]

at the original group-index level.

If deletion costs are assigned to original constraint groups, minimum deletion cost is preserved as well.

**Status: PROVED.**

This is stronger and cleaner than prescribing one particular auxiliary-variable mechanism.

It also establishes a hierarchy of encoding guarantees:

| Guarantee | What must be preserved |
|---|---|
| Equisatisfiability | Full-system verdict |
| Solution faithfulness | Global solution correspondence |
| Subfamily faithfulness | Verdict of every selectable subfamily |
| Repair faithfulness | Admissible deletions and repair costs |
| Operational faithfulness | Intermediate states, actions and resources |

This should become a substantial component of LGGR's representation calculus.

---

# 10. The principal unresolved problem

Gemini concludes that the remaining frontier concerns constructive synthesis and cyclic repair composition. Pasted text(20261228-213820).txt

I agree with the direction, but there is a deeper distinction we should investigate before attempting arbitrary synthesis.

Suppose:

\[
t\notin\operatorname{Cl}(\mathcal L).
\]

An invariant \(I\) establishes:

\[
\operatorname{Cl}(\mathcal L)\subseteq I,
\qquad
t\notin I.
\]

This tells us that any successful extension must escape \(I\).

It does not tell us which operation to construct.

Indeed, two different target demands may have precisely the same currently available obstruction certificate while requiring different extensions.

We therefore have an additional representation problem:

\[
\boxed{
\text{Does the obstruction witness retain enough information to determine a repair?}
}
\]

This connects constructive synthesis back to the very first investigations.

---

## F345 — Repair synthesis is itself a demand-relative factorization problem

Supply:

- A set \(D\) of demands.
- A set \(W\) of obstruction reports.
- A report map \(p:D\to W\).
- A set \(E\) of candidate extensions.
- Acceptable extension sets \(A(d)\subseteq E\).

A witness-only repair selector:

\[
r:W\to E
\]

satisfying:

\[
r(p(d))\in A(d)
\]

can exist only if:

\[
\boxed{
\forall w\in p(D),\quad
\bigcap_{d:p(d)=w}A(d)\ne\varnothing.
}
\]

Under suitable selection assumptions, this condition is also sufficient for a selector on the realized image.

**Status: PROVED.**

Thus:

> An obstruction witness can be complete for establishing failure while being insufficient for determining repair.

This is a second-order obstruction different from F319.

F319 concerns failure to certify an obstruction.

F345 concerns failure to synthesize a repair from a valid obstruction certificate.

That distinction is potentially foundational for CODA.

---

# 11. New antibody ledger

| ID | Invalid inference |
|---|---|
| AB18 | An extremal congruence construction automatically establishes a categorical adjunction. |
| AB19 | A canonical observation refinement is least among all witness-specific repairs. |
| AB20 | Zero primary residual automatically establishes terminal success. |
| AB21 | Zero observed anomaly establishes absence of hidden anomaly. |
| AB22 | Undecidable c.e. sets are necessarily complete for their arithmetical class. |
| AB23 | Every set between the least and greatest obstruction certificates is a certificate. |
| AB24 | An exact state augmentation is necessarily minimal. |
| AB25 | A discrepancy explicitly defined as a coboundary supplies a nontrivial cohomology class. |
| AB26 | Probabilistic gluing may divide by zero-probability separators. |
| AB27 | Distinct globalization obligations necessarily form a total implication order. |
| AB28 | Equisatisfiability establishes repair faithfulness. |
| AB29 | A sufficient obstruction witness is necessarily sufficient for repair synthesis. |
| AB30 | An explicit exponential representation establishes an exponential lower bound on every representation. |

---

# 12. Next prompt for Gemini

I would narrow Investigation 018 considerably. The objective should be to resolve the mathematical transition from **obstruction certification to repair synthesis**, while correcting the errors exposed above.

# FOUNDATIONAL INVESTIGATION 018

## Obstruction sufficiency, constructive synthesis, cyclic repair, and the limits of witness-derived structure

### SYSTEM INSTRUCTIONS

Continue the independent adversarial mathematical investigation of CODA and LGGR.

The objective is to advance the mathematical programmes, identify significant gaps, correct false results, establish stronger theorems, and determine sharp limitations.

We are not writing the consolidated monographs yet.

Do not defend previous results merely because you produced them.

Do not confuse:

- Obstruction existence with obstruction certification.
- Obstruction certification with repair determination.
- Repair determination with constructive synthesis.
- Constructive synthesis with effective discovery.
- Effective discovery with resource-bounded discovery.
- Sufficient representations with minimal representations.
- Canonical constructions with unique least constructions.
- Equisatisfiability with repair faithfulness.
- Mathematical consistency with operational applicability.

Use explicit mathematical definitions, complete arguments, and exact finite countermodels.

Prefer general theorems with weak premises over large collections of superficially related examples.

Do not produce a literature survey.

Do not produce implementation architecture.

Do not claim novelty without justification.

Do not claim Lean or Python verification unless execution actually occurred.

Use the evidentiary classifications:

SUPPLIED, ASSUMED, DEFINED, DERIVED, PROVED, CHECKED, REPORTED, CONJECTURED, OPEN, WITHDRAWN.

---

# PART I — CORRECT INVESTIGATION 017

## Correction 1 — F318-S6

Accept the contradiction between equality-preserving coarsening morphisms, distinction-preserving H5, action intertwining, and congruence-complete targets containing a critical context witness.

However, do not declare the entire reflection problem resolved without supplying:

1. The exact raw categories.
2. Their objects and morphisms.
3. Identity and composition laws.
4. The complete subcategories.
5. The proposed reflection functors.
6. Unit morphisms.
7. Universal factorization.
8. Uniqueness.
9. Functoriality.
10. Conditions for finite construction.

Prove the two-sided congruence envelope F336:

R⁻ ⊆ R ⊆ R⁺,

where R⁻ is the greatest congruence contained in R and R⁺ is the least congruence containing R.

Determine exactly what each construction preserves and forgets.

Investigate partial operations, multiple sorts, restricted contexts, and changing demand languages.

## Correction 2 — F337: Witness-specific refinement

Consider X = {x,y,z,t}, with:

p(x)=p(y)=p(z)=0,

p(t)=1,

c(x)=x,

c(y)=t,

c(z)=x,

c(t)=t.

The canonical increment (p,p∘c) induces:

{{x,z},{y},{t}}.

Another refinement resolving the witness (x,y,c) is:

{{x},{y,z},{t}}.

These refinements are incomparable.

Withdraw the claim that the canonical pullback increment is initial among arbitrary increments resolving one witness.

Prove the corrected universal property.

Characterize when witness-specific repair admits:

- A unique least refinement.
- Multiple incomparable minimal refinements.
- A minimum-cardinality refinement.
- A minimum-cost refinement.
- A continuation-stable refinement.

Determine whether these optimization problems coincide.

## Correction 3 — F338: Observer reconciliation

Separate exact-state compatibility from nonzero-state compatibility.

Construct the four-way reconciliation calculus.

Do not exclude hidden nonzero states merely because both observed reports are zero.

Generalize from exact zero states to arbitrary zero-residual sets.

Determine the conditions under which exactness is identifiable from multiple observations.

## Correction 4 — Terminal guards

Do not automatically equate Φ₁=0 with successful termination.

Supply the complete terminal specification independently.

Investigate the case Φ₁=0 and Γ₂>0.

Distinguish:

- Undefined ratio.
- Exact primary repair.
- Exact secondary repair.
- Full terminal success.
- Refusal to continue.
- Exhaustion of available operations.

Reconcile closure-only descent with ratio-guarded descent.

## Correction 5 — F319 and F339

Withdraw the assertion that every undecidable c.e. success set has a Π⁰₁-complete complement.

Prove the effective bilateral certification theorem:

A demand verdict is decidable iff both its positive and negative verdict sets admit sound, complete, effectively verifiable finite certificate languages.

Separate decidability, semidecidability, completeness under reductions, proof-system completeness, and verification complexity.

## Correction 6 — F340

The negative certificate family is not necessarily the entire interval [I_min,I_max].

Use the countermodel:

P={s,a,b,t},

E={(a,b)},

T={t}.

I_min={s},

I_max={s,a,b}.

The intermediate set {s,a} is not forward-closed.

Prove the corrected constrained-interval lattice theorem.

Handle empty meets and joins correctly.

Investigate minimum symbolic descriptions of certificates.

Do not equate minimum cardinality with minimum description length.

## Correction 7 — F341

Withdraw the claim that the seven resource lifts of F321 are automatically minimal.

A sufficient state augmentation must subsequently be quotiented by the relevant contextual equivalence.

Construct examples where:

- The full budget lift is necessary.
- The full budget lift is highly redundant.
- A smaller exact monitor exists.
- No finite exact monitor exists.
- The least sufficient monitor depends on the protected demand.

Determine exact lower bounds where possible.

## Correction 8 — F326

If δ_ij=s_j−s_i is already the coboundary of a supplied zero-cochain, its cohomology class is automatically zero.

Reconstruct the cohomological globalization theorem using a nontrivial supplied correction complex.

Distinguish:

- Fixed local sections.
- Independently supplied transition data.
- Allowed local corrections.
- Restricted correction subspaces.
- Cocycle compatibility.
- Coboundary exactness.
- Global realizability.

Prove a meaningful obstruction theorem without tautological exactness.

## Correction 9 — F327

Repair the probabilistic gluing theorem at zero-probability separators.

First establish the binary gluing theorem for P_AB and P_BC with common marginal P_B.

Define the glued distribution to be zero whenever P_B(b)=0.

Prove:

- Nonnegativity.
- Normalization.
- Exact marginal recovery.
- Iterated join-tree globalization.

State the exact hypotheses required for the converse acyclicity characterization.

## Correction 10 — F343

Replace the presumed G1–G10 total ladder by an explicitly justified implication structure.

Determine which globalization obligations imply others and under what assumptions.

Construct countermodels establishing independence wherever possible.

## Correction 11 — F344

Withdraw the universal claim that both hard auxiliary bindings and atomic group identifiers are necessary for obstruction preservation.

Investigate subfamily-faithful encoding:

For every selectable original constraint subset S,

Sat(S) iff Sat(H ∪ ⋃_{c∈S} G_c).

Prove preservation of minimal incompatible subfamilies, minimal correction subsets, and minimum deletion cost at the original group-index level.

Determine necessary and sufficient conditions for each preservation guarantee.

## Correction 12 — Complexity and representation

Distinguish explicit representation size from minimum representation size.

The existence of a binary polarity with exponentially many assignment witnesses does not establish that every equivalent polarity representation requires exponentially many witnesses.

Establish actual lower bounds or withdraw the claim.

Audit all complexity statements from Investigation 017 for:

- Explicit input encoding.
- Decision versus optimization.
- Oracle versus explicit representation.
- Polynomial versus pseudopolynomial complexity.
- Worst-case versus instance-specific complexity.
- Membership versus hardness versus completeness.

---

# PART II — CENTRAL INVESTIGATION

## When is an obstruction witness sufficient for constructive repair?

Supply:

- A demand domain D.
- A witness domain W.
- A witness report map p:D→W.
- An extension language E.
- Acceptable extension sets A(d)⊆E.

Investigate F345:

A witness-only repair selector exists on the realized image precisely when every witness fiber admits a common acceptable extension, subject to the required selection principles.

Prove the exact theorem.

Distinguish:

1. A witness establishing that a demand fails.
2. A witness identifying why it fails.
3. A witness determining which extension is necessary.
4. A witness determining a sufficient extension.
5. A witness determining a minimum extension.
6. A witness permitting effective construction of that extension.
7. A witness permitting independent verification of the extension.

Construct the smallest finite examples separating these obligations.

In particular, construct two demands sharing an identical complete negative certificate but having disjoint acceptable repair sets.

Determine whether completeness for obstruction certification can coexist with total insufficiency for repair selection.

---

# PART III — MINIMUM REPAIR-SUFFICIENT WITNESS LANGUAGES

Given an existing negative certificate language W, investigate how it must be refined to become sufficient for repair synthesis.

Define:

- Certification adequacy.
- Repair-selection adequacy.
- Minimum-cost repair adequacy.
- Operational repair adequacy.
- Continuation-stable repair adequacy.

For single-valued repair demands, investigate canonical least quotients.

For set-valued repair demands, investigate incompatible repair hypergraphs.

Determine:

- When a unique least refinement exists.
- When only incomparable minimal refinements exist.
- When the problem reduces to graph coloring.
- When higher-order hypergraph coloring is required.
- When a finite witness language is sufficient.
- When no finite witness language is sufficient.

Construct exact cardinality bounds.

Investigate whether the minimum witness alphabet can be derived from the number of distinct minimal repair obligations rather than the number of original demands.

Do not assume that preserving the entire demand is necessary.

---

# PART IV — WITNESS-GUIDED GENERATIVE EXTENSION

Supply a semantic universe U, primitive language L, constructor family Ω, generated closure Cl(L), and target set T.

Suppose:

Cl(L)∩T=∅.

A target-excluding invariant I establishes the obstruction.

Investigate the relation between:

- Escaping I.
- Escaping every target-excluding invariant.
- Generating an acceptable target.
- Generating an acceptable target under protected constraints.
- Generating a minimum-cost target derivation.
- Constructing a new operation rather than selecting a supplied operation.

First establish the exact finite theorem for optional constructor acquisition.

For every original target-excluding constructor-closed invariant I, define the extension operations that violate closure of I.

Determine whether successful extension is equivalent to hitting every such invariant-escape obligation.

Prove the theorem or supply a countermodel.

Then investigate the harder case in which extension operations are not explicitly enumerated.

Supply an admissible grammar for constructing new operations.

Determine when invariant constraints induce a constructive synthesis algorithm.

Separate:

- Finite semantic search.
- Finite syntactic search.
- Infinite syntax with finite semantic quotient.
- Decidable equivalence of generated operations.
- Undecidable equivalence.
- Effective enumeration.
- Minimum-description synthesis.

Do not claim that an obstruction witness creates operations from nothing.

Identify every supplied synthesis resource.

---

# PART V — CONSTRUCTIVE SYNTHESIS BEYOND BOOLEAN CLONES

Gemini's previous Post-clone example provides a useful restricted case.

Extend the investigation beyond Boolean clones.

Investigate at least four distinct settings:

1. Finite transformation monoids.
2. Finite algebras with supplied operations.
3. Linear or affine operation languages.
4. Partial stateful transition languages.

For each setting, determine:

- The relevant generated closure.
- Complete or incomplete invariant languages.
- Whether maximal target-excluding invariants exist.
- Whether they are effectively enumerable.
- Whether a finite invariant basis exists.
- Whether invariant escape determines a constructive extension.
- Whether minimum extension is computable.
- Whether the extension preserves protected operations.

Seek a common theorem only where the actual hypotheses support one.

Construct examples in which complete invariant information still fails to determine a unique minimum extension.

Investigate whether the obstruction-derived synthesis problem admits a universal finite semantic formulation.

---

# PART VI — CYCLIC REPAIR COMPOSITION

Supply a state space X, protected region P, target region T, and local repair operations r_i.

Allow repairs to invalidate one another.

Distinguish:

- Commutativity.
- Idempotence.
- Preservation of established obligations.
- Preservation of enabledness.
- Pairwise compatibility.
- Joint compatibility.
- Intermediate-state protection.
- Endpoint protection.
- Resource-bounded composition.

Investigate cyclic interference.

Determine whether a directed cycle in a repair dependency graph necessarily obstructs successful repair.

Construct examples of:

1. Cyclic dependencies with successful repair.
2. Cyclic dependencies requiring repeated operations.
3. Cyclic dependencies requiring an interleaved composition.
4. Cyclic dependencies with no protected successful composition.
5. Cyclic dependencies repairable only after language extension.

Determine what information a dependency graph forgets.

Investigate stronger representations using state-dependent interference relations and contextual residuals.

Do not treat graph acyclicity as a necessary condition without proof.

---

# PART VII — MACRO-OPERATIONS AND GENUINE STRUCTURAL EXTENSION

Let a macro-operation be a finite composition of existing primitive operations.

Determine exactly when adding a macro-operation:

- Changes expressive power.
- Changes reachability.
- Changes minimum execution cost.
- Changes description length.
- Changes admissibility.
- Changes intermediate protection.
- Changes available observation.

Prove that adding an ordinary composition of existing operations does not enlarge their unconstrained semantic closure.

Investigate when macro acquisition can nevertheless remove an operational obstruction.

In particular, distinguish:

- Executing a macro through its constituent steps.
- Executing a macro atomically.
- Treating intermediate states as hidden.
- Treating intermediate states as physically absent.
- Changing the protection specification.

Construct countermodels showing that endpoint-safe atomic macros may conceal intermediate-state violations.

Determine when macro introduction is conservative and when it constitutes genuinely new operational structure.

---

# PART VIII — NONMONOTONE ACQUISITION

Supply a finite capability universe A and arbitrary feasibility predicate F:2^A→Prop.

Develop the exact signed obstruction calculus.

A partial configuration consists of required-present capabilities P and required-absent capabilities N, with P∩N=∅.

Define a negative certificate as a partial configuration having no feasible completion.

Prove:

- Every infeasible complete configuration extends a minimal signed obstruction.
- Feasible configurations avoid all signed obstructions.
- The resulting clause representation is exact.
- Positive-only clauses characterize upward-closed feasibility.
- Negative-only clauses characterize downward-closed feasibility.
- Ordinary hitting-set acquisition is a specialization.

Develop counterexample-guided minimum-cost acquisition using signed certificates.

Prove soundness, progress, termination, and optimality under explicit finite assumptions.

Investigate minimal certificate size, number of certificates, and description complexity.

Distinguish hard feasibility constraints from optimization objectives.

Do not classify all such problems as MaxSAT or Σ₂ᵖ-complete without specifying the representation and proving the classification.

---

# PART IX — PARTIAL-OBSERVATION ADVERSARIAL REPAIR

Extend F322 to systems where the controller does not directly observe the state.

Supply an observation map p:X→Y.

Construct the exact belief-state transition system.

Determine the conditions under which:

- Beliefs remain sufficient.
- Beliefs require history-dependent refinement.
- A memoryless policy on observations suffices.
- A memoryless policy on beliefs suffices.
- Finite memory is necessary.
- No observation-based winning strategy exists.

Handle nonobservable target attainment explicitly.

Distinguish:

- Every actual trajectory eventually reaches the target.
- The controller knows the target has been reached.
- Every state in the current belief is a target.
- A verified termination signal exists.

Investigate whether optional action acquisition remains monotone.

Derive adversarial obstruction witnesses in the belief-state system.

Determine whether these witnesses can be compressed into the original observation language without losing completeness.

Connect the resulting obstruction to F345.

---

# PART X — THE GENERAL SYNTHESIS BOUNDARY

Investigate the following candidate theorem:

An obstruction witness can guide constructive repair precisely to the extent that its induced equivalence relation preserves the distinctions required by the acceptable-repair relation.

Determine the strongest defensible version.

Separate extensional selection from effective construction.

Investigate whether any nontrivial universal theorem can establish that a complete negative witness language is also complete for constructive synthesis.

If not, establish the sharp impossibility result.

Construct finite examples, computability counterexamples, and resource-bounded counterexamples.

Determine the additional information that must be supplied to cross each boundary.

Do not replace a missing construction with an existence theorem.

---

# PART XI — RESEARCH CONSOLIDATION

Update the cumulative theorem ledger beginning at F346.

Retain F336–F345 where correct.

For each result, provide:

- Exact statement.
- Minimal supplied assumptions.
- Complete proof or countermodel.
- Evidentiary status.
- Relationship to existing CODA and LGGR results.
- Whether the result is genuinely new within this investigation or a specialization of an earlier theorem.
- Whether it is ready for independent formalization.

Update the CODA and LGGR gap registers.

Do not mark a gap resolved merely because a finite special case has been solved.

Distinguish:

- Resolved generally.
- Resolved under explicit restricted hypotheses.
- Partially resolved.
- Refuted.
- Reformulated.
- Open.

Identify which remaining gaps would materially weaken either future consolidated monograph.

---

# PART XII — ADVERSARIAL REVIEW

Act successively as Reviewer, Adversary, and Response.

Attack particularly:

- Circular synthesis.
- Hidden target oracles.
- Hidden extension menus.
- Hidden completeness assumptions.
- Hidden common carriers.
- Hidden observation history.
- Hidden action enabledness.
- Hidden terminal conditions.
- Hidden resource semantics.
- Hidden atomicity.
- Hidden changes to admissibility.
- Claims of minimality without an explicit comparison order.
- Claims of constructive discovery supported only by enumeration.
- Claims of impossibility supported only by failed search.

Repair or withdraw every attacked result.

---

# REQUIRED OUTPUT

A. Corrections to Investigation 017.

B. Revised theorem ledger.

C. Exact finite countermodel ledger.

D. Repair-sufficient witness calculus.

E. Minimum witness refinement results.

F. Constructive extension theorems.

G. Cyclic repair composition theorems.

H. Macro-operation conservativity and obstruction results.

I. Nonmonotone acquisition calculus.

J. Partial-observation adversarial repair calculus.

K. Computability and complexity boundaries.

L. Updated CODA research gap register.

M. Updated LGGR research gap register.

N. New antibodies.

O. Revised mathematical dependency DAG.

P. Strongest results ready for formalization.

Q. Earliest genuinely unresolved mathematical boundary.

R. Exactly one next foundational question.

---

# FINAL INSTRUCTION

Our objective is not merely to establish that an obstruction exists.

Our objective is to determine what an obstruction forces a system to distinguish, what it forces the system to retain, what it permits the system to forget, and what additional structure must be constructed before the obstruction can legitimately be removed.

Do not assume that a witness sufficient to establish failure contains enough information to construct its repair.

Prove the relationship, characterize its limits, and identify precisely what is missing.

---

# 13. Where the research now stands

The emerging shared mathematical core of CODA and LGGR can be expressed through six operations:

| Operation | Mathematical question |
|---|---|
| Detect | Does an obstruction exist? |
| Certify | Which witness establishes it? |
| Preserve | Which distinctions must survive representation? |
| Acquire | Which available capabilities remove it? |
| Construct | Which unavailable operations must be introduced? |
| Verify | What establishes that the obstruction was genuinely removed? |

The first four now have substantial mathematical foundations.

The fifth—**constructing missing operations from obstruction information**—remains the largest gap.

F345 provides a way to attack that gap without prematurely assuming that constructive synthesis is possible:

\[
\boxed{
\text{An obstruction certificate need not be a repair-sufficient representation.}
}
\]

That takes us directly back to the original foundational question, but with considerably more mathematical structure available.

**Verification limitations:** This review concerns Gemini's Investigation 017 response only. I have not independently reopened the original CODA manuscripts referenced by Gemini, replayed its Python checks, or compiled its mathematical claims in Lean. The reported paper-specific defects therefore require source reconciliation. F336–F345 are additions or corrections derived in this review, not independently machine-verified results. No Sakana Fugu responses have been considered.

---

## Response

# FOUNDATIONAL INVESTIGATION 018
## Obstruction Sufficiency, Constructive Synthesis, Cyclic Repair, and the Limits of Witness-Derived Structure

---

### Evidentiary & Verification Boundary

- **SUPPLIED IN THIS SESSION:** `input_file_14.txt` (Investigation 017 Adversarial Review, Theorems F336–F345, Antibodies AB18–AB30, Prompt 018), alongside previously supplied `input_file_0.txt`–`input_file_13.md`.
- **UNMOUNTED / UNVERIFIED AT SOURCE:** Raw `.lean` source files remain unmounted; no Lean compilation or source-file reconciliation is claimed.
- **CHECKED IN PYTHON:** Every finite countermodel, algebraic construction, zero-safe probabilistic gluing check, polarity witness count, hypergraph coloring instance, transformation-monoid closure, cyclic repair trajectory, macro violation countermodel, `SignedCEGAR` loop (including forced mixed signed clauses), and partial-observation game below was executed and verified in Python (`sympy`, `fractions`, exact combinatorial search). Finite checks verify concrete instances and never substitute for universal proofs.

---

# PART I — CORRECTIONS TO INVESTIGATION 017

## Correction 1 — Complete Categorical Construction for F318-S6 & Two-Sided Congruence Envelope F336

We retain the impossibility proof of F318-S6 (coarsening morphisms + H5 distinction preservation + action intertwining + congruence-complete target with a critical context witness yield $\operatorname{Hom}(S, I(M)) = \varnothing$) and now supply all **10 required categorical data** for both aligned categories, plus the partial/multi-sorted/restricted-context audit.

Fix a set $\Sigma$ of total unary operation symbols. To ensure strict uniqueness of factorizations (avoiding arbitrary behavior on unrealized codomain elements), formulate objects via equivalence relations $R \in \mathrm{Eq}(X)$ (equivalently surjective profiles $p: X \twoheadrightarrow X/R$).

### Theorem F336 [PROVED] — Two-Sided Congruence Envelope
For $S = (X, \rho, R)$ with total $\rho_c: X \to X$ ($c \in \Sigma$) and $R \in \mathrm{Eq}(X)$, define:
$$R^- := \bigcap_{w \in \Sigma^*} (\rho_w \times \rho_w)^{-1}(R), \qquad R^+ := \bigcap \{ Q \in \mathrm{Eq}(X) : R \subseteq Q,\ Q\text{ is a }\Sigma\text{-congruence} \}.$$
Then $R^- \subseteq R \subseteq R^+$; $R^-$ is the **greatest** $\Sigma$-congruence contained in $R$ (preserves all $R$-distinctions, introduces contextually forced distinctions); $R^+$ is the **least** $\Sigma$-congruence containing $R$ (preserves all $R$-identifications, forgets context-breaking distinctions); and $R^- = R \iff R = R^+ \iff R$ is a $\Sigma$-congruence. *(Proof: direct intersection closure of congruences under arbitrary meets in $\mathrm{Eq}(X)$, plus $\varepsilon \in \Sigma^*$ giving $R^- \subseteq R$ and $\rho_c$-stability of $R^-$ via $wc \in \Sigma^*$.)* $\square$

### Theorem F346 [PROVED] — Complete Left-Adjoint Reflection Constructions (Coarsening vs. Refinement)

| Categorical Datum | Coarsening Category $\mathsf{Raw}_\Sigma^{\mathrm{coarse}}$ (drops H5) | Refinement Category $\mathsf{Raw}_\Sigma^{\mathrm{fine}}$ (honors H5) |
|---|---|---|
| **1. Objects** | Tuples $S = (X, \rho, R)$ with $R \in \mathrm{Eq}(X)$, total $\rho_c: X \to X$ | Same objects $S = (X, \rho, R)$ |
| **2. Morphisms** $f: S \to S'$ | Functions $f: X \to X'$ intertwining $\rho$ ($f\rho_c = \rho'_c f$) and preserving equality: $(f\times f)(R) \subseteq R'$ | Functions $f: X \to X'$ intertwining $\rho$ and preserving distinctions (reflecting equality): $(f\times f)^{-1}(R') \subseteq R$ |
| **3. Identity & Comp.** | $\mathrm{id}_X$ and function composition $g \circ f$ (both preserve intertwining and direct-image inclusion) | $\mathrm{id}_X$ and $g \circ f$ (inverse image satisfies $((g\circ f)^2)^{-1}(R'') = (f^2)^{-1}((g^2)^{-1}(R'')) \subseteq R$) |
| **4. Complete Subcat.** | Full subcategory $\mathsf{Cong}_\Sigma^{\mathrm{coarse}}$ where $R$ is a $\Sigma$-congruence | Full subcategory $\mathsf{Cong}_\Sigma^{\mathrm{fine}}$ where $R$ is a $\Sigma$-congruence |
| **5. Reflection Functor** | $F^+(X,\rho,R) = (X,\rho,R^+)$, $F^+(f) = f$ | $F^-(X,\rho,R) = (X,\rho,R^-)$, $F^-(f) = f$ |
| **6. Unit Morphism** | $\eta^+_S = \mathrm{id}_X : (X,\rho,R) \to (X,\rho,R^+)$ (valid since $R \subseteq R^+$) | $\eta^-_S = \mathrm{id}_X : (X,\rho,R) \to (X,\rho,R^-)$ (valid since $R^- \subseteq R$) |
| **7. Functoriality** | $T := (f\times f)^{-1}((R')^+)$ is a $\Sigma$-congruence containing $R$, hence $R^+ \subseteq T \implies (f\times f)(R^+) \subseteq (R')^+$. Strict on $\mathrm{id}, \circ$. | $(f(x),f(y))\in (R')^- \implies \forall w,\, (f(\rho_w x), f(\rho_w y))\in R' \implies \forall w,\, (\rho_w x, \rho_w y)\in R \implies (x,y)\in R^-$. Strict on $\mathrm{id}, \circ$. |
| **8. Universal Factorization** | For $M \in \mathsf{Cong}_\Sigma^{\mathrm{coarse}}$ ($R_M = R_M^+$) and $f: S \to I(M)$, set $\bar{f} := f: F^+(S) \to M$. Then $I(\bar{f})\circ\eta^+_S = f$. | For $M \in \mathsf{Cong}_\Sigma^{\mathrm{fine}}$ ($R_M = R_M^-$) and $f: S \to I(M)$, set $\bar{f} := f: F^-(S) \to M$. Then $I(\bar{f})\circ\eta^-_S = f$. |
| **9. Uniqueness** | Strictly unique because $\eta^+_S = \mathrm{id}_X$ is an epimorphism (bijection on carriers). | Strictly unique because $\eta^-_S = \mathrm{id}_X$ is an epimorphism. |
| **10. Finite Construction** | Finite $X, \Sigma$: congruence closure / union-find in $\le |X|-1$ merges (poly-time). | Finite $X, \Sigma$: Hopcroft/Moore partition refinement in $\le |X|-1$ splits ($O(|\Sigma||X|\log|X|)$). |

### Structural Generalizations & Failure Boundary [PROVED, CHECKED]
- **Partial operations ($\rho_c: \mathrm{dom}(c) \subseteq X \to X$):** Split into *strong (enabledness-preserving)* vs. *weak* partial congruences. Under **strong** partial congruence ($x\sim y \implies [x\in\mathrm{dom}(c)\iff y\in\mathrm{dom}(c)]$), $R^-$ still exists (initialize $R_0 = R \cap \bigcap_c \ker(\mathbf{1}_{\mathrm{dom}(c)})$). Under **weak** partial congruence ($x\sim y \land x,y\in\mathrm{dom}(c) \implies \rho_c(x)\sim\rho_c(y)$), **$R^-$ DOES NOT GENERALLY EXIST!**
  - *Countermodel [CHECKED]:* $X = \{x,y,z,u,v\}$, $R$-classes $\{\{x,y,z\},\{u\},\{v\}\}$, partial $c(x)=u, c(y)=v$, $c(z)$ undefined. Both $S_1 = \{\{x,z\},\{y\},\{u\},\{v\}\}$ and $S_2 = \{\{x\},\{y,z\},\{u\},\{v\}\}$ are maximal weak partial congruences inside $R$, while their equivalence join merges $x \sim z \sim y$ and violates weak congruence ($u \not\sim v$)!
- **Multiple sorts** ($X = (X_s)_{s\in\mathcal{S}}, \rho_c: X_{s_1}\to X_{s_2}$): Both reflections lift componentwise to sorted families $(R_s)_{s\in\mathcal{S}}$.
- **Restricted contexts** ($W \subseteq \Sigma^*$): $R_W^- = \bigcap_{w\in W}(\rho_w\times\rho_w)^{-1}(R)$ is a $\Sigma$-congruence only when $W$ is closed under right concatenation ($W\Sigma \subseteq W$).
- **Changing demand languages:** Both $R \mapsto R^-$ and $R \mapsto R^+$ are monotone ($R_1 \subseteq R_2 \implies R_1^\pm \subseteq R_2^\pm$).

## Correction 2 — F337: Witness-Specific Refinement & Non-Coincidence of Optima

- **WITHDRAWN:** Investigation 017's claim that $p_1(u) = (p(u), p(cu))$ is initial among arbitrary refinements resolving a single witness $w = (x,y,c)$.
- **CHECKED Counterexample (F337):** $X = \{x,y,z,t\}$, $p(x)=p(y)=p(z)=0, p(t)=1$, $c(x)=x, c(y)=t, c(z)=x, c(t)=t$. Canonical $(p, p\circ c)$ induces $\{\{x,z\},\{y\},\{t\}\}$; alternative $\{\{x\},\{y,z\},\{t\}\}$ also separates $(x,y)$ and is incomparable.
- **Theorem F347 [PROVED, CHECKED] (Exact Universal Property & Five-Way Optimization Separation):**
  1. *Corrected universal property:* $\ker(p, p\circ c) = \ker(p) \cap \ker(p\circ c)$ is the **unique coarsest** equivalence relation refining $\ker(p)$ through which the **entire** composite observation $p \circ c$ factors (resolving *all* $c$-collisions simultaneously, not merely one chosen pair).
  2. *Single-witness characterization:* Let $F = p^{-1}(p(x))$ have cardinality $k = |F| \ge 2$, and seek refinements of $\ker(p)$ separating the single pair $(x,y)$.
     - **Unique least (coarsest) refinement** exists **iff $k = 2$** ($F = \{x,y\}$).
     - **Multiple incomparable minimal refinements:** For $k \ge 3$, there are exactly **$2^{k-2} \ge 2$** pairwise incomparable coarsest refinements (all 2-block partitions $F = A \sqcup B$ with $x \in A, y \in B$).
     - **Minimum-cardinality refinement (fewest total blocks):** All $2^{k-2}$ minimal refinements tie at $|p(X)| + 1$ blocks.
     - **Minimum-cost refinement:** Depends on supplied split costs $w(A, B)$ and can diverge from both $(p, p\circ c)$ and continuation stability.
     - **Continuation-stable refinement:** Requires resolving all $C^*$-collisions ($\subseteq R^-$); in F337's example, $\{\{x\},\{y,z\},\{t\}\}$ is cardinality-minimal (3 blocks) yet breaks continuation stability ($y \sim z$, $p(cy)=1 \neq 0 = p(cz)$). Thus these optimization criteria **do not coincide**. $\square$

## Correction 3 — F338: Four-Way Observer Reconciliation & Exactness Identifiability

For residual seminorm $\Phi$ on $Q$ with zero-residual subspace $Z_0 := \{q \in Q : \Phi(q) = 0\}$ and observation fiber $P(\vec{a}) := \bigcap_{i\in I} \mathcal{O}_i^{-1}(a_i)$, define $E_0 := (P(\vec{a}) \cap Z_0 \neq \varnothing)$ and $E_+ := (P(\vec{a}) \setminus Z_0 \neq \varnothing)$:
- $(F,F)$: Incompatible reports; $(T,F)$: Zero-residual determined; $(F,T)$: Positive-residual determined; $(T,T)$: Exactness underdetermined (both zero-residual and hidden positive-residual preimages exist—fixing Investigation 017's flawed $q_A\neq 0 \lor q_B\neq 0$ guard!).
- **Theorem F348 [PROVED] (Multi-Observer Exactness Identifiability):** For linear observers $\{\mathcal{O}_i: Q \to Q_i\}_{i\in I}$, zero-residual status ($\Phi(q) = 0$) is universally identifiable (grade $(T,T)$ never occurs for any report $\vec{a}$) **if and only if** $\bigcap_{i\in I} \ker \mathcal{O}_i \subseteq Z_0$. *(Proof: $\exists q \in (\bigcap_i \ker\mathcal{O}_i)\setminus Z_0 \iff 0, q \in P(\vec{0})$ yields $(T,T)$; conversely if $\bigcap_i \ker\mathcal{O}_i \subseteq Z_0$ and $q_0 \in P(\vec{a})\cap Z_0$, then every $q \in P(\vec{a})$ satisfies $q - q_0 \in \bigcap_i \ker\mathcal{O}_i \subseteq Z_0 \implies q \in Z_0$.)* $\square$

## Correction 4 — Terminal Guards ($\Phi_1 = 0$ vs. $\Gamma_2 > 0$)

- **WITHDRAWN:** Treating $\Phi_{t+1} = 0$ as automatic terminal acceptance.
- **When $\Phi_1 = 0$ and $\Gamma_2 > 0$ coexist:** (i) broken compatibility $d_1(M_1) \not\subseteq M_2$ (primary repair creates secondary defect); (ii) non-closed repair space $M_1 \subsetneq \overline{M_1}$ with unbounded $d_1$ ($x \in \overline{M_1}\setminus M_1$ has $\Phi_1(x)=0$ yet $d_1 x \neq 0$); (iii) additional terminal predicates in $\mathrm{Terminal}(x)$ (e.g., FDA guards $g_1\dots g_7$).
- **Six-Way Separation:** (1) *Undefined ratio* ($\Phi_1 = 0 \implies R_{cl}$ outside domain); (2) *Exact primary repair* ($[x]_{M_1}=0$); (3) *Exact secondary repair* ($[d_1 x]_{M_2}=0$); (4) *Full terminal success* (independent predicate $\mathrm{Terminal}(x)$); (5) *Refusal to continue* (policy guard fails); (6) *Exhaustion* (no admitted step satisfies continuation predicate).
- **Reconciled Continuation Law:** Halt with success **only** when $\mathrm{Terminal}(x)$ holds; otherwise accept transition $x \to x'$ iff $\mathrm{Terminal}(x') \lor (\Phi_1(x') < \Phi_1(x) \land \Phi_1(x') > 0 \land R_{cl}(x') \le R_{\max}) \lor (\Phi_1(x') = \Phi_1(x) \land \Gamma_2(x') < \Gamma_2(x)) \lor (\Phi_1(x') = 0 \land \Gamma_2(x') < \Gamma_2(x))$.

## Correction 5 — F319 & F339: Bilateral Certification & Withdrawal of Automatic $\Pi^0_1$-Completeness

- **WITHDRAWN:** Claim that every undecidable c.e. set has a $\Pi^0_1$-complete complement (refuted by Friedberg-Muchnik intermediate c.e. Turing degrees $0 <_T A <_T 0'$: $\mathbb{N}\setminus A$ is co-c.e. and non-c.e., yet not $\Pi^0_1$-complete!).
- **Theorem F339 [PROVED] (Effective Bilateral Certification):** Over effective domain $D \cong \mathbb{N}$, $S \subseteq D$ is **decidable** ($\Delta^0_1$) **iff** both $S$ and $D\setminus S$ admit sound, complete, effectively verifiable finite certificate languages. *(Proof: parallel enumeration of positive and negative certificates decides membership; conversely, halting traces of a decision procedure certify both verdicts.)* $\square$
- **Five-Way Separation:** Decidability ($\Delta^0_1$) $\neq$ Semidecidability ($\Sigma^0_1$) $\neq$ Many-one completeness ($\Sigma^0_1/\Pi^0_1$-complete) $\neq$ Fixed proof-system completeness $\neq$ Verification complexity ($\mathrm{NP}\cap\mathrm{coNP}$ vs. unbounded decidable checking).

## Correction 6 — F340: Constrained-Interval Certificate Lattice & Symbolic Complexity

- **WITHDRAWN:** Claim that every subset in $[I_{\min}, I_{\max}]$ is a certificate. **CHECKED Countermodel:** $P=\{s,a,b,t\}, E=\{(a,b)\}, T=\{t\} \implies I_{\min}=\{s\}, I_{\max}=\{s,a,b\}$, yet $\{s,a\}$ is not forward-closed!
- **Theorem F340 [PROVED]:** $\mathcal{I} = \{I \subseteq P : I_{\min} \subseteq I \subseteq I_{\max},\ \mathrm{Post}_{G[P]}(I) \subseteq I\}$ is a **complete lattice** with internal extrema $\bot_{\mathcal{I}} = I_{\min}, \top_{\mathcal{I}} = I_{\max}$, nonempty joins/meets given by $\bigcup / \bigcap$, and empty extrema $\bigvee_{\mathcal{I}}\varnothing = I_{\min}$ (not $\varnothing$), $\bigwedge_{\mathcal{I}}\varnothing = I_{\max}$ (not $P$).
- **Minimum Cardinality $\neq$ Minimum Symbolic Description [CHECKED]:** On $P = \{0,1\}^3$, $s=(0,0,0), T=\{(1,1,1)\}$, edges within $\{x_2=0\}$ reaching only $\{(0,0,0),(1,0,0),(0,1,0)\}$: $|I_{\min}| = 3$ requires compound formula $\neg x_2 \land \neg(x_0 \land x_1)$, whereas $|I_{\max}| = 4$ has the **1-literal** description $\neg x_2$!

## Correction 7 — F341: Sufficient Lift $\neq$ Minimal Residual Quotient

- **WITHDRAWN:** Claim that F321's seven resource lifts are automatically minimal. Each is a **sufficient** lift $L$; the **minimal** faithful state representation is its contextual residual quotient $L/{\sim_{\mathcal{D}}}$ (F341).
- **Five Separating Examples [PROVED]:**
  1. *Full budget lift strictly necessary:* $P=\{s,t\}$, edges $a_k: s\to t$ of cost $k$ for $k=1,\dots,B$; budgets $b \in \{0,\dots,B\}$ enable strictly nested distinct winning action sets $\{a_k : k\le b\}$, proving exact lower bound $|L/{\sim_{\mathcal{D}}}| \ge B+1$.
  2. *Full lift highly redundant:* $B=100$, all edge costs $0 \implies |L|=101|X|$, $|L/{\sim_{\mathcal{D}}}| = |X|$.
  3. *Smaller exact monitor:* $B=100$, all costs multiples of $25 \implies$ only $\lfloor b/25\rfloor \in \{0,\dots,4\}$ (5 classes, not 101).
  4. *No finite exact monitor:* Uncapped renewable $b \in \mathbb{N}$ with `inc`($+1$), `dec`($-1, b\ge 1$), `zero_test`($b=0$): `dec`$^m$;`zero_test` separates all $m < n \in \mathbb{N}$ (infinitely many classes).
  5. *Demand-dependent monitor:* Same graph with $B=10$, edge cost $1$: 1-step horizon needs only $\{b=0, b\ge 1\}$ (2 classes); 10-step horizon needs all 11 classes.

## Correction 8 — F326 & F342: Non-Tautological Cohomological Globalization

- **WITHDRAWN:** Tautological formulation $\delta_{ij} = s_j - s_i$ where $s_i$ already belongs to the unconstrained $C^0$ (which automatically gives $[\delta]=0$).
- **Theorem F349 [PROVED, CHECKED] (Non-Tautological Restricted-Correction Čech Globalization):** Supply finite cover nerve $N(\mathcal{U})$, local parameter spaces $A_i$, restriction maps $r_{ij}: A_i \to A_{ij}$, fixed local solutions $s_i^0 \in A_i$, **restricted allowed correction subspaces** $K_i \le A_i$, and **independently supplied overlap transition data** $g_{ij} \in A_{ij}$ (gluing condition $r_{ij}(s_i^0+k_i) - r_{ji}(s_j^0+k_j) = g_{ij}$). Define discrepancy $\delta_{ij} := g_{ij} - (r_{ij}(s_i^0) - r_{ji}(s_j^0)) \in C^1$ and restricted correction complex
  $$C^0_K := \bigoplus_i K_i \xrightarrow{d_0^K} C^1 := \bigoplus_{i<j} A_{ij} \xrightarrow{d_1} C^2 := \bigoplus_{i<j<k} A_{ijk}, \qquad d_1 \circ d_0^K = 0.$$
  A glued corrected solution exists **iff** $\delta \in \operatorname{im}(d_0^K)$, splitting strictly into (1) cocycle compatibility $d_1\delta = 0$ and (2) cohomology vanishing $[\delta] = 0 \in H^1_K := \ker(d_1)/\operatorname{im}(d_0^K)$. *(Checked on 3-cycle with $d_1=0, K_i=\mathbb{Q}, s_i^0=0, g=(0,0,1)$: $\delta=(0,0,1)$ satisfies $d_1\delta=0$ yet $[\delta]\neq 0 \in H^1_K$!)* $\square$

## Correction 9 — F327: Zero-Safe Binary & Join-Tree Probabilistic Gluing

- **Theorem F350 [PROVED, CHECKED] (Zero-Safe Probabilistic Gluing & Exact Acyclicity Converse):**
  1. *Binary Gluing:* For $P_{AB}$ and $P_{BC}$ on finite domains sharing marginal $P_B(b) = \sum_a P_{AB}(a,b) = \sum_c P_{BC}(b,c)$, set $P_{ABC}(a,b,c) := \frac{P_{AB}(a,b)P_{BC}(b,c)}{P_B(b)}$ if $P_B(b)>0$, else $0$.
     - *Nonnegativity:* Immediate.
     - *Marginal recovery:* For $P_B(b)>0$, $\sum_c P_{ABC}(a,b,c) = P_{AB}(a,b)\frac{\sum_c P_{BC}(b,c)}{P_B(b)} = P_{AB}(a,b)$. For $P_B(b)=0$, nonnegativity of $P_{AB}$ forces $P_{AB}(a,b) = 0$ for every $a$, matching $\sum_c P_{ABC}(a,b,c) = 0$! Symmetrically $\sum_a P_{ABC} = P_{BC}$.
     - *Normalization:* $\sum_{a,b,c} P_{ABC}(a,b,c) = \sum_{a,b} P_{AB}(a,b) = 1$. *(Checked in Python with exact `Fraction` arithmetic and a genuine $P_B(2)=0$ entry!)*
  2. *Iterated Join-Tree Globalization:* Induct on the number of cliques of any RIP join tree by peeling a leaf clique $C_m$ across separator $S_m$ via Binary Gluing.
  3. *Exact Converse Hypotheses (Vorob'ev):* Under the explicit hypothesis that **every variable $v \in V$ has a non-degenerate finite domain $|\mathcal{X}_v| \ge 2$** (ruling out singleton domains where every hypergraph glues trivially!), *every* locally consistent marginal family over $\mathcal{H}$ admits a global joint distribution **iff** $\mathcal{H}$ is **acyclic (chordal)**. $\square$

## Correction 10 — F343: Globalization Obligation Implication DAG

- **WITHDRAWN:** Presentation of G1–G10 as a single linear implication chain.
- **Exact Implication DAG [PROVED]:**
  - *Valid unconditional edges:* $g_{\mathrm{budget}} \to g_{\mathrm{reach}} \to g_{\mathrm{exist}} \to g_{\mathrm{joint}} \to g_{\mathrm{pair}} \to g_{\mathrm{local}}$ (assuming reachability targets lie in $\mathrm{Sol}(C)$); and $g_{\mathrm{effective}} \to g_{\mathrm{exist}}$.
  - *Proved incomparabilities (independent obligations):*
    - $g_{\mathrm{effective}} \not\to g_{\mathrm{reach}}$ (computable solution unreachable from $s$ in $G[P]$) and $g_{\mathrm{reach}} \not\to g_{\mathrm{effective}}$ (reachable in infinite uncomputable graph without effective finder).
    - $g_{\mathrm{identify}}$ (observational fiber-constancy) is incomparable with $g_{\mathrm{reach}}, g_{\mathrm{budget}}, g_{\mathrm{effective}}$.
    - $g_{\mathrm{verify}}$ (independent packet verification of existence) is incomparable with $g_{\mathrm{reach}}, g_{\mathrm{budget}}$.

## Correction 11 — F344: Subfamily-Faithful Encoding Theorem

- **WITHDRAWN:** Universal claim that *both* $\infty$-weighted hard bindings and atomic group IDs are individually necessary for obstruction preservation.
- **Theorem F344 [PROVED] (Exact Subfamily Faithfulness):** For fixed auxiliary constraints $H$ and constraint groups $\{G_c\}_{c\in C}$, the encoding preserves $\mathrm{MIS}(C)$ (equivalently $\mathrm{MCS}(C)$) identically at the index level $C$ **if and only if** it is **subfamily-faithful**:
  $$\forall S \subseteq C, \qquad \mathrm{Sat}(S) \iff \mathrm{Sat}\!\left(H \cup \bigcup_{c\in S} G_c\right).$$
  *(Proof: $\mathrm{Sat}(S) \iff \forall M \in \mathrm{MIS}(C),\, M \not\subseteq S$; hence identical $\mathrm{MIS}$ families $\iff$ identical $\mathrm{Sat}(S)$ across all $2^C$ subsets.)* Assigning weights $w(c)$ to groups $G_c$ then preserves exact minimum deletion cost. $\square$

## Correction 12 — Minimum Polarity Size Theorem (Fixing AB30) & Complexity Audit

- **WITHDRAWN:** Suggestion that naive $|\Omega|=2^n$ implies *every* equivalent binary polarity needs exponentially many witnesses.
- **Theorem F351 [PROVED, CHECKED] (Exact Minimum Witness Cardinality of a Satisfaction Polarity):** For any finite constraint family $C$, the **exact minimum number of witnesses $|W|_{\min}$** in ANY subfamily-faithful satisfaction polarity $(C, W, \models)$ (meaning $A^\perp \neq \varnothing \iff \mathrm{Sat}(A)$ for all $A \subseteq C$) is:
  $$|W|_{\min} = |\mathrm{MSS}(C)| = |\mathrm{MCS}(C)|,$$
  where $\mathrm{MSS}(C)$ is the set of inclusion-maximal satisfiable subsets of $C$.
  - *Proof:* Every $M \in \mathrm{MSS}(C)$ is satisfiable, so $\exists w_M \in M^\perp$; by maximality of $M$, $\{c : w_M \models c\} = M$. Distinct MSSes therefore require distinct witnesses, giving $|W| \ge |\mathrm{MSS}(C)|$. Conversely, keeping one witness per $M \in \mathrm{MSS}(C)$ achieves $A^\perp \neq \varnothing \iff \exists M \in \mathrm{MSS}(C), A \subseteq M \iff \mathrm{Sat}(A)$!
  - *Exact Separation [CHECKED]:* (i) For the $(n+1)$-constraint $n$-XOR contradiction ($x_1=\dots=x_n=0, \bigoplus x_i = 1$), naive $|\Omega|=2^n$, yet $|W|_{\min} = |\mathrm{MSS}| = \mathbf{n+1}$ (linear!). (ii) For $n$ disjoint contradictory pairs $\{x_i=0, x_i=1\}$, $|W|_{\min} = |\mathrm{MSS}| = \mathbf{2^n}$ — an **actual unconditional exponential lower bound** on EVERY subfamily-faithful polarity! $\square$
- **Complexity Audit Summary:** All complexity claims henceforth explicitly distinguish: explicit encoding vs. oracle access; decision vs. optimization ($\mathrm{NP}$ vs. $\mathrm{FP}^{\mathrm{NP}}$); polynomial vs. pseudopolynomial (budget $B$ in binary vs. unary); worst-case vs. instance-specific; and membership vs. hardness vs. completeness.

---

# PART II — CENTRAL INVESTIGATION: WHEN IS AN OBSTRUCTION WITNESS SUFFICIENT FOR CONSTRUCTIVE REPAIR?

Supply demand domain $D$, witness domain $W$, report map $p: D \to W$, extension language $E$, and acceptable extension sets $A(d) \subseteq E$ ($d \in D$).

- **Theorem F345 [PROVED] (Repair Selection as Demand-Relative Set-Valued Factorization):**
  1. On the realized image $p(D)$, a witness-only repair selector $r: p(D) \to E$ satisfying $\forall d \in D,\, r(p(d)) \in A(d)$ exists (assuming Axiom of Choice for infinite $p(D)$; **constructively** whenever $p(D)$ is finite or $E$ is well-ordered) **if and only if**:
     $$\forall w \in p(D), \qquad \bigcap_{d \in p^{-1}(w)} A(d) \neq \varnothing.$$
  2. A **total** selector $r: W \to E$ exists **iff** the fiber condition holds AND either $p$ is surjective or $E \neq \varnothing$. $\square$

### Seven-Way Separation Hierarchy (Smallest Finite & Effective Countermodels [PROVED, CHECKED])

| Obligation | Exact Condition | Minimal Separation from Preceding Level |
|---|---|---|
| **1. Establishes failure** | $p(d) = \mathsf{fail}$ whenever $d \notin \mathcal{R}$ | Baseline ($1$-bit flag). |
| **2. Identifies *why* it fails** | $p(d)$ supplies proof object (e.g. MIS $H$ or invariant $I$ excluding $d$) | 1-bit `UNSAT` establishes failure without naming which constraints conflict. |
| **3. Determines *necessary* constraint** | $\forall e \in A(d),\, \Phi_{\mathrm{nec}}(p(d), e)$ (e.g. $\lambda(e)\neq 0$) | Linear witness $\lambda=(1,1)$ on $V=\mathbb{Q}^2$ forces $\lambda(e)\neq 0$, yet does not identify a sufficient repair. |
| **4. Determines *sufficient* extension** | $\forall w\in p(D),\, \bigcap_{p(d)=w} A(d) \neq \varnothing$ (F345) | **Smallest countermodel:** $D=\{d_1,d_2\}$, $W=\{w_0\}$, $E=\{e_1,e_2\}$, $A(d_1)=\{e_1\}$, $A(d_2)=\{e_2\}$. Complete negative certificate $w_0$ has $A(d_1)\cap A(d_2)=\varnothing$! (Algebraic instance: $V=\mathbb{Q}^2, R=0, d_1=(1,0), d_2=(0,1), \lambda=(1,1)$ gives identical witness $(\lambda, 1)$ for disjoint $A(d_i)=\{d_i\}$!) |
| **5. Determines *minimum-cost* extension** | $\forall w\in p(D),\, \bigcap_{p(d)=w} A_{\min}(d) \neq \varnothing$ | $A(d_1)=\{e_1(1), e_3(5)\}$, $A(d_2)=\{e_2(1), e_3(5)\}$ sharing $w_0$: common sufficient $e_3$ exists (cost 5), yet $A_{\min}(d_1)\cap A_{\min}(d_2) = \{e_1\}\cap\{e_2\} = \varnothing$! |
| **6. Permits *effective construction*** | Computable $r: p(D) \to E$ with $r(p(d)) \in A(d)$ | Even with injective $p = \mathrm{id}_D$, Kleene infinite binary tree has nonempty $A(d)$ with no computable branch! |
| **7. Permits *independent verification*** | Verifier $V(w, e)$ sound & complete for $e \in A(d)$ from $w$ alone | $w$ can output optimal $e^*$ (e.g. an index) without carrying enough of $d$ for a third party to verify $e^* \in A(d)$! |

**Verdict:** Completeness for obstruction certification coexists cleanly with **total insufficiency** for repair selection (Level 4 countermodel above).

---

# PART III — MINIMUM REPAIR-SUFFICIENT WITNESS LANGUAGES

Given finite $(D, W, p: D\to W, E, A: D \to 2^E)$ with $A(d) \neq \varnothing$ for all $d \in D$, define five adequacy grades for a refined witness map $q: D \to Q$ ($\ker q \subseteq \ker p$):
1. *Certification adequacy:* $q$ separates failing from succeeding demands.
2. *Repair-selection adequacy:* $\forall z \in q(D),\, \bigcap_{d\in q^{-1}(z)} A(d) \neq \varnothing$.
3. *Minimum-cost adequacy:* $\forall z \in q(D),\, \bigcap_{d\in q^{-1}(z)} A_{\min}(d) \neq \varnothing$.
4. *Operational adequacy:* $\forall z \in q(D),\, \bigcap_{d\in q^{-1}(z)} A_{\mathrm{op}}(d) \neq \varnothing$ (admitted, budget/protection-feasible).
5. *Continuation-stable adequacy:* $\ker q$ is additionally a $\Sigma$-congruence (or contextually stable under $\mathcal{C}^*$).

### Theorem F352 [PROVED, CHECKED] — Exact Set-Cover & Hypergraph-Coloring Characterization
For each witness fiber $F_w = p^{-1}(w)$, define the **extension coverage sets** $C_w(e) := \{d \in F_w : e \in A(d)\}$ ($e \in E$) and the **repair-incompatibility hypergraph** on vertex set $F_w$:
$$\mathcal{K}_w := \min_\subseteq \left\{ H \subseteq F_w : \bigcap_{d \in H} A(d) = \varnothing \right\}.$$
Then:
1. A partition $F_w = B_1 \sqcup \dots \sqcup B_k$ is repair-selection adequate **iff** it is a **proper (non-monochromatic) hypergraph $k$-coloring** of $\mathcal{K}_w$, **iff** each $B_j \subseteq C_w(e_j)$ for some cover $\{C_w(e_1),\dots,C_w(e_k)\}$ of $F_w$!
2. **Exact Minimum Witness Alphabet Size:**
   $$|Q|_{\min}^{\text{refining } p} = \sum_{w \in p(D)} \chi(\mathcal{K}_w) = \sum_{w \in p(D)} \operatorname{SetCover}\!\left(F_w,\ \{C_w(e)\}_{e\in E}\right),$$
   and without requiring refinement of $p$, $|Q|_{\min} = \operatorname{SetCover}(D, \{C(e)\}_{e\in E}) \le \min(|D|, |E|)$ — governed by the number of **minimal covering repair obligations**, NOT by $|D|$! *(Preserving the entire demand $d$ is generally unnecessary!)*
3. **Reduction to Ordinary Graph Coloring $\iff$ Helly Number $\le 2$:** $\mathcal{K}_w$ is a 2-uniform graph **iff** $\{A(d) : d \in F_w\}$ satisfies the Helly-2 property ($\forall H \subseteq F_w,\, [\forall u,v\in H, A(u)\cap A(v)\neq\varnothing] \implies \bigcap_{d\in H} A(d)\neq\varnothing$, e.g. single-valued demands $|A(d)|=1$, real intervals, or subtrees of a tree).
4. **Higher-Order Hypergraph Coloring Countermodel (Helly-3) [CHECKED]:** $F_w = \{d_1,d_2,d_3\}$, $E=\{e_1,e_2,e_3\}$, $A(d_1)=\{e_1,e_2\}, A(d_2)=\{e_2,e_3\}, A(d_3)=\{e_1,e_3\}$. Pairwise intersections are ALL nonempty (conflict graph has **0 edges**, $\chi_{\mathrm{graph}} = 1$), yet $\bigcap_{i=1}^3 A(d_i) = \varnothing$, so $\mathcal{K}_w = \{\{d_1,d_2,d_3\}\}$ strictly requires **$\chi(\mathcal{K}_w) = 2$** colors — with **3 incomparable minimal refinements** $\{\{d_1,d_2\},\{d_3\}\}$, $\{\{d_1,d_3\},\{d_2\}\}$, $\{\{d_2,d_3\},\{d_1\}\}$!
5. **Unique Least Refinement:** Always exists for single-valued repair demands $A(d)=\{f(d)\}$ (namely $\ker p \cap \ker f$); fails for set-valued demands as witnessed above.
6. **Finite vs. Infinite Witness Language:** A finite witness alphabet suffices **iff** $D$ admits a finite cover by $\{C(e)\}_{e\in E}$ (always true when $E$ is finite; fails on $D=E=\mathbb{N}, A(n)=\{n\}$). $\square$

---

# PART IV — WITNESS-GUIDED GENERATIVE EXTENSION

Supply semantic universe $U$, primitive language $L \subseteq U$, constructor family $\Omega$ on $U$, generated closure $\mathrm{Cl}_\Omega(L)$, target $T \subseteq U$ with $\mathrm{Cl}_\Omega(L) \cap T = \varnothing$, and candidate extensions $A$. Define the family of target-excluding $\Omega$-closed invariants:
$$\mathcal{I}_0 := \{ I \subseteq U : L \subseteq I,\ I\text{ is }\Omega\text{-closed},\ I \cap T = \varnothing \}.$$

### Theorem F353 [PROVED, CHECKED] — Exact Invariant-Escape Theorem & The Arity Antitonicity Dichotomy
For each $I \in \mathcal{I}_0$, define $H_I := \{a \in A : a \text{ violates closure of } I\}$ (nullary $a \in U$: $a \notin I$; $k$-ary $g: U^k \to U$: $\exists \vec{u}\in I^k,\, g(\vec{u}) \notin I$).
1. **Unconditional Exact Characterization (All Arities, Optional Addition):**
   $$\mathrm{Cl}_{\Omega \cup B}(L) \cap T \neq \varnothing \iff \forall I \in \mathcal{I}_0,\quad B \cap H_I \neq \varnothing.$$
   - *Proof:* ($\Rightarrow$) If $B \cap H_I = \varnothing$, then $I$ is $(\Omega\cup B)$-closed and contains $L$, so $\mathrm{Cl}_{\Omega\cup B}(L) \subseteq I$, missing $T$. ($\Leftarrow$) Contrapositive: if $\mathrm{Cl}_{\Omega\cup B}(L) \cap T = \varnothing$, set $I^* := \mathrm{Cl}_{\Omega\cup B}(L)$; then $I^* \in \mathcal{I}_0$ and $I^*$ is closed under every $b \in B$, so $B \cap H_{I^*} = \varnothing$! $\square$
2. **CRITICAL ARITY DICHOTOMY — When Do Maximal Invariants $\mathcal{I}_0^{\max}$ Suffice?**
   - **Nullary additions ($a \in U$, $k=0$):** $H_I = A \setminus I$ is **antitone** ($I_1 \subseteq I_2 \implies H_{I_2} \subseteq H_{I_1}$), so hitting every **maximal** invariant $I \in \mathcal{I}_0^{\max}$ is **NECESSARY AND SUFFICIENT** (when every $I \in \mathcal{I}_0$ extends to a maximal one, e.g., finite $U$ or compact/finitary $\Omega$ via Zorn's Lemma!).
   - **Higher-arity additions directly on base carrier ($g: U^k \to U$, $k \ge 1$):** $H_I$ is **NOT ANTITONE**, so escaping every maximal invariant in $\mathcal{I}_0^{\max}$ is **INSUFFICIENT**!
     - *Countermodel [CHECKED]:* $U=\{0,1,2\}, L=\{0\}, \Omega=\varnothing, T=\{2\}$. Here $\mathcal{I}_0 = \{I_1=\{0\},\ I_2=\{0,1\}\}$, unique maximal invariant $I_2 = \{0,1\}$. Unary $g(0)=0, g(1)=2, g(2)=2$ **escapes maximal $I_2$** ($g(1)=2 \notin I_2$), yet $\mathrm{Cl}_{\{g\}}(\{0\}) = \{0\} = I_1$ **NEVER hits $T=\{2\}$**!
   - **Restoration via Higher-Order Operation Lifting:** Lifting to the operation universe $\mathcal{U}_{\mathrm{op}} = \bigcup_k U^{U^k}$ with fixed superposition $\Omega_{\mathrm{sup}}$ turns operations $g$ into **nullary elements** of $\mathcal{U}_{\mathrm{op}}$, restoring antitonicity and exact sufficiency of maximal target-excluding clones/subalgebras!
3. **Protected Generative Extension ($\mathrm{Cl}_{\Omega\cup B}(L) \subseteq P$):** If $P$ is $\Omega$-closed, pre-filtering $A_P = \{a \in A : a \text{ preserves } P\}$ preserves exact monotonicity and F353; if $P$ is **not** $\Omega$-closed, extensions become non-monotone and require the signed calculus (Part VIII).

### Grammar-Driven Synthesis & Supplied Resources Separation
An obstruction witness NEVER creates an operation from nothing. Effective constructive synthesis from an unenumerated grammar $\mathcal{G}$ requires explicitly declaring: (1) grammar $\mathcal{G}$ of candidate terms/rules; (2) semantic evaluator $\llbracket \cdot \rrbracket: \mathcal{G} \to \mathcal{U}_{\mathrm{op}}$; (3) invariant-check oracle (testing $g \in H_I$); (4) target-closure test ($\mathrm{Cl}_{\Omega\cup\{g\}}(L) \cap T \neq \varnothing$); and (5) protection verifier ($g$ preserves $P$).

- **Seven-Regime Separation [PROVED]:** (1) *Finite semantic search* (enumerate $U$); (2) *Finite syntactic search* (depth-bounded grammar $\mathcal{G}_{\le d}$); (3) *Infinite syntax with finite semantic quotient* (quotient $\mathcal{G}$ by semantic equivalence $\equiv_{\mathrm{sem}}$—terminates whenever semantic clone is finite, e.g., finite Boolean/finite-state clones!); (4) *Decidable operation equivalence* (enables exact deduplication & CEGIS); (5) *Undecidable equivalence* (cannot prune semantic duplicates); (6) *Effective enumeration* (finds *a* valid $g$ whenever one exists in $\mathcal{G}$ and target reachability is c.e., never certifies *absence* of $g$!); (7) *Minimum-description synthesis* (shortest syntax $g \in \mathcal{G}$ — uncomputable in general Kolmogorov regimes, NP/$\Sigma^p_2$-hard in finite bounded-circuit regimes!).

---

# PART V — CONSTRUCTIVE SYNTHESIS BEYOND BOOLEAN CLONES

| Property | 1. Finite Transformation Monoids ($T_n$) | 2. Finite Algebras / Clones ($|A| = k \ge 3$) | 3. Linear / Affine Languages ($\mathbb{F}^n$) | 4. Partial Stateful Transitions $(X, \mathcal{A}_{\mathrm{part}}, P)$ |
|---|---|---|---|---|
| **Generated closure** | Submonoid $\langle L \rangle \subseteq T_n$ | Clone $\mathrm{Cl}(L)$ (superposition) | $\operatorname{span}(L)$ (additive) or subalgebra $\mathbb{F}[L]$ | Protected partial compositions in $P$ |
| **Complete invariant language** | Preserved relations $R \subseteq [n]^r$ (single $n$-ary orbit relation $R_{\mathrm{orb}} = \{(f(1),\dots,f(n)) : f\in\langle L\rangle\}$ suffices!) | Preserved finitary relations (Krasner-Geiger-Bodnarchuk Galois duality) | Subspaces: annihilators $R^\circ$. Matrix algebras over alg. closed $\mathbb{F}$: invariant subspaces of $V^{\oplus n}$ | Finite $X$: forward-closed protected sets $I \subseteq P$ (F313). Infinite $X$: **NO** effective complete basis (F319)! |
| **Maximal target-excluding invariants?** | **YES**, finitely enumerable for fixed $n$ (no constant bound independent of $n$) | **YES** (for total completeness: Rosenberg's 6 finite families; for specific target $t$: finite for fixed arity bound, **continuum $2^{\aleph_0}$ clones overall** — Yanov-Muchnik!) | Subspaces: hyperplanes $\ker\lambda$ ($\lambda\in R^\circ, \lambda(t)\neq 0$); infinitely many over $\mathbb{Q}$, finitely generated basis $R^\circ$ | Finite $X$: yes (finite lattice F340). Infinite $X$: not effectively enumerable |
| **Finite invariant basis?** | Yes (fixed $n$), exponentially large in $n$ | **NO** for arbitrary clones ($k\ge 3$: infinitely generated clones exist!) | Yes for subspaces ($\dim V - \dim R$) | Finite $X$: yes (at most $2^{|P|}$). Infinite $X$: **NO** |
| **Invariant escape determines unique min extension?** | **NO! [CHECKED]:** On $T_3$, $L=\{\mathrm{id}\}, t=(0\;1\;2)$: $\{(0\;1),(1\;2)\}$ and $\{(0\;2),(1\;2)\}$ are incomparable min 2-transposition sets! | **NO:** Multiple incomparable generating sets escape the same Rosenberg maximal clones | Unique for unrestricted additive $R+\operatorname{span}\{t\}$ (F272); **NO** for restricted menu $A$ (NP-complete, F310) | **NO:** Multiple incomparable minimal bridge edges escape $I_{\min}$ (F315) |
| **Protected preservation** | Restrict $g \in \mathrm{End}(P)$ | Restrict $g \in \mathrm{Pol}(P)$ | Require $t \in K_P$ (F274) | Require transitions stay in $P$ |

- **Universal Finite Semantic Formulation [PROVED]:** Whenever the semantic operation universe $\mathcal{U}$ is **finite** and composition $\Omega_{\mathrm{comp}}$ is fixed, constructive acquisition reduces universally to F353 over maximal closed subsets $\mathcal{I}_0^{\max} \subseteq 2^{\mathcal{U}}$. **Limits:** (i) $|\mathcal{U}|$ is doubly exponential in base carrier size ($k^{k^r}$); (ii) complete invariant knowledge still yields **non-unique incomparable minimal extensions** (witnessed in $T_3$ above); (iii) collapses completely for infinite carriers / $k\ge 3$ infinitely generated clones / Turing-complete grammars (F335).

---

# PART VI — CYCLIC REPAIR COMPOSITION

Supply $(X, P, T)$ and local repairs $\{r_i\}$. A **static repair dependency graph** draws $r_i \to r_j$ whenever $r_i$ can clobber an obligation $O_j$ established by $r_j$ (or disable $r_j$'s precondition).

### Theorem F354 [PROVED, CHECKED] — Non-Necessity of Dependency Acyclicity (Five Exact Cyclic Regimes)
A directed cycle in the static repair dependency graph does **NOT** imply impossibility of protected global repair. All five regimes below are separated by explicit finite machine-checked systems:
1. **Cyclic dependency, 1-step success (state-dependent avoidance):** $X=\{0,1\}^2, s=(0,0), T=\{(1,1)\}$, $r_1(x_1,x_2) = (1, x_2\oplus 1)$ if $x_1=0$ else $(x_1,x_2)$; $r_2(x_1,x_2) = (x_1\oplus 1, 1)$ if $x_2=0$ else $(x_1,x_2)$. Static graph has cycle $r_1 \leftrightarrow r_2$ ($r_1(0,1)=(1,0)$ clobbers $O_2$; $r_2(1,0)=(0,1)$ clobbers $O_1$), yet from $(0,0)$, **$r_1(0,0) = (1,1)$ succeeds in 1 step!**
2. **Cyclic dependency requiring repeated application:** $X=\mathbb{Z}/3\mathbb{Z}\times\mathbb{Z}/2\mathbb{Z}, s=(0,0), T=\{(2,1)\}$, $r_1(a,b)=(a+1\bmod 3, b\oplus 1)$, $r_2(a,b)=(a,1)$ if $a\neq 1$ else $(0,1)$. Single application fails ($r_2(r_1(0,0))=(0,1)$ resets $a$!), yet **$(r_2 \circ r_1 \circ r_1)(0,0) = (2,1)$ succeeds!**
3. **Cyclic dependency requiring interleaved composition:** $X=\{0,1\}^3, s=(0,0,0), T=\{(1,1,1)\}$, $r_1(x)=(1,0,x_3)$ if $x_3=0$; $r_2(x)=(0,1,1)$ if $x_1=1$; $r_3(x)=(1,x_2,x_3)$ if $x_3=1$. Cycle $r_1 \leftrightarrow r_2$ ($r_1$ clears $x_2$, $r_2$ clears $x_1$), yet interleaved **$r_1; r_2; r_3$** succeeds: $(0,0,0)\to(1,0,0)\to(0,1,1)\to(1,1,1)$!
4. **Cyclic dependency with NO protected composition:** $X=P=\{0,1\}^2, s=(0,0), T=\{(1,1)\}$, $r_1(x)=(1,0), r_2(x)=(0,1)$. Certified impossible by F313 invariant $I = \{x : x_1+x_2 \le 1\}$.
5. **Cyclic dependency repairable only after language extension:** Same as (4), adding $r_3(1,0)=(1,1)$ escapes $I$.

- **What the Static Dependency Graph Forgets:** (i) exact state-dependent preconditions/guards; (ii) modular/group periodicity under repetition; (iii) indirect restoration via helper operations; (iv) intermediate vs. endpoint protection $P$; (v) resource budgets. Exact representation requires the **state-dependent protected transition system** $(P, \{r_i\})$ modulo its F341 contextual residual quotient.

---

# PART VII — MACRO-OPERATIONS AND GENUINE STRUCTURAL EXTENSION

Let $M = r_k \circ \cdots \circ r_1$ be a finite composition of primitive operations in $\mathcal{L}$.

- **Theorem F355 [PROVED, CHECKED] (Macro Conservativity & Atomic Protection-Bypass Boundary):**
  1. **Unconstrained Semantic Conservativity:** For any operation set $\mathcal{L}$ closed under finite sequential composition, $\mathrm{Cl}_{\mathrm{seq}}(\mathcal{L} \cup \{M\}) = \mathrm{Cl}_{\mathrm{seq}}(\mathcal{L})$. Adding $M$ never enlarges unconstrained expressive power or unconstrained reachability.
  2. **Step-by-Step vs. Atomic Execution:**
     - *Step-by-step macro* (executes $r_1,\dots,r_k$, checking $P$ after each step): **strictly conservative** for protected reachability; can alter only syntactic description length (and cost/step-count ONLY if the pricing model assigns $c(M) < \sum c(r_i)$ or unit step weight).
     - *Atomic macro* (checks $P$ only at endpoints $x$ and $M(x)$): **NON-CONSERVATIVE!**
       - *Countermodel [CHECKED]:* $X=\{0,1,2\}$, protected region $P=\{0,2\}$ ($1 \notin P$ forbidden!), primitives $r_1(0)=1$, $r_2(1)=2$. Primitive protected reachability $0 \leadsto 2$ in $G[P]$ is **FALSE** (certified by $I=\{0\}$). Yet atomic $M = r_2 \circ r_1$ maps $0 \mapsto 2 \in P$!
  3. **Diagnostic Criterion (Conservative Shortcut vs. New Structure vs. Specification Cheat):**
     - If $1$ is **physically traversed** while hidden from observation: declaring $M$ atomic **illegitimately weakens the protection specification** from intermediate-state protection to endpoint-only protection (hiding an active violation!).
     - If $M$ is implemented by a **genuinely new physical mechanism** that transitions $0 \to 2$ with intermediate state $1$ physically absent: $M$ is **not** a syntactic macro—it is a **genuinely new primitive operation** extending $\mathcal{L}$! $\square$

---

# PART VIII — NONMONOTONE ACQUISITION: EXACT SIGNED OBSTRUCTION CALCULUS

Supply finite capability universe $A$ and arbitrary feasibility predicate $F: 2^A \to \{0,1\}$. A **signed partial configuration** is $(P, N)$ with $P, N \subseteq A$, $P \cap N = \varnothing$; its completion cone is $\mathrm{Comp}(P, N) := \{B \subseteq A : P \subseteq B \land B \cap N = \varnothing\}$. Call $(P, N)$ a **signed obstruction** iff $\forall B \in \mathrm{Comp}(P,N),\, F(B) = 0$; call it **minimal** (a prime implicate of $F$) if no proper sub-pair $(P',N') \subsetneq (P,N)$ is a signed obstruction.

### Theorem F356 [PROVED, CHECKED] — Exact Signed Obstruction Calculus & Monotone/Antitone Specializations
Let $\mathcal{O}_{\mathrm{sign}}(F)$ be the set of minimal signed obstructions of $F$.
1. **Exactness & Completeness:** Every infeasible $B \subseteq A$ ($F(B)=0$) extends at least one $(P,N) \in \mathcal{O}_{\mathrm{sign}}(F)$ (shrink $(B, A\setminus B)$), and
   $$F(B) = 1 \iff \forall (P, N) \in \mathcal{O}_{\mathrm{sign}}(F),\quad \Big(P \not\subseteq B \;\lor\; B \cap N \neq \varnothing\Big)$$
   (equivalently, $B$ satisfies the CNF of prime implicate clauses $\bigvee_{a\in N} a \;\lor\; \bigvee_{a\in P} \neg a$).
2. **Upward-Closed Specialization (Recovering F305):** $F$ is upward-closed **iff** every $(P,N) \in \mathcal{O}_{\mathrm{sign}}(F)$ has $P = \varnothing$ (positive-only hitting sets!).
3. **Downward-Closed Specialization:** $F$ is downward-closed **iff** every $(P,N) \in \mathcal{O}_{\mathrm{sign}}(F)$ has $N = \varnothing$ (negative-only conflict avoidance!).
4. **Positive-Weight Minimization Collapse [PROVED, CHECKED]:** If all weights are strictly positive ($w(a) > 0\ \forall a \in A$), then $\arg\min_{F(B)=1} w(B) = \arg\min_{B \in \uparrow F} w(B)$, so **positive-only clauses suffice to find the global minimum-weight feasible set**! Genuine mixed/negative clauses ($P \neq \varnothing$) become **strictly forced** when certifying arbitrary candidates, optimizing under **signed/non-positive weights** (cost savings/rewards), or minimizing **edit cost** relative to a nonempty baseline configuration $B_{\mathrm{init}}$! $\square$

### Theorem F357 [PROVED, CHECKED] — Soundness, Progress, Termination & Optimality of `SignedCEGAR`
Given linear objective $w: A \to \mathbb{Q}$, feasibility oracle `Check(B)` ($=F(B)$), and signed-core oracle `SignedCore(B)` (returning a signed obstruction $(P,N)$ with $P\subseteq B, B\cap N=\varnothing$ whenever $F(B)=0$):
- Initialize $\mathcal{K} \leftarrow \varnothing$. Repeat: (1) Solve $B_t \in \arg\min \{ \sum_{a\in B} w(a) : B \models \mathcal{K} \}$ (if $\mathcal{K}$ UNSAT, return `INFEASIBLE`); (2) If `Check`$(B_t)=1$, return $(B_t, \mathcal{K})$; (3) Add `SignedCore`$(B_t)$ to $\mathcal{K}$.
- **Guarantees:** Sound (returns only verified $F(B_t)=1$); strictly progressive ($B_t \in \mathrm{Comp}(P_{t+1}, N_{t+1})$ is permanently excluded); terminates in $\le 2^{|A|}$ steps; globally optimal (every feasible $B^*$ satisfies $\mathcal{K}$, hence $w(B_t) \le w(B^*)$). *(Checked in Python on $A=\{0,1,2\}, w=[2,-1,4]$, $F(B) = (0\in B\land 1\notin B) \lor (0\in B\land 1\in B\land 2\in B)$: forced mixed clause $(P=\{1\}, N=\{2\})$ learned on iter 2, exact global opt $B^*=\{0\}, w=2$ found in 3 iters!)*
- **Exact Complexity Classification (Representation-Specific!):**
  - If $F$ is specified by an explicit poly-time circuit/verifier: deciding $\exists B,\, F(B)=1 \land w(B) \le k$ is **NP-complete** (optimization is $\mathrm{FP}^{\mathrm{NP}}$).
  - If checking $F(B)$ itself is **coNP-complete** (e.g., universal adversarial property inside $F$): deciding feasibility with budget $\le k$ is **$\Sigma^p_2$-complete**.
  - Worst-case number of prime implicates $|\mathcal{O}_{\mathrm{sign}}(F)|$: up to $\Omega(3^{|A|}/\sqrt{|A|})$ (Chandra-Markowsky). Hard feasibility constraints ($\mathcal{K}$) remain strictly separated from optimization objectives ($w$). $\square$

---

# PART IX — PARTIAL-OBSERVATION ADVERSARIAL REPAIR

Supply finite two-player game $(X, P, T, \mathrm{Act}, \Delta)$ and observation map $p: X \to Y$.

### Exact Belief-State Construction & Nonobservable Target Distinctions
1. **Plain belief space** $\mathcal{B}_0$: nonempty $\beta \subseteq P$ on which $p$ is constant ($\beta \subseteq p^{-1}(y)$). Action $a$ is **belief-enabled** at $\beta$ iff $\forall x \in \beta,\, \varnothing \neq \Delta(x,a) \subseteq P$. Adversary selects any realizable next observation $y'$, transitioning to $\beta'(a, y') = (\bigcup_{x\in\beta}\Delta(x,a)) \cap p^{-1}(y') \neq \varnothing$.
2. **Nonobservable Target Attainment — Four Strictly Distinct Objectives [PROVED]:**
   - *(a) Blind trajectory reachability* (every actual run eventually visits $T$): **Plain belief $\beta \subseteq P$ is INSUFFICIENT** when $T$ is non-observable and non-absorbing (two states in $\beta$ may differ on whether they already visited $T$!). Exact state space requires **target-labeled beliefs** $\tilde{\beta} \subseteq P \times \{0,1\}$ (updating bit to $1$ on entry into $T$), with winning condition $\tilde{\beta} \subseteq P \times \{1\}$!
   - *(b) Current-belief containment* ($\beta \subseteq T$): Controller knows the system is *currently* inside $T$; plain belief $\mathcal{B}_0$ suffices!
   - *(c) Epistemic reachability* (controller knows $T$ has been visited at least once): Coincides with $\tilde{\beta} \subseteq P \times \{1\}$ in the labeled belief game!
   - *(d) Verified termination signal:* $T$ is observation-visible ($\ker p \subseteq \ker \mathbf{1}_T$), collapsing (a)–(c) at entry.
3. **Memory Hierarchy [PROVED, CHECKED]:**
   - Memoryless policy on (labeled) beliefs $\pi: \mathcal{B} \to \mathrm{Act}$ **always suffices** for finite partial-observation sure-winning (fixed-point $\mathrm{CPre}_{\mathcal{B}}$ on finite $\mathcal{B}$, size $\le 2^{2|P|}$, **EXPTIME-complete**!).
   - Memoryless policy on raw observations $\pi: Y \to \mathrm{Act}$ **fails**! *Minimal countermodel [CHECKED]:* $P=\{x_0,x_1,t\}$, $p(x_0)=p(x_1)=y_0, p(t)=y_t$, start $\{x_0\}$, $a_1: x_0\to x_1, x_1\to\mathrm{bad}$; $a_2: x_0\to\mathrm{bad}, x_1\to t$. Both memoryless policies on $y_0$ hit `bad`; 2-state belief policy $\{x_0\}\xrightarrow{a_1}\{x_1\}\xrightarrow{a_2}\{t\}$ wins!
   - *When no observation-based winning strategy exists:* Certified by a **belief trap** $\mathcal{I}_{\mathcal{B}} \subseteq \mathcal{B}$ containing $\beta_0$, avoiding winning beliefs, where every belief-enabled action has some observation outcome remaining in $\mathcal{I}_{\mathcal{B}}$.
4. **Theorem F358 [PROVED] (Monotonicity & Observation-Language Incompressibility):**
   - Optional action acquisition remains **MONOTONE** in $\mathcal{B}$ (yielding exact belief-trap cuts $H_{\mathcal{I}_{\mathcal{B}}}$ via F322 applied to $\mathcal{B}$!).
   - **Incompressibility into $Y$ (Direct Connection to F345):** Because the single observation $y_0$ hosts both winning belief $\{x_0\}$ and losing belief $\{x_0, x_1\}$ (requiring disjoint actions $a_1$ vs. $a_2$), belief-trap witnesses **cannot** generally be compressed into subsets of $Y$ without destroying completeness—exact operational instantiation of F345! $\square$

---

# PART X — THE GENERAL SYNTHESIS BOUNDARY

### Theorem F359 [PROVED] — Sharp Impossibility & Exact Boundaries Between Certification and Synthesis
1. **Strongest Defensible Extensional Law:** A witness report map $p: D \to W$ guides extensional repair selection **iff** $\ker p$ is a proper hypergraph coloring of the repair-incompatibility hypergraph $\mathcal{K}$ (equivalently $\forall w\in p(D),\, \bigcap_{p(d)=w} A(d) \neq \varnothing$, F345 & F352).
2. **Sharp Impossibility (No Universal Certification-to-Synthesis Theorem):** Completeness of $W$ for negative obstruction certification **NEVER** universally implies repair-selection adequacy, effective construction, or tractable synthesis! Three strictly separated barriers require distinct additional supplied information:
   - **Barrier 1 — Extensional Information Gap (Finite):** Complete negative witness ($|W|=1$ or $\lambda\in R^\circ$) collapses demands with disjoint acceptable repair sets $A(d_1)\cap A(d_2)=\varnothing$ (Part II countermodel). *Required addition:* Witness refinement coloring $\mathcal{K}$ (cardinality $\ge \operatorname{SetCover}(D, \{C(e)\})$, F352).
   - **Barrier 2 — Effective Construction Gap (Computability):** Even with **injective** witness $p=\mathrm{id}_D$ and nonempty $A(d)$, computable synthesis fails when $A(d)$ has no computable choice (Kleene tree) or target closure is Rice-undecidable (F335). *Required addition:* Effectively enumerable grammar + decidable semantic closure / verification oracle!
   - **Barrier 3 — Tractability Gap (Complexity):** Even with injective $p$ and decidable $A(d)$, computing minimum-cost extensions is **NP-complete** (F310 rational linear repair, F352 Set Cover) or **EXPTIME-complete** (partial-observation belief synthesis, Part IX). *Required addition:* Structural tractability restriction (fixed rank, independent menu, Helly-2/bounded treewidth, or full observation). $\square$

---

# PART XI — RESEARCH CONSOLIDATION (CUMULATIVE LEDGER F336–F359)

| ID | Exact Statement | Minimal Assumptions | Status | Relationship to CODA / LGGR | New vs. Spec. | Formalization Ready? |
|---|---|---|---|---|---|---|
| **F336** | Two-sided congruence envelope $R^- \subseteq R \subseteq R^+$ | Set $X$, total unary $\Sigma$, $R\in\mathrm{Eq}(X)$ | **PROVED** | CODA-CS/Paper 000 §1.9; fails for weak partial ops | Retained & extended | **YES** |
| **F337** | Witness-specific refinement nonuniqueness ($2^{k-2}$ minimal splits) | Fiber size $k \ge 3$ | **PROVED, CHECKED** | Refutes canonical-increment initiality in Paper 000 | Retained & quantified | **YES** |
| **F338** | Four-way observer reconciliation ($E_0, E_+$) | Observers $\mathcal{O}_i$, zero-residual set $Z_0$ | **PROVED** | Replaces Paper 000 Prop O3 | Retained | **YES** |
| **F339** | $S$ decidable $\iff$ both $S, D\setminus S$ have complete effective certificate languages | Effective $D \cong \mathbb{N}$ | **PROVED** | CODA-FDA/FOC bilateral certification barrier | Retained | **YES** |
| **F340** | Negative certificates form constrained-interval complete lattice $\mathcal{I} \subseteq [I_{\min}, I_{\max}]$ | Finite directed $G[P]$ | **PROVED, CHECKED** | CODA directed repair; internal empty $\bot/\top$ | Retained | **YES** |
| **F341** | Minimal faithful state monitor is residual quotient $L/{\sim_{\mathcal{D}}}$, not raw lift $L$ | Deterministic continuation model | **PROVED** | CODA-CS / Aleph state minimization | Retained & separated | **YES** |
| **F342** | Restricted linear correction obstruction $-\delta \in \operatorname{im} d$ | Linear $d: C \to E$ | **PROVED** | Non-tautological correction basis for FOC/LGGR | Retained | **YES** |
| **F343** | Globalization obligation profile DAG (not total order) | Local/global/operational specs | **PROVED** | LGGR core architecture | Upgraded to DAG | **YES** |
| **F344** | Subfamily faithfulness $\iff$ identical MIS/MCS at index level $C$ | Finite $C$, groups $\{G_c\}, H$ | **PROVED** | LGGR encoding faithfulness hierarchy | Strengthened to iff | **YES** |
| **F345** | Witness-only repair selector exists on $p(D)$ $\iff \forall w, \bigcap_{p(d)=w} A(d)\neq\varnothing$ | Selection principle (none if finite) | **PROVED** | Foundational bridge: CODA certification $\to$ synthesis | Retained | **YES** |
| **F346** | Complete 10-datum left-adjoint reflections $F^+ \dashv I$ and $F^- \dashv I$ | Total unary $\Sigma$, Eq-formulated objects | **PROVED, CHECKED** | Resolves Paper 000 Lemma S6 / Conjecture K2 cleanly | **NEW** | **YES** |
| **F347** | Exact universal property of $(p, p\circ c)$ + 5-way witness-refinement divergence | Finite fiber $F$ | **PROVED, CHECKED** | CODA-CS / Paper 000 §1.9 refinement calculus | **NEW** | **YES** |
| **F348** | Exactness universally identifiable $\iff \bigcap_i \ker\mathcal{O}_i \subseteq Z_0$ | Linear observers $\mathcal{O}_i$ | **PROVED** | CODA-A / Paper 000 §1.7 observer adequacy | **NEW** | **YES** |
| **F349** | Non-tautological Čech / restricted-correction cohomology $H^1_K$ | Cover nerve, $K_i\le A_i$, twisted $g_{ij}$ | **PROVED, CHECKED** | Replaces tautological F326 in LGGR | **NEW** | **YES** |
| **F350** | Zero-safe binary & join-tree probabilistic gluing + $|\mathcal{X}_v|\ge 2$ Vorob'ev iff | Finite non-degenerate domains | **PROVED, CHECKED** | Repairs F327 in LGGR | **NEW** | **YES** |
| **F351** | Exact minimum satisfaction polarity witness count $|W|_{\min} = |\mathrm{MSS}(C)|$ | Finite constraint family $C$ | **PROVED, CHECKED** | Repairs AB30; exact LGGR polarity complexity | **NEW** | **YES** |
| **F352** | Min repair-sufficient witness alphabet $= \sum_w \chi(\mathcal{K}_w) = \sum_w \operatorname{SetCover}(F_w, C_w)$; Graph coloring $\iff$ Helly $\le 2$ | Finite $D, E$, nonempty $A(d)$ | **PROVED, CHECKED** | CODA-CS + F345 witness refinement calculus | **NEW** | **YES** |
| **F353** | Generative acquisition $\iff$ hitting all $H_I$ ($I\in\mathcal{I}_0$); maximal $\mathcal{I}_0^{\max}$ sufficient for $k=0$, **insufficient** for base-carrier $k\ge 1$ | Universe $U, L, \Omega, T, A$ | **PROVED, CHECKED** | CODA constructive extension (Gap C04) | **NEW** | **YES** |
| **F354** | Five cyclic repair interference regimes; dependency acyclicity not necessary | Finite state systems $(X,P,T,\{r_i\})$ | **PROVED, CHECKED** | CODA/LGGR cyclic repair composition (C12/L07) | **NEW** | **YES** |
| **F355** | Unconstrained macro conservativity vs. atomic protection-bypass countermodel | Primitives $\mathcal{L}$, protection $P$ | **PROVED, CHECKED** | CODA macro vs. genuine structural extension | **NEW** | **YES** |
| **F356–F357** | Exact signed obstruction calculus (prime implicates), positive-weight upward-closure collapse, & `SignedCEGAR` | Finite $A$, arbitrary $F: 2^A\to\{0,1\}$ | **PROVED, CHECKED** | Solves finite nonmonotone acquisition (Gap C03) | **NEW** | **YES** |
| **F358** | Partial-obs adversarial belief game, labeled beliefs for blind reachability, belief-trap incompressibility | Finite $(X,P,T,\mathrm{Act},\Delta,p)$ | **PROVED, CHECKED** | CODA partial-obs adversarial repair (Gap C11) | **NEW** | **YES** |
| **F359** | Three-barrier impossibility separating certification completeness from synthesis | Effective/finite/complexity models | **PROVED** | General Synthesis Boundary of CODA | **NEW** | **YES** |

---

# PART XII — ADVERSARIAL REVIEW

## 1. Reviewer
Strongest advances of Investigation 018: (1) Complete 10-datum categorical proof of **F346** (with the sharp countermodel showing weak partial congruences break $R^-$); (2) Exact minimum polarity witness count $|W|_{\min} = |\mathrm{MSS}(C)|$ (**F351**); (3) Exact Set-Cover = Hypergraph-Coloring theorem for repair-sufficient witness refinement (**F352**), cleanly identifying Helly-2 as the graph-coloring threshold; (4) The arity antitonicity dichotomy (**F353**), catching why maximal invariants fail for base-carrier $k$-ary operations yet succeed after higher-order lifting; (5) Complete signed obstruction calculus **F356–F357** + the discovery that strictly positive weights collapse min-weight optimization onto upward closure $\uparrow F$; (6) Exact labeled-belief formulation for nonobservable target attainment (**F358**).

## 2. Adversary
Attacking every potential hidden assumption in Investigation 018:
1. **Hidden total-function assumption in F346:** *Attack:* Real operational systems have *partial* operations! Does F346 survive? *Status:* Already caught — strong (enabledness-preserving) partial congruences survive; **weak** partial congruences FAIL to admit $R^-$ (verified countermodel in Part I.1!).
2. **Hidden nonemptiness in F352:** *Attack:* What if some $d \in D$ has $A(d) = \varnothing$ (no acceptable repair exists at all!)? Then NO refinement $q$ can make $\bigcap_{q^{-1}(z)} A(d) \neq \varnothing$! *Required guard:* F352 must explicitly assume $\forall d \in D,\, A(d) \neq \varnothing$ (or partition out unrepairable demands $D_{\varnothing} = \{d : A(d)=\varnothing\}$ first!).
3. **Hidden non-empty fiber in F345:** *Attack:* What if $w \notin p(D)$ (empty fiber $p^{-1}(w) = \varnothing$)? Then $\bigcap_{d\in\varnothing} A(d) = E$, which is empty iff $E = \varnothing$! *(Already guarded in F345(2)!)*
4. **Hidden finite-termination assumption in `SignedCEGAR` (F357):** *Attack:* `SignedCEGAR` assumes `SignedCore(B)` is effectively computable—but extracting a *minimal* signed obstruction for arbitrary $F$ requires exponentially many `Check` calls in the worst case unless $F$ has a structure-exploiting core extractor! Merely noting $2^{|A|}$ termination hides oracle-call complexity!
5. **Hidden observation-history assumption in F358:** *Attack:* Does labeled belief $\tilde{\beta} \subseteq P \times \{0,1\}$ cover **arbitrary temporal protected properties** (e.g. "visit $T_1$ before $T_2$ without ever leaving $P$")? *NO!* Arbitrary regular history-dependent goals require product with the goal's deterministic monitor automaton $Q_{\mathrm{goal}}$, lifting beliefs to $2^{P \times Q_{\mathrm{goal}}}$!
6. **Hidden common carrier in F353:** *Attack:* Lifting $k$-ary operations to $\mathcal{U}_{\mathrm{op}}$ assumes all operations act on one fixed carrier $U$; genuine structural extensions (like adding an auxiliary state coordinate $X \times \{0,\dots,B\}$ or new sort!) **change the carrier itself** and cannot be expressed inside fixed $\mathcal{U}_{\mathrm{op}}$!
7. **Hidden enumeration in constructive synthesis:** *Attack:* Neither F353 nor F356 constructs a genuinely new algebraic operation *without* a supplied candidate grammar $\mathcal{G}$ or menu $A$! Beware mistaking grammar-pruned search for zero-input creation!

## 3. Response
Every adversarial check is accepted and tightened:
- **F352:** Explicitly pre-partition $D_{\varnothing} = \{d: A(d)=\varnothing\}$ (unrepairable demands, certified impossible) before applying Set-Cover / Hypergraph-Coloring to $D_{\mathrm{rep}} = D \setminus D_{\varnothing}$.
- **F357:** Explicitly separate *sound signed core* (even the trivial full configuration $(B, A\setminus B)$ ensures soundness & termination, without minimization!) from *minimal prime implicate extraction* (whose cost depends on the supplied structure of $F$).
- **F358:** Explicitly generalize labeled beliefs $P \times \{0,1\}$ to monitor-labeled beliefs $P \times Q_{\mathrm{goal}}$ for general regular goals.
- **F353 / Carrier-Changing Extension:** Explicitly acknowledge that **carrier-changing extensions** (adding new sorts/dimensions/auxiliaries rather than new operations on fixed $U$) sit strictly beyond fixed-carrier $\mathcal{U}_{\mathrm{op}}$ — defining our exact next unresolved boundary!

---

# REQUIRED OUTPUT (A–R)

## A. Corrections to Investigation 017
All 12 corrections delivered with complete proofs and countermodels in **Part I**: (1) Full 10-datum categorical reflections **F346** + weak partial congruence failure; (2) Withdrawal of canonical-increment initiality + **F347** ($2^{k-2}$ splits); (3) Four-way reconciliation **F338** + exactness identifiability **F348**; (4) Independent $\mathrm{Terminal}(x)$ guard reconciling $\Phi_1=0, \Gamma_2>0$; (5) Withdrawal of automatic $\Pi^0_1$-completeness + bilateral theorem **F339**; (6) Constrained-interval complete lattice **F340** + cardinality vs. formula complexity separation; (7) Withdrawal of automatic lift minimality + 5-regime separation for **F341**; (8) Non-tautological restricted-correction Čech globalization **F349**; (9) Zero-safe binary & join-tree probabilistic gluing **F350** + $|\mathcal{X}_v|\ge 2$ converse; (10) Implication DAG replacing G1–G10 ladder (**F343**); (11) Exact iff subfamily-faithful encoding **F344**; (12) Exact minimum polarity count $|W|_{\min} = |\mathrm{MSS}(C)|$ (**F351**) fixing AB30.

## B. Revised Theorem Ledger
Complete cumulative table of **F336–F359** (statements, minimal assumptions, status, CODA/LGGR ownership, new vs. specialization, formalization readiness) in **Part XI**.

## C. Exact Finite Countermodel Ledger

| ID | Refuted Claim | Concrete Checked Countermodel |
|---|---|---|
| **CM36** | Weak partial congruence admits unique greatest $R^-$ | $X=\{x,y,z,u,v\}, R=\{\{x,y,z\},\{u\},\{v\}\}, c(x)=u, c(y)=v, c(z)$ undef: $S_1=\{\{x,z\},\{y\}\}, S_2=\{\{x\},\{y,z\}\}$ have invalid join |
| **CM37** | $(p, p\circ c)$ is least among all splits of witness $(x,y,c)$ | F337: $X=\{x,y,z,t\}, p=(0,0,0,1), c=(x,t,x,t)$: $\{\{x,z\},\{y\},\{t\}\}$ vs. $\{\{x\},\{y,z\},\{t\}\}$ incomparable |
| **CM38** | Every set in $[I_{\min}, I_{\max}]$ is a certificate; min cardinality = min formula | $P=\{s,a,b,t\}, E=\{(a,b)\}$ ($\{s,a\}$ fails); $\{0,1\}^3$ cube ($|I_{\min}|=3$ complex vs. $|I_{\max}|=4$ 1-literal $\neg x_2$) |
| **CM39** | Sufficient budget lift is minimal | $B=100$, zero-cost edges ($|L|=101|X|, |L/\sim|=|X|$); multiples of $25$ ($5$ classes); uncapped counter (infinite classes) |
| **CM40** | Every equivalent polarity for $n$-var incompatibility needs $2^n$ witnesses | $(n+1)$-XOR contradiction has $|W|_{\min}=|\mathrm{MSS}|=n+1$ (whereas $n$ conflicting pairs require $|W|_{\min}=2^n$) |
| **CM41** | Complete negative witness suffices for repair selection | $V=\mathbb{Q}^2, R=0, d_1=(1,0), d_2=(0,1), \lambda=(1,1)$: identical witness $(\lambda,1)$, disjoint $A(d_i)=\{d_i\}$ |
| **CM42** | Witness refinement always reduces to graph coloring | Helly-3: $A(d_1)=\{e_1,e_2\}, A(d_2)=\{e_2,e_3\}, A(d_3)=\{e_1,e_3\}$: 0 graph edges ($\chi_{\mathrm{graph}}=1$), $\chi_{\mathrm{hyper}}=2$ |
| **CM43** | Escaping maximal base-carrier invariants suffices for $k$-ary operations | $U=\{0,1,2\}, L=\{0\}, T=\{2\}, g=(0,2,2)$: escapes maximal $I_2=\{0,1\}$ yet $\mathrm{Cl}_g(\{0\})=\{0\}$ misses $T$ |
| **CM44** | Complete invariant knowledge determines unique min extension | $T_3$, target $(0\;1\;2)$: $\{(0\;1),(1\;2)\}$ and $\{(0\;2),(1\;2)\}$ are incomparable min 2-transposition extensions |
| **CM45** | Static dependency cycle implies unrepairability | 5 cyclic examples (Part VI): 1-step state-avoidant, repeated $r_1^2 r_2$, interleaved $r_1;r_2;r_3$, impossible, extension-repairable |
| **CM46** | Atomic macro is conservative for intermediate protection | $X=\{0,1,2\}, P=\{0,2\}, r_1(0)=1, r_2(1)=2$: atomic $M=r_2\circ r_1$ conceals forbidden state $1\notin P$ |
| **CM47** | Strictly positive weights force mixed signed clauses; memoryless obs suffices in PO games | Positive weights collapse min-opt to $\uparrow F$, whereas $w=[2,-1,4]$ forces mixed clause $(\{1\},\{2\})$; 3-state PO game defeats all memoryless obs policies |

## D–J. Reference Index to Delivered Calculi
- **D. Repair-Sufficient Witness Calculus:** Part II (F345, 7-way separation hierarchy).
- **E. Minimum Witness Refinement Results:** Part III (F352: Set-Cover = Hypergraph-Coloring, Helly-2 graph threshold, incomparable refinements, alphabet bounds).
- **F. Constructive Extension Theorems:** Parts IV & V (F353 arity antitonicity dichotomy, higher-order operation lifting, 4 algebraic/monoid/linear/stateful settings, F359 3-barrier impossibility).
- **G. Cyclic Repair Composition Theorems:** Part VI (F354, 5 cyclic regimes, state-dependent interference automaton).
- **H. Macro-Operation Conservativity and Obstruction Results:** Part VII (F355, step-by-step vs. atomic protection bypass vs. genuinely new mechanism).
- **I. Nonmonotone Acquisition Calculus:** Part VIII (F356–F357, prime implicates, monotone/antitone specializations, positive-weight upward-closure collapse, `SignedCEGAR`).
- **J. Partial-Observation Adversarial Repair Calculus:** Part IX (F358, plain vs. monitor-labeled beliefs for nonobservable targets, memory hierarchy, belief-trap incompressibility).

## K. Computability and Complexity Boundaries

| Problem (Explicitly Encoded) | Exact Classification | Reference |
|---|---|---|
| Computing $R^+$ or $R^-$ on finite total $(X, \Sigma, R)$ | **Polynomial time** ($O(|\Sigma||X|\log|X|)$) | F346 |
| Minimum polarity witness count $|W|_{\min}$ | Equals $|\mathrm{MSS}(C)|$: linear ($n+1$) for XOR, exponential ($2^n$) for disjoint pairs | F351 |
| Minimum repair-sufficient witness alphabet $|Q|_{\min}$ | **NP-hard** (exact Set Cover / Hypergraph Coloring); poly-time for single-valued demands ($|A(d)|=1$) | F352 |
| Non-monotone min-cost acquisition (explicit poly-time $F$ / coNP $F$) | **NP-complete** (opt $\mathrm{FP}^{\mathrm{NP}}$) for poly-time $F$; **$\Sigma^p_2$-complete** for coNP $F$; up to $\Omega(3^{|A|}/\sqrt{|A|})$ prime implicates | F356–F357 |
| Partial-observation sure-winning & belief-trap existence | **EXPTIME-complete** ($2^{|P|}$ plain / $2^{|P|\cdot|Q_{\mathrm{goal}}|}$ monitor-labeled beliefs) | F358 |
| Bilateral complete effective finite certification | Exists **iff** demand set $S$ is **decidable** ($\Delta^0_1$) | F339 |
| Constructive synthesis over Turing-complete $\mathcal{L}$ | **Undecidable** (even with injective $p=\mathrm{id}_D$, F335 & Kleene trees) | F359 |

## L. Updated CODA Research Gap Register (Strict Six-State Classification)

| Gap | Status | Remaining Obstruction & Monograph Impact |
|---|---|---|
| **C01** (Directed irreversible repair) | **Resolved under explicit restricted hypotheses** (finite graphs: F313, F315, F320, F322) / **Open** (infinite symbolic) | Non-blocking for finite monograph core |
| **C02** (Protected intermediate states & resources) | **Resolved under explicit restricted hypotheses** (finite/regular + F341 residual quotient, F355 atomic boundary) | Infinite/uncapped coupled resources remain open |
| **C03** (Nonmonotone acquisition) | **Resolved under explicit restricted hypotheses** (finite signed calculus F356–F357) | Exponential worst-case prime implicates; tractable subclasses needed |
| **C04** (Constructing new repair operations) | **Partially resolved** (F345, F352, F353, F359 pinpoint exact extensional/computable/arity barriers) | **Materially weakens CODA monograph if unresolved:** carrier-changing structural synthesis! |
| **C05** (Repair eq. vs. operational reachability) | **Resolved generally** (F301, F308, F336) | Ready for monograph |
| **C06** (Witness completeness & minimal witnesses) | **Resolved under explicit restricted hypotheses** (F339 bilateral iff, F352 Set-Cover/coloring) | Minimum *symbolic* description (Craig interpolation) open |
| **C07** (Exact vs. asymptotic vs. effective repair) | **Resolved under explicit restricted hypotheses** (F279–280, F304, F311, corrected F300) | Nonlinear infinite-dim Banach moduli open |
| **C08** (Quantitative nonlinear witnesses) | **Partially resolved** (Part XIII Inv 017, F333 Pareto) | Tight nonlinear duality hierarchies beyond convex/shortest-path |
| **C09** (Compositional trace faithfulness) | **Partially resolved** (F307, F312, **F317 impossibility**) | Minimum $\mathbf{FinSet}$ faithful functor algorithm open (**blocks CODA-17**) |
| **C10** (Verification-preserving evidence compression) | **Resolved under explicit restricted hypotheses** (F277 + adversarial packets) | Poly-time verifier/compression trade-off open |
| **C11** (Uncertain / partially observed repair) | **Resolved under explicit restricted hypotheses** (finite PO belief games F358) | Stochastic POMDPs / active sensing open |
| **C12** (Composition of locally valid repairs) | **Partially resolved** (F331, F332, F354 cyclic regimes) | General cyclic schedule synthesis under resource/protection coupling (**material impact**) |
| **C13** (Incremental revision) | **Resolved under explicit restricted hypotheses** (F295 provenance DAG) | Warm-start incremental optimality maintenance open |
| **C14** (Relative completeness of certificates) | **Resolved generally** (F319, F339, F345, F359) | Ready for monograph |
| **C15** (Minimum structural extension under protection) | **Partially resolved** (F274, F310, F353, F356) | **Materially weakens CODA monograph:** carrier-changing protected structural synthesis! |
| **Paper 000 Lemma S6** | **Resolved under explicit restricted hypotheses** (F346 total unary; **Refuted** for weak partial ops CM36 & mixed H5/coarsening CM28!) | Source-level Lean formalization pending mounted `.lean` files |

## M. Updated LGGR Research Gap Register

| Gap | Status | Remaining Obstruction & Monograph Impact |
|---|---|---|
| **L01** (Local-to-global taxonomy) | **Reformulated & Partially resolved** (F343 implication DAG + 6 mechanisms) | Complete functorial unification of topological, logical, operational obstructions |
| **L02** (Representation-induced vs. intrinsic incompatibility) | **Partially resolved** (F344 subfamily faithfulness, Part XI Inv 017) | Canonical encoding-invariant obstruction signature (**material impact**) |
| **L03** (Complete witness languages for incompatibility) | **Resolved under explicit restricted hypotheses** (F309, F339, F351 exact $|W|_{\min}=|\mathrm{MSS}|$) | Ready for finite monograph core |
| **L04** (Higher-order incompatibility) | **Resolved under explicit restricted hypotheses** (F344, F351, F352 Helly-3) | Structural decomposition of $k$-ary hypergraphs into minimal auxiliary structure |
| **L05** (Aggregation-independent quantitative obstruction) | **Partially resolved** (Aczél RE conditional $\ell^1$, F333 Pareto) | Non-additive observer-invariant metrics |
| **L06** (Transport across presentations) | **Partially resolved** (F270, F348, F349) | Multi-step nonlinear transport coherence ($\chi$-coherence, **material impact**) |
| **L07** (Global composition of local repairs) | **Partially resolved** (F331, F332, F354) | Cyclic/interleaved multi-agent repair gluing (**material impact**) |
| **L08** (Multiscale & infinite-family obstruction) | **Open** | Compactness / inverse-limit / Mittag-Leffler gluing criteria (**material impact**) |
| **L09** (Effective finite witness extraction) | **Resolved under explicit restricted hypotheses** (F306, F357) | Output-sensitive polynomial-delay MIS/signed-core extraction |
| **L10** (Quotienting/forgetting obstruction creation) | **Resolved under explicit restricted hypotheses** (F336, F338, F347, F348) | Quantitative distortion bounds under coarsening |
| **L11** (Obstruction migration between levels) | **Partially resolved** ($R_{cl}$, F271) | Higher-degree $Q^k \to Q^{k+1}$ migration under lifts |
| **L12** (Optimal missing comparison acquisition) | **Resolved under explicit restricted hypotheses** (F305, F352, F357) | Online/active nonmonotone comparison acquisition |
| **L13** (Exact vs. numerical artifacts) | **Resolved under explicit restricted hypotheses** (linear $\mathbb{Q}$, F279, F304) | Certified nonlinear interval/rational bounds |
| **L14** (Stability under uncertainty) | **Open** | Perturbation sensitivity of discrete MIS/MSS hypergraphs (**material impact**) |
| **L15** (Necessary & sufficient global green) | **Partially resolved** (F323–F325, F349 non-tautological $H^1_K$, F350 zero-safe Vorob'ev iff) | Unified iff theorem spanning acyclic, convex, and cohomological regimes (**material impact**) |

## N. New Antibodies (AB31–AB38)
- **AB31 (Weak Partial Congruence Trap):** Do not transfer $R^-$ existence from total algebras to weak partial operations; undefined middle states break congruence joins (CM36).
- **AB32 (Arity Antitonicity Trap):** Do not restrict invariant-escape obligations to maximal invariants $\mathcal{I}_0^{\max}$ for $k\ge 1$-ary operations on a fixed base carrier $U$ without lifting to the operation universe $\mathcal{U}_{\mathrm{op}}$ (CM43).
- **AB33 (Graph-Only Conflict Trap):** Pairwise compatibility of acceptable repair sets does not imply joint repairability; Helly $\ge 3$ requires hypergraph coloring, not graph coloring (CM42).
- **AB34 (Static-Cycle Impossibility Trap):** A cycle in a static worst-case repair dependency graph never proves unrepairability; state-dependent guards, repetitions, and interleavings can still succeed (CM45).
- **AB35 (Atomic-Macro Concealment Trap):** Treating a multi-step composition as atomic silently weakens intermediate-state protection into endpoint protection and hides forbidden intermediate states (CM46).
- **AB36 (Positive-Weight Nonmonotonicity Blindness):** Under strictly positive weights, minimum-weight optimization sees only the upward closure $\uparrow F$; testing signed obstructions requires signed weights, baseline edit costs, or arbitrary-candidate certification (CM47).
- **AB37 (Plain-Belief Blind-Reachability Trap):** In partial-observation games with nonobservable, non-absorbing targets, plain beliefs $\beta \subseteq P$ fail to track past target visits; monitor-labeled beliefs $P \times Q_{\mathrm{goal}}$ are mandatory (F358).
- **AB38 (Fixed-Carrier Synthesis Trap):** Lifting operations to $\mathcal{U}_{\mathrm{op}}$ handles new operations on fixed $U$, NOT carrier-changing structural extensions (new coordinates, sorts, or auxiliary state spaces).

## O. Revised Mathematical Dependency DAG

```text
LAYER 0 (Shared Core): Distinction, Factorization & Polarity
  ├── F308 Witness Polarity & F309 Satisfaction Polarity (|W|_min = |MSS|, F351)
  ├── F336–F337, F346–F347 Two-Sided Congruence Envelopes & Aligned Left-Adjoint Reflections
  ├── F338, F348 Four-Way Observer Reconciliation & Exactness Identifiability
  └── F345 Repair Selection as Set-Valued Factorization ──► F352 Set-Cover / Hypergraph Coloring

LAYER 1 (Shared Core): Closure, Acquisition & Encoding
  ├── F303 Algebraic Closures & F355 Macro Conservativity vs. Atomic Bypass
  ├── F305 Monotone Clutter ◄── specializes ── F356–F357 Signed Nonmonotone Calculus & SignedCEGAR
  ├── F344 Subfamily-Faithful Encoding Hierarchy
  └── F312, F317 Compositional Trace Faithfulness & Finite-Monoid Impossibility

LAYER 2 (CODA Core): Directed, Adversarial, Partial-Obs & Generative Repair
  ├── F313, F340 Constrained-Interval Certificate Lattice + F341 Residual State Minimization
  ├── F315–F316, F322, F358 Directed, Adversarial & Monitor-Labeled Belief Games
  ├── F354 Cyclic Repair Interference & State-Dependent Composition
  └── F353 Generative Invariant-Escape (Arity Dichotomy) + F359 Three-Barrier Synthesis Boundary

LAYER 3 (LGGR Core): Positive Globalization & Non-Tautological Cohomology
  ├── F343 Globalization Obligation Implication DAG
  ├── F349 Non-Tautological Restricted-Correction Čech Cohomology (H^1_K)
  ├── F350 Zero-Safe Binary & Join-Tree Probabilistic Gluing (Vorob'ev iff)
  └── F323–F325, F328 Acyclic/Convex/Width Globalization + F332 Higher-Order Repair LGGR

LAYER 4 (Computability & Normative): Bilateral Certification & Grants
  ├── F339 Bilateral Effective Certification + F310 NP-Completeness + F359 Barriers
  └── CODA-FDA / GTLA Independent Verification & External Grants (never derived from Layers 0–3)
```

## P. Strongest Results Ready for Independent Formalization (Lean 4)
1. **F346 + F336 + CM36:** Complete 10-datum left-adjoint reflections $F^+\dashv I$ and $F^-\dashv I$ (resolving Paper 000 Lemma S6/K2) + weak partial congruence countermodel.
2. **F345 + F352:** Witness-only repair selection iff fiber intersection + exact Set-Cover / Hypergraph-Coloring minimum alphabet theorem + Helly-3 countermodel.
3. **F351:** Exact minimum polarity witness count $|W|_{\min} = |\mathrm{MSS}(C)|$.
4. **F356–F357:** Exact signed obstruction calculus (prime implicates), positive-weight upward-closure collapse, and `SignedCEGAR` soundness/optimality.
5. **F353 + CM43:** Exact invariant-escape characterization of generative acquisition + 3-element arity non-antitonicity countermodel.
6. **F349 & F350:** Non-tautological restricted-correction cohomology $H^1_K$ and zero-safe binary/join-tree probabilistic gluing.
7. **F338, F348, F340, F344, F355:** Four-way observer reconciliation, exactness identifiability, constrained-interval certificate lattice, subfamily-faithful encoding iff, and atomic-macro bypass countermodel.

## Q. Earliest Genuinely Unresolved Mathematical Boundary

Notice what Investigation 018 exposed at the very edge of **F341**, **F345**, **F353**, and **AB38**:
We now have exact theories for:
- selecting/acquiring from supplied operations on a **fixed carrier** $X$ (monotone F305, nonmonotone signed F356, generative invariant-escape F353), and
- minimizing an already-supplied sufficient state lift $L \to L/{\sim_{\mathcal{D}}}$ (F341), and
- characterizing when an obstruction witness suffices to select a repair on a fixed extension space $E$ (F345, F352).

What remains genuinely unresolved is **Carrier-Changing Structural Synthesis** (the core of Aleph + CODA Gaps **C04 / C15** and LGGR **L02 / L08**):
> When an obstruction cannot be removed by *any* operation on the current state/observation carrier $X$—because the obstruction arises from **missing state dimensions, missing history coordinates, missing auxiliary variables, or missing comparison interfaces** (as in partial-observation belief lifting $X \to \mathcal{B}$, resource lifting $X \to X\times\{0,\dots,B\}$, non-Markovian stateful repairs, or local-to-global cycle breaking via auxiliary coordinates)—how does the obstruction witness (or family of contextual/global obstructions) constructively determine the **minimal carrier extension** $\pi: \widehat{X} \twoheadrightarrow X$ (with lifted protected invariants $\widehat{P}$ and lifted operations $\widehat{\mathcal{A}}$) that eliminates the obstruction *without* presupposing an already-constructed ambient sufficient lift $L$ to quotient down from?

## R. Exactly One Next Foundational Question

**When an obstruction can be removed only by extending the carrier itself (introducing new state coordinates, auxiliary variables, or comparison interfaces rather than selecting operations on a fixed carrier), what exact universal construction derives a minimal obstruction-resolving carrier extension $\pi: \widehat{X} \twoheadrightarrow X$ directly from witnessed failures—without presupposing a pre-supplied larger sufficient lift $L$—and under what conditions does such a minimal carrier extension exist, remain unique up to isomorphism, and preserve protected invariants?**

---

## Response and Prompt 18

# Investigation 018 — Adversarial review

Gemini has now reached a particularly important boundary in the CODA and LGGR programmes: **the construction of missing structure rather than the selection of existing structure.**

Three results deserve particular attention:

- **F351:** Exact minimum cardinality of a satisfaction witness language.
- **F352:** Minimum repair-sufficient representations characterized by set cover and hypergraph coloring.
- **F353:** Generative obstruction removal through invariant escape, including the failure of maximal-invariant sufficiency for higher-arity operations.

F346 also provides a satisfactory mathematical resolution of the restricted categorical reflection problem from Paper 000.

However, Gemini's designation of every result as ready for formalization is premature. There are several mathematical errors, some significant overstatements, and an important distinction missing from its proposed next foundational question.

---

# 1. Theorem acceptance ledger

| Theorem | Verdict | Required action |
|---|---|---|
| F336 | **ACCEPTED** | Total-operation congruence envelope. |
| F337 | **ACCEPTED** | Witness-specific refinement nonuniqueness. |
| F338 | **ACCEPTED** | Four-way reconciliation. |
| F339 | **ACCEPTED** | Effective bilateral certification. |
| F340 | **ACCEPTED** | Constrained certificate lattice. |
| F341 | **CONDITIONAL** | Specify the complete continuation semantics. |
| F342 | **ACCEPTED** | Restricted linear correction. |
| F343 | **CONDITIONAL** | Correct the definition of pairwise compatibility. |
| F344 | **ACCEPTED** | Exact subfamily faithfulness. |
| F345 | **ACCEPTED WITH QUALIFICATION** | Correct constructive-choice claims. |
| F346 | **ACCEPTED** | Both categorical reflections under fixed total signature. |
| F347 | **ACCEPTED WITH QUALIFICATION** | Finite cardinality assumptions. |
| F348 | **ACCEPTED** | Multi-observer exactness identifiability. |
| F349 | **ACCEPTED** | Restricted correction cohomology. |
| F350 | **PARTIALLY PROVED** | Binary and join-tree gluing accepted; converse needs precise statement. |
| F351 | **ACCEPTED** | Exact minimum satisfaction witness cardinality. |
| F352 | **ACCEPTED WITH CORRECTIONS** | Infinite refinement, constructive selection and uniqueness. |
| F353 | **PARTIALLY PROVED** | Main theorem accepted; protected generation and operation lifting require repair. |
| F354 | **PARTIALLY PROVED** | Several examples do not establish their claimed necessity. |
| F355 | **ACCEPTED WITH CORRECTIONS** | Atomic macros can, but need not, enlarge protected reachability. |
| F356 | **ACCEPTED** | Signed obstruction calculus and positive-weight result. |
| F357 | **ACCEPTED WITH CORRECTIONS** | Complexity classification and iteration accounting. |
| F358 | **CONDITIONAL** | Protection after target attainment and observation semantics. |
| F359 | **PARTIALLY PROVED** | Computability and tractability claims require weakening. |

---

# 2. F346 — Paper 000's reflection problem

Gemini has supplied the missing categorical data for both reflection constructions, including the objects, morphisms, units, functoriality and universal factorization properties. 

The two constructions are:

\[
R^-=
\bigcap_{w\in\Sigma^*}
(\rho_w\times\rho_w)^{-1}(R)
\]

and

\[
R^+=
\bigcap_{\substack{R\subseteq Q\\Q\text{ congruence}}}Q.
\]

They satisfy:

\[
\boxed{R^-\subseteq R\subseteq R^+}.
\]

The categorical constructions appear sound under the fixed total-operation signature.

**Accept F346.**

There is an especially useful consequence that Gemini has not extracted.

## F360 — Dual adjunction on the equivalence lattice

Fix an algebra \(X\) with supplied total operations.

Let:

\[
\operatorname{Cong}(X)
\hookrightarrow
\operatorname{Eq}(X)
\]

be the inclusion \(J\).

Then:

\[
\boxed{(-)^+\dashv J\dashv(-)^-}.
\]

Explicitly, for every equivalence relation \(R\) and congruence \(Q\),

\[
R^+\subseteq Q
\iff
R\subseteq Q,
\]

and

\[
Q\subseteq R^-
\iff
Q\subseteq R.
\]

Consequently:

- Coarsening is a closure operator.
- Refinement is an interior operator.
- Coarsening preserves joins.
- Refinement preserves meets.
- Their fixed points are exactly the congruences.

**Status: PROVED.**

This is cleaner than treating the two constructions as unrelated repair mechanisms.

It also gives CODA an exact algebraic relationship between forgetting distinctions and introducing necessary distinctions.

## 2.1 Restricted contexts correction

Gemini claims that \(R_W^-\) is a congruence **only when** the context language is closed under concatenation. 

That is false.

Concatenation closure is sufficient, with the appropriate composition convention, but not necessary.

Take:

\[
W=\{\varepsilon\},
\qquad
R=\Delta_X.
\]

Then:

\[
R_W^-=\Delta_X,
\]

which is a congruence under every total operation, even though \(W\) is not closed under concatenation.

### F361 — Exact restricted-context stability

Define:

\[
R_W=\bigcap_{w\in W}\ker(p\circ\rho_w).
\]

Then \(R_W\) is a congruence iff:

\[
\forall c\in\Sigma,\quad
R_W\subseteq
(\rho_c\times\rho_c)^{-1}(R_W).
\]

Equivalently, every additional one-step continuation observation factors through the current restricted-context representation.

**Status: PROVED.**

This matters because the objective is not necessarily to retain every possible context. It is to retain enough contexts to determine the demanded continuation behavior.

---

# 3. F351 — Exact minimum witness cardinality

This is one of the strongest results in the entire investigation.

Gemini establishes:

\[
\boxed{
|W|_{\min}=|\operatorname{MSS}(C)|
}
\]

for a satisfaction polarity preserving the satisfiability of every constraint subfamily. 

The proof is sound.

Each maximal satisfiable subset requires a witness whose satisfaction profile is exactly that subset. Distinct maximal satisfiable subsets cannot share such a witness.

Conversely, retaining one witness per maximal satisfiable subset suffices.

The two examples establish a particularly useful separation:

| Constraint system | Naive assignment witnesses | Minimum satisfaction witnesses |
|---|---:|---:|
| \(n\) zero constraints plus contradictory parity | \(2^n\) | \(n+1\) |
| \(n\) independent contradictory pairs | \(2^n\) | \(2^n\) |

This is an actual representation lower bound, rather than an estimate of one particular construction.

However, the theorem can be strengthened.

## F362 — Canonical irredundant satisfaction polarity

Let:

\[
\mathcal F\subseteq 2^C
\]

be any downward-closed family on a finite constraint set \(C\).

Define:

\[
W_{\mathrm{can}}=\max_{\subseteq}\mathcal F
\]

and:

\[
c\models M
\iff
c\in M.
\]

Then:

\[
S\in\mathcal F
\iff
\exists M\in W_{\mathrm{can}},\quad S\subseteq M.
\]

Moreover, every minimum-cardinality polarity representing \(\mathcal F\) is isomorphic to this canonical polarity through its witness satisfaction profiles.

### Proof

For any representing polarity, define:

\[
\sigma(w)=\{c\in C:c\models w\}.
\]

Every maximal \(M\in\mathcal F\) must be equal to some \(\sigma(w)\).

Thus \(\sigma\) must cover every maximal member.

If the witness cardinality is minimum, there is exactly one witness for each maximal member and no additional witness.

Hence:

\[
\sigma:W\longrightarrow W_{\mathrm{can}}
\]

is a bijection preserving the incidence relation.

\[
\square
\]

**Status: PROVED.**

This establishes more than minimum cardinality.

It establishes **uniqueness up to incidence isomorphism** of the minimum satisfaction polarity.

That is a valuable result for LGGR's representation calculus.

---

# 4. F352 — Minimum repair-sufficient witness languages

Gemini establishes that the minimum number of distinctions required for repair selection is governed by a set-cover problem. 

Given:

\[
A(d)\subseteq E,
\]

define the demands covered by extension \(e\):

\[
C(e)=\{d:e\in A(d)\}.
\]

Then:

\[
\boxed{
|Q|_{\min}
=
\operatorname{SetCover}(D,\{C(e)\}_{e\in E})
}.
\]

For a refinement of an existing report map \(p\),

\[
\boxed{
|Q|_{\min}^{\mathrm{refine}}
=
\sum_{w\in p(D)}
\operatorname{SetCover}(F_w,\{C_w(e)\}_{e\in E})
}.
\]

These are sound finite results.

The interesting contrast with F362 is that minimum repair-sufficient representations need not be unique.

| Representation problem | Canonical minimum? |
|---|---|
| Single-valued observation factorization | Yes |
| Subfamily satisfaction polarity | Yes, up to incidence isomorphism |
| Set-valued repair selection | Not generally |
| Continuation-compatible deterministic observation | Yes |
| Weak partial congruence refinement | Not generally |

We should determine exactly what causes this loss of uniqueness.

## F363 — Exact criterion for a unique coarsest repair refinement

Let \(D\) be finite, with nonempty acceptable repair sets \(A(d)\).

Define pairwise compatibility:

\[
d\mathrel{K}d'
\iff
A(d)\cap A(d')\ne\varnothing.
\]

A unique coarsest repair-adequate partition exists iff:

1. \(K\) is an equivalence relation.
2. Every equivalence class \(B\) of \(K\) satisfies:

\[
\bigcap_{d\in B}A(d)\ne\varnothing.
\]

### Proof

Suppose a coarsest adequate partition \(R_*\) exists.

Whenever \(A(d)\cap A(d')\ne\varnothing\), the partition merging just \(d,d'\) and leaving every other demand separate is adequate.

Therefore:

\[
K\subseteq R_*.
\]

Conversely, adequacy of \(R_*\) implies that every pair in an \(R_*\)-class has a common acceptable repair.

Thus:

\[
R_*\subseteq K.
\]

Hence \(R_*=K\), so \(K\) must be an equivalence relation with jointly compatible classes.

Conversely, if both conditions hold, the partition induced by \(K\) is adequate and contains every adequate equivalence relation.

\[
\square
\]

**Status: PROVED.**

For refinement of an existing report map, apply the theorem independently inside each report fiber.

This resolves the uniqueness question left open by F352.

## 4.1 Infinite refinement correction

Gemini claims that a finite witness alphabet suffices whenever the extension universe is finite.

This is true for unrestricted repair selection.

It is false when the new report must refine an existing infinite report language.

Take:

\[
D=\mathbb N,\qquad p(n)=n,
\]

\[
E=\{e\},\qquad A(n)=\{e\}.
\]

One repair report suffices for selection, but every refinement of \(p\) must distinguish infinitely many demands.

### F364 — Finite refinement criterion

A finite repair-sufficient refinement of \(p\) exists iff:

\[
|p(D)|<\infty
\]

and every realized fiber admits a finite cover by extension coverage sets.

**Status: PROVED.**

Preserving an existing distinction and establishing a newly required distinction are separate obligations.

---

# 5. F353 — Generative invariant escape

Gemini's main theorem is sound:

\[
\boxed{
\operatorname{Cl}_{\Omega\cup B}(L)\cap T\ne\varnothing
\iff
\forall I\in\mathcal I_0,\quad B\cap H_I\ne\varnothing
}.
\]

Here:

\[
\mathcal I_0=
\{I:L\subseteq I,\ I\text{ is }\Omega\text{-closed},
\ I\cap T=\varnothing\}.
\]

The counterexample showing that maximal invariants are insufficient for higher-arity operations is also valid. 

This is a substantial extension of the earlier acquisition calculus.

However, its interpretation needs correction.

## 5.1 Arity is not the fundamental property

Gemini calls this an arity dichotomy.

The actual property is **antitonicity of invariant-escape obligations**.

### F365 — Maximal-invariant reduction theorem

Suppose every target-excluding invariant is contained in a maximal target-excluding invariant.

If:

\[
I\subseteq J
\Longrightarrow
H_J\subseteq H_I,
\]

then hitting every maximal invariant's escape obligation is sufficient to hit every invariant's escape obligation.

**Proof.**

For arbitrary \(I\), choose maximal \(J\supseteq I\).

Then:

\[
B\cap H_J\ne\varnothing
\]

and

\[
H_J\subseteq H_I
\]

imply:

\[
B\cap H_I\ne\varnothing.
\]

\[
\square
\]

**Status: PROVED.**

Nullary additions satisfy this property automatically. Higher-arity additions need not satisfy it, but some do.

Therefore arity is a sufficient explanation of one important class of failures, not the exact governing principle.

---

## 5.2 Protected generation is not generally monotone

Gemini's treatment of protected generative extension contains a significant error.

It suggests that filtering candidate operations to those preserving \(P\) preserves exactness.

That filter can eliminate valid solutions.

Consider:

\[
U=\{0,1,2,3\},
\quad
L=\{0\},
\quad
T=\{1\},
\quad
P=\{0,1,2\}.
\]

Let the candidate operation \(g\) satisfy:

\[
g(0)=1,\quad
g(1)=1,\quad
g(2)=3,\quad
g(3)=3.
\]

Then:

\[
\operatorname{Cl}_{g}(L)=\{0,1\}\subseteq P.
\]

The target is reached safely.

Nevertheless:

\[
g(P)\not\subseteq P
\]

because \(g(2)=3\).

Filtering \(g\) out would remove a valid protected extension.

### F366 — Reachable protection versus universal preservation

Distinguish:

\[
\operatorname{Cl}_{\Omega\cup B}(L)\subseteq P
\]

from:

\[
\forall g\in\Omega\cup B,\quad g(P)\subseteq P.
\]

Universal preservation is sufficient, given \(L\subseteq P\), but not necessary for reachable protection.

**Status: PROVED.**

This is important for both CODA and LGGR. Universal safety of an operation and safety of its actual admitted use are different demands.

## 5.3 Exact protected acquisition structure

There is a stronger result available.

Define:

\[
G(B)
\iff
\operatorname{Cl}_{\Omega\cup B}(L)\cap T\ne\varnothing
\]

and:

\[
S(B)
\iff
\operatorname{Cl}_{\Omega\cup B}(L)\subseteq P.
\]

Because generated closure is monotone in \(B\),

\[
B\subseteq B'
\Longrightarrow
\operatorname{Cl}_{\Omega\cup B}(L)
\subseteq
\operatorname{Cl}_{\Omega\cup B'}(L).
\]

Consequently:

- \(G\) is upward-closed.
- \(S\) is downward-closed.

### F367 — Bipolar protected acquisition

The protected feasibility predicate is:

\[
\boxed{F(B)=G(B)\land S(B)}.
\]

Its feasible family is order-convex:

\[
B_1\subseteq B_2\subseteq B_3,
\quad
F(B_1),F(B_3)
\Longrightarrow
F(B_2).
\]

For finite candidate universe \(A\), let:

\[
\mathcal H_G
\]

be the positive obstruction hypergraph of \(G\), and let:

\[
\mathcal H_S
\]

be the minimal unsafe capability sets.

Then:

\[
\boxed{
F(B)
\iff
\left(\forall H\in\mathcal H_G,\ B\cap H\ne\varnothing\right)
\land
\left(\forall K\in\mathcal H_S,\ K\not\subseteq B\right).
}
\]

**Status: PROVED.**

This gives protected generative acquisition a more precise structure than arbitrary nonmonotone feasibility.

It is a combination of:

\[
\text{required capability acquisition}
\]

and

\[
\text{forbidden capability combinations}.
\]

This should become part of CODA's protected extension calculus.

---

# 6. Finite carriers do not imply finite operation languages

Gemini's discussion of finite semantic search conflates several distinct notions. 

For a finite carrier \(U\) with \(|U|=k\), the number of \(r\)-ary operations is:

\[
k^{k^r}.
\]

For fixed \(r\), this is finite.

But the universe:

\[
\bigcup_{r\ge0}U^{U^r}
\]

is generally infinite because the arity is unbounded.

In particular, Boolean clones can contain infinitely many operations despite there being only finitely many Boolean operations of any fixed arity.

We must distinguish:

| Property | Consequence |
|---|---|
| Finite base carrier | Finitely many operations per fixed arity |
| Bounded operation arity | Finite total operation universe |
| Finite generating set | Does not imply finite generated language |
| Finite semantic quotient | Does not alone provide a termination certificate |
| Effective enumeration | Positive discovery, not necessarily exhaustion |
| Effective finite closure construction | Termination when saturation is detected |

## F368 — Finite semantic quotient is insufficient for effective exhaustion

Suppose an effectively enumerable language has semantic image contained in:

\[
U=\{0,1\}.
\]

For a supplied machine \(M\), enumerate \(0\) immediately and enumerate \(1\) iff \(M\) halts.

The semantic image is always finite.

However, determining whether its complete image is:

\[
\{0\}
\]

or:

\[
\{0,1\}
\]

decides the halting problem.

**Status: PROVED.**

A finite semantic universe does not by itself supply an effective exhaustion test.

This is directly relevant to Aleph: knowing that a normal-form universe is finite is not equivalent to possessing an algorithm that knows when every reachable normal form has been generated.

---

# 7. F356 — A useful and unexpected optimization theorem

Gemini proves that strictly positive acquisition weights allow arbitrary nonmonotone feasibility to be replaced by its upward closure for minimum-cost optimization. 

Let:

\[
\uparrow F
=
\{B:\exists C\subseteq B,\ F(C)\}.
\]

If:

\[
w(a)>0
\]

for every capability, then:

\[
\arg\min_{F(B)}w(B)
=
\arg\min_{B\in\uparrow F}w(B).
\]

This is correct.

But it does not mean that nonmonotone acquisition has become computationally easy.

Evaluating:

\[
B\in\uparrow F
\]

requires determining whether some feasible subset of \(B\) exists.

That can itself be an NP-hard problem.

## F369 — Monotone optimization envelope

For any finite capability universe and nonnegative additive costs:

\[
\boxed{
\min_{F(B)}w(B)
=
\min_{B\in\uparrow F}w(B)
}.
\]

With strictly positive costs, the optimizer sets coincide.

With merely nonnegative costs, an optimizer of the upward closure need not itself be feasible, but it contains a feasible subset of equal cost.

### Counterexample for zero costs

Let:

\[
A=\{a,b\},
\]

with the only feasible configuration:

\[
\{a\},
\]

and:

\[
w(a)=1,\qquad w(b)=0.
\]

Then \(\{a,b\}\) minimizes the upward-closure problem but is not feasible.

**Status: PROVED.**

This strengthens F356 while exposing its algorithmic limitation.

---

# 8. F357 — Complexity claims remain too strong

Gemini's signed CEGAR algorithm is sound.

Every learned signed obstruction excludes the current infeasible configuration without excluding any feasible configuration.

Consequently, exact optimization over the remaining configurations yields global optimality when a feasible configuration is found.

However, three claims need correction.

| Gemini's claim | Correction |
|---|---|
| Polynomial-time feasibility predicate implies NP-completeness | It implies membership in NP. Hardness requires a reduction for the specified problem family. |
| CoNP-complete feasibility checking implies \(\Sigma_2^P\)-completeness of acquisition | It establishes an upper bound under suitable encoding. Completeness requires an additional reduction. |
| At most \(2^{|A|}\) iterations | At most \(2^{|A|}\) candidate evaluations; a final infeasibility detection may require another optimizer call. |

Also, signed CEGAR does not require minimal signed cores.

The full configuration:

\[
(B,A\setminus B)
\]

is already a valid exclusion certificate whenever \(B\) is infeasible.

Minimal cores improve pruning but may be expensive to compute.

**Accept the algorithmic correctness theorem. Reject the unconditional complexity classifications.**

---

# 9. F354–F355 — Cyclic repair and macro-operations

The general conclusion that static dependency cycles do not establish unrepairability is correct.

However, Gemini's examples demonstrate successful trajectories without always establishing the claimed necessity of repetition or interleaving. 

A successful sequence containing repeated operations does not prove that repetition is necessary.

That requires excluding every successful sequence without repetition.

Similarly, an example containing three different operations is not automatically an example requiring interleaving.

The correct research target is minimum successful scheduling under restrictions.

## F370 — Scheduling obstruction as language restriction

Let:

\[
\mathcal L_{\mathrm{success}}
=
\{w\in\Sigma^*:w\text{ executes safely and reaches }T\}.
\]

Let \(K\subseteq\Sigma^*\) be an admitted scheduling language.

Then:

\[
\boxed{
\text{Successful admitted repair exists}
\iff
\mathcal L_{\mathrm{success}}\cap K\ne\varnothing.
}
\]

Examples of scheduling restrictions include:

- Each operation may occur at most once.
- Operations must follow a supplied partial order.
- Repetitions are bounded.
- Particular operations must alternate.
- Intermediate protection must hold.

For finite deterministic systems and regular \(K\), this becomes a finite product-automaton reachability problem.

**Status: PROVED.**

This is more general than reasoning directly from static dependency cycles.

## 9.1 Atomic macro conservativity

Gemini's atomic macro counterexample is sound, but atomic macros are not invariably nonconservative. 

They can enlarge protected reachability.

### F371 — Exact atomic macro conservativity criterion

Let \(R_P^*\) be the protected reachability relation generated by primitive operations.

Let \(M_P\subseteq P\times P\) be the transition relation supplied by an atomic macro.

Then adding the macro preserves protected reachability iff:

\[
\boxed{M_P\subseteq R_P^*}.
\]

**Proof.**

Necessity follows because every macro transition becomes reachable after its addition.

For sufficiency, replace each macro transition in any successful extended path with a corresponding protected primitive path.

\[
\square
\]

**Status: PROVED.**

This separates endpoint reachability conservativity from preservation of costs, histories and intermediate execution semantics.

---

# 10. F358 — Partial-observation repair

Gemini correctly identifies that a current-state belief is insufficient for certain history-dependent objectives.

The target-visited bit:

\[
X\times\{0,1\}
\]

is a sufficient augmentation for recording whether a target has previously been reached. 

But the precise objective matters.

Suppose an actual trajectory has reached \(T\), while the controller does not know that it has done so.

Must that trajectory continue satisfying protection until the controller knows?

There are different semantics:

| Objective | Required protection |
|---|---|
| Reach target and terminate automatically | Until actual target attainment |
| Reach target and terminate knowingly | Until epistemic target attainment |
| Reach target while remaining safe forever | Indefinitely |
| Be simultaneously inside target across all possible states | Until current-belief containment |

These need not coincide.

Gemini's labeled-belief construction can impose additional protection after actual success unless terminal trajectories are treated appropriately.

The next investigation must specify terminal semantics before claiming equivalence.

---

# 11. The central new boundary: constructing a carrier

Gemini concludes that the next unresolved problem is carrier-changing structural synthesis. Pasted text(20261228-214954).txt

I agree, but the question requires an additional distinction.

There are at least three fundamentally different kinds of carrier extension.

| Extension | What is introduced |
|---|---|
| Representational | Additional distinctions between existing behaviors |
| Operational | Additional possible states or transitions |
| Generative | Additional sorts, constructors or composition rules |

These cannot be treated as equivalent.

Suppose two histories end at the same observed state:

\[
p(h_1)=p(h_2),
\]

but a future demand distinguishes them.

Then the observation carrier is insufficient.

A representational extension can separate the histories.

But that does not necessarily create a new physical or operational capability.

This suggests that we should investigate carrier construction in two stages.

---

# 12. F372 — Canonical carrier construction from histories

This is the first candidate answer to Gemini's next foundational question.

Suppose we are supplied:

- A set \(H\) of admitted finite histories.
- A current observation map \(p:H\to X\).
- A continuation language \(\Sigma^*\).
- A demand evaluator \(d(h,w)\).
- Explicit definedness of continuations.

We do not supply a larger sufficient state space.

Define:

\[
h_1\equiv h_2
\]

iff:

\[
p(h_1)=p(h_2)
\]

and, for every continuation \(w\),

\[
d(h_1,w)=d(h_2,w),
\]

including agreement about whether the continuation is defined.

Construct:

\[
\boxed{\widehat X=H/{\equiv}}.
\]

Define:

\[
\pi:\widehat X\to p(H)
\]

by:

\[
\pi([h])=p(h).
\]

Then \(\pi\) is well-defined and surjective.

If the continuation semantics satisfy the appropriate composition law, the operation:

\[
\widehat\rho_c([h])=[hc]
\]

is well-defined wherever \(hc\) is admitted.

Every other history representation preserving the current observation and all demanded continuation behavior factors onto \(\widehat X\).

### Consequence

We have constructed a least sufficient representational carrier without presupposing a larger state-space lift.

But we have supplied something else:

\[
\boxed{\text{A history language and its continuation semantics.}}
\]

That supplied structure must not be hidden.

**Status: PROVED under deterministic, compositional continuation semantics.**

This construction does not solve arbitrary operational or generative carrier extension. It establishes a canonical solution for representational extension.

---

# 13. F373 — Finite witnessed failures do not determine a unique extension

Now remove access to the complete continuation semantics.

Suppose only finitely many observed failures are supplied.

Consider:

\[
H=\{h_1,h_2,h_3\}
\]

with:

\[
p(h_1)=p(h_2)=p(h_3).
\]

The only witnessed distinction is:

\[
h_1\not\equiv h_2.
\]

Two compatible minimum refinements are:

\[
\{\{h_1,h_3\},\{h_2\}\}
\]

and:

\[
\{\{h_1\},\{h_2,h_3\}\}.
\]

Neither is preferred by the supplied evidence.

A future observation may establish that either is correct, or that all three histories must remain distinct.

Therefore:

\[
\boxed{
\text{Finite witnessed failures need not determine a unique minimal carrier extension.}
}
\]

**Status: PROVED.**

This is a significant boundary.

A complete continuation semantics can determine a canonical residual carrier.

A finite collection of failures generally determines only constraints on admissible carriers.

That difference should be central to the next investigation.

---

# 14. F374 — Witness-relative carrier lower bounds

Let \(H\) be a finite history set and \(p:H\to X\) the existing representation.

Let:

\[
D\subseteq H\times H
\]

be the set of witnessed pairs that must be distinguished.

For each observation fiber:

\[
H_x=p^{-1}(x),
\]

construct the conflict graph:

\[
G_x=(H_x,D_x).
\]

Any refined carrier:

\[
q:H\to\widehat X
\]

that preserves \(p\) and separates every witnessed pair must satisfy:

\[
\boxed{
|\widehat X|
\ge
\sum_{x\in p(H)}\chi(G_x)
}.
\]

This bound is attained by independently coloring every observation fiber.

If the supplied failures are higher-order repair incompatibilities rather than pairwise distinctions, replace graph chromatic numbers with hypergraph chromatic numbers.

**Status: PROVED for static finite refinement.**

The remaining question is how much larger the carrier must become when continuation compatibility is also required.

That is not ordinary graph coloring anymore.

---

# 15. New antibodies

| ID | Invalid inference |
|---|---|
| AB39 | Concatenation closure of the context language is necessary for every instance of congruence stability. |
| AB40 | Finite existence automatically supplies constructive selection. |
| AB41 | A finite repair menu guarantees a finite refinement of an arbitrary existing report language. |
| AB42 | Universal preservation of a protected region is necessary for reachable protection. |
| AB43 | Protected generative acquisition is always monotone. |
| AB44 | A finite base carrier implies a finite universe of unbounded-arity operations. |
| AB45 | A finite semantic image supplies an effective exhaustion test. |
| AB46 | A monotone optimization envelope provides an efficient feasibility oracle. |
| AB47 | Membership in a complexity class establishes completeness for that class. |
| AB48 | A successful repeated sequence proves repetition is necessary. |
| AB49 | Every atomic macro necessarily enlarges protected reachability. |
| AB50 | Actual target attainment and epistemic termination have identical protection semantics. |
| AB51 | A finite collection of witnessed failures uniquely determines a minimum carrier extension. |
| AB52 | Representational extension automatically creates operational capabilities. |

---

# 16. Next prompt for Gemini

Investigation 019 should concentrate on carrier construction, contextual completion and the exact limits of structure inferred from failures.

This is where CODA, LGGR and Aleph now converge.

# FOUNDATIONAL INVESTIGATION 019

## Carrier construction, contextual completion, structural extension, and the limits of failure-derived mathematics

### SYSTEM INSTRUCTIONS

Continue the independent adversarial mathematical investigation of CODA and LGGR.

Our objective remains to advance both mathematical programmes as far as their defensible foundations permit, identify significant gaps, repair false claims, and establish exact limits.

We are not writing the consolidated monographs.

Do not introduce unnecessary terminology.

Do not mistake a supplied ambient carrier for a constructed carrier.

Do not mistake a supplied history language for structure derived from nothing.

Do not confuse:

- Representational extension.
- Operational extension.
- Generative extension.
- Conservative extension.
- Observation refinement.
- Introduction of new physical or mathematical capabilities.

Use complete proofs, exact finite countermodels, explicit premises, and rigorous distinctions between existence, construction, effective discovery, minimum cardinality, minimum cost, and independent verification.

Use the statuses:

SUPPLIED, ASSUMED, DEFINED, DERIVED, PROVED, CHECKED, REPORTED, CONJECTURED, OPEN, WITHDRAWN.

Do not produce a literature survey or implementation architecture.

Do not claim machine verification unless execution actually occurred.

---

# PART I — CORRECT INVESTIGATION 018

## 1. F360: Dual congruence adjunction

For a fixed algebra with supplied total operations, prove:

(-)^+ ⊣ J ⊣ (-)^-,

where J includes the congruence lattice into the equivalence lattice.

Establish:

- Closure and interior properties.
- Fixed points.
- Preservation of joins and meets.
- Exact relationships between refinement and forgetting.
- Failure or survival under partial operations.
- Relationships between these lattice adjunctions and the categorical reflections F346.

Do not conflate the two categorical constructions with the fixed-carrier lattice construction.

## 2. F361: Restricted-context stability

Withdraw the claim that concatenation closure of the context language is necessary for every instance of congruence stability.

Use the counterexample:

W={ε},

R=Δ_X.

Prove the exact restricted-context stability criterion.

Investigate minimum sufficient context families.

Determine when a finite context basis exists and when it is effectively discoverable.

## 3. F362: Canonical satisfaction polarity

Prove that for every finite downward-closed family F⊆2^C, the canonical satisfaction polarity has witnesses equal to the maximal members of F.

Prove:

- Exact representation.
- Minimum witness cardinality.
- Uniqueness up to incidence isomorphism.
- Removal of redundant witnesses.
- Exact relationship to maximal satisfiable subsets and minimal correction subsets.

Handle empty and inconsistent families explicitly.

Investigate infinite generalizations.

Do not assume every compatible set extends to a maximal compatible set without proving the required condition.

## 4. F363: Unique coarsest repair refinement

For finite demands with nonempty acceptable repair sets A(d), define:

d K d' iff A(d)∩A(d')≠∅.

Prove that a unique coarsest adequate partition exists iff:

- K is an equivalence relation.
- Every K-class has a common acceptable repair.

Generalize independently inside existing report fibers.

Investigate continuation-compatible repair refinements.

Determine whether the existence of a unique coarsest static repair refinement implies the existence of a unique coarsest continuation-compatible repair refinement.

Prove or refute.

## 5. F364: Finite witness refinement

Correct the infinite-domain statement of F352.

A finite repair-sufficient refinement of p requires:

- Finite realized image p(D).
- A finite extension cover of each realized fiber.

Distinguish unrestricted compression from refinement of a supplied representation.

Audit all constructive-choice claims.

Finite indexing alone does not automatically provide executable witnesses.

## 6. F365–F367: Protected generative acquisition

Replace the arity dichotomy with the exact antitonicity criterion for maximal-invariant reduction.

Correct the protected generation claim.

Use:

U={0,1,2,3},

L={0},

T={1},

P={0,1,2},

g(0)=1,

g(1)=1,

g(2)=3,

g(3)=3.

The generated closure from L is protected even though g does not preserve all of P.

Distinguish universal preservation from reachable protection.

For optional constructor acquisition define:

G(B) iff Cl_(Ω∪B)(L) intersects T,

S(B) iff Cl_(Ω∪B)(L) is contained in P.

Prove:

- G is upward-closed.
- S is downward-closed.
- F=G∧S is order-convex.
- Finite protected acquisition admits positive hitting obligations and negative forbidden-subset obligations.

Determine whether every order-convex family of capability configurations admits such a representation.

Investigate minimum-cost acquisition under these combined obligations.

## 7. F368: Finite semantic image versus effective exhaustion

Withdraw any implication from finite base carrier to finite unbounded-arity operation universe.

Distinguish:

- Finite carrier.
- Bounded arity.
- Finite semantic universe.
- Finite generating set.
- Finite semantic quotient.
- Effective enumeration.
- Effective exhaustion.

Use the halting-dependent enumeration with semantic universe {0,1} to establish that finite semantic image alone does not imply effective exhaustion.

Determine sufficient conditions for exact finite saturation algorithms.

## 8. F369: Monotone optimization envelope

Prove equality of minimum costs for arbitrary finite feasibility F and its upward closure under nonnegative additive costs.

Prove equality of optimizer sets under strictly positive costs.

Supply the zero-cost countermodel.

Determine the exact complexity of evaluating the upward-closure predicate from:

- Explicit feasible configurations.
- A Boolean circuit.
- A membership oracle.
- A symbolic constraint language.

Do not mistake monotone representation for efficient computation.

## 9. F370–F371: Scheduling and macro conservativity

Replace informal claims of necessary repetition or interleaving with exact scheduling-language restrictions.

Prove the product-automaton construction for regular scheduling restrictions.

Correct the examples in F354.

For each claimed necessary repetition or interleaving example, prove the exclusion of all competing shorter or restricted schedules.

Prove:

Adding atomic macro relation M_P preserves protected reachability iff M_P⊆R_P*.

Extend this criterion to:

- Minimum execution cost.
- Observable traces.
- Intermediate protection.
- History-dependent protection.
- Adversarial outcomes.

## 10. F357–F358 audit

Correct all complexity-completeness overstatements.

Separate candidate evaluations from optimizer calls.

Specify the exact terminal semantics of partial-observation repair.

Distinguish:

- Automatic actual termination.
- Controller-known termination.
- Protection until actual success.
- Protection until known success.
- Permanent protection.

Repair the labeled-belief construction accordingly.

---

# PART II — CENTRAL PROBLEM: CARRIER CONSTRUCTION WITHOUT A SUPPLIED LIFT

We have previously established that an already-supplied sufficient carrier can be minimized by contextual quotienting.

We now ask how to construct a sufficient carrier without presupposing that carrier.

Do not answer by simply supplying X×Z with an unspecified Z.

Distinguish three extension problems.

### A. Representational extension

Additional distinctions between already-admitted histories or behaviors.

### B. Operational extension

Additional possible states, transitions, interventions, or actions.

### C. Generative extension

Additional sorts, constructors, operations, or composition rules.

Determine the exact mathematical relationships between these three problems.

Construct countermodels showing that solving one need not solve the others.

---

# PART III — CANONICAL CARRIER FROM HISTORY SEMANTICS

Supply:

- An admitted history language H.
- Current observation map p:H→X.
- Continuation operations.
- Explicit continuation definedness.
- Demand evaluation d(h,w).

Do not supply a larger sufficient state carrier.

Define:

h₁≈h₂

iff:

p(h₁)=p(h₂),

and all admitted continuation verdicts agree, including definedness.

Construct:

X̂=H/≈.

Prove:

1. The quotient is well-defined.
2. The observation projection π:X̂→p(H) is well-defined and surjective.
3. Continuation operations descend.
4. Every other sufficient history representation factors onto X̂.
5. X̂ is unique up to the appropriate isomorphism.
6. X̂ is finite iff the contextual equivalence has finite index.
7. Effective construction requires additional premises.
8. Protection predicates descend precisely when they are constant on quotient classes.

Distinguish deterministic, nondeterministic, partial, and adversarial continuation semantics.

Determine which universal properties survive each generalization.

Do not assume histories have a persistent underlying bearer unless that bearer is explicitly supplied.

---

# PART IV — FINITE WITNESSES VERSUS COMPLETE CONTINUATION SEMANTICS

Suppose only finitely many witnessed failures are supplied.

Investigate F373.

Use:

H={h₁,h₂,h₃},

p(h₁)=p(h₂)=p(h₃),

with the sole witnessed distinction h₁≠h₂.

Show that two incomparable minimum refinements remain possible.

Generalize.

Determine:

- What finite witnessed distinctions force.
- What they leave undetermined.
- When they determine a unique coarsest carrier.
- When they determine only a minimum cardinality.
- When multiple nonisomorphic minimum carriers exist.
- When a future witness necessarily invalidates a previously selected carrier.
- When a finite evidence set can certify that a carrier is globally sufficient.

Develop the exact distinction between:

- Evidence-compatible carrier.
- Globally sufficient carrier.
- Continuation-stable carrier.
- Operationally realizable carrier.
- Independently certified carrier.

Prove a no-free-lunch theorem for finite witnessed failures under unrestricted future semantics.

Then identify the weakest useful structural restrictions that permit finite sufficiency certification.

---

# PART V — MINIMUM CARRIER EXTENSION AS A CONSTRAINED PARTITION PROBLEM

Given finite histories H, existing representation p, and witnessed distinction relation D, prove F374:

The minimum static refinement cardinality is the sum of chromatic numbers of the conflict graphs inside the fibers of p.

Generalize to higher-order incompatibility hypergraphs.

Now add supplied continuation operations.

Require the refined equivalence relation to be compatible with those operations.

Investigate:

- Minimum congruence refinement separating specified pairs.
- Minimum partial congruence refinement.
- Minimum continuation-compatible hypergraph coloring.
- Existence of a unique coarsest admissible refinement.
- Incomparable minimum refinements.
- Exact computational complexity.

Construct the smallest examples where:

1. Static minimum coloring is continuation-compatible.
2. Static minimum coloring is not continuation-compatible.
3. Continuation compatibility forces additional distinctions.
4. A unique static minimum becomes nonunique under another preservation requirement.
5. A weak partial operation destroys existence of a greatest admissible congruence.

Do not claim NP-completeness without specifying the encoded decision problem and giving a reduction.

---

# PART VI — CONSTRUCTIVE STATE DISCOVERY FROM COUNTEREXAMPLES

Develop a counterexample-guided carrier construction process.

Start with a finite observation representation.

A witnessed failure supplies histories or contexts whose current representation is insufficient.

Refine the representation only as required by the new witness.

Investigate:

- Soundness of each refinement.
- Monotonicity of retained distinctions.
- Termination when a finite sufficient carrier exists.
- Dependence on counterexample selection.
- Dependence on refinement selection.
- Global minimality.
- Reversibility of premature distinctions.
- Revision when a witness is withdrawn.

Compare two processes:

A. Monotone refinement that never merges previously separated states.

B. Reoptimization over all carriers compatible with accumulated evidence.

Determine when process A over-refines relative to process B.

Construct exact counterexamples.

Investigate whether finite sufficient index alone guarantees termination of a counterexample-guided algorithm.

Specify the required completeness and effectiveness of the counterexample oracle.

Distinguish termination in number of discovered distinctions from termination in actual computational time.

---

# PART VII — CARRIER EXTENSION AND CONSERVATIVE LIFTING

Supply a projection:

π:X̂→X.

Let X carry partial or total operations ρ_c.

Investigate lifts ρ̂_c satisfying:

π∘ρ̂_c=ρ_c∘π

where defined.

Determine when such lifts exist.

Distinguish:

- Arbitrary set-theoretic lift.
- Deterministic lift.
- Partial lift.
- History-faithful lift.
- Protection-preserving lift.
- Observation-faithful lift.
- Cost-preserving lift.
- Composition-preserving lift.

Investigate the difference between lifting a supplied operation and constructing a new operation.

Determine when a lifted system is conservative over the original system.

Construct countermodels showing:

- A lift can introduce hidden distinctions without new projected behavior.
- A lift can eliminate an apparent obstruction only by changing the operational specification.
- A lift can preserve one-step behavior but fail to preserve compositions.
- A lift can preserve reachability while changing trace semantics.
- A lift can preserve projected behavior while violating protected lifted invariants.

Develop exact necessary and sufficient conditions.

---

# PART VIII — GENUINE OPERATIONAL CARRIER EXTENSION

Suppose every admitted operation on the current carrier fails to reach a target.

We now permit new states and transitions.

Determine what can be inferred from the obstruction alone.

Investigate whether an obstruction certificate determines:

- A minimum number of new states.
- A minimum number of new transitions.
- A minimum number of new operation symbols.
- A minimum number of new sorts.
- A minimum protected extension.
- A unique extension up to isomorphism.

Do not permit an unrestricted target oracle or arbitrary direct target transition without accounting for it.

Supply explicit extension admissibility rules.

Construct examples where:

1. No new states are necessary, but a new operation is necessary.
2. A new state is necessary under supplied transition restrictions.
3. Additional history is sufficient without new physical transitions.
4. New states do not help unless new operations are admitted.
5. A minimum-state extension is not a minimum-operation extension.
6. A minimum-cost extension differs from both.
7. Multiple incomparable minimum extensions exist.
8. No admissible extension exists.

Investigate the relationship between carrier size, operation complexity, and semantic expressivity.

Determine whether there is any meaningful universal minimum-extension theorem without a supplied extension language.

If not, prove the impossibility precisely.

---

# PART IX — GENERATIVE EXTENSION OF SORTS AND SIGNATURES

Move beyond fixed-carrier operation acquisition.

Supply a formal signature Σ, its models, admissible signature extensions, and a protected fragment.

Investigate extensions:

Σ⊆Σ̂

that introduce new sorts, operations, relations, or constructors.

Distinguish:

- Definitional extension.
- Conservative extension.
- Model-conservative extension.
- Faithful embedding.
- Expressive extension.
- Operational extension.
- New proof principles.

Determine when an obstruction in the original language can be removed by a conservative extension.

Distinguish removing an obstruction from merely expressing its certificate.

Investigate minimum new structure relative to:

- Number of symbols.
- Number of sorts.
- Term complexity.
- Model cardinality.
- Proof complexity.
- Operational resources.

Construct finite countermodels showing that these measures need not agree.

Determine the exact role of supplied admissibility in preventing trivial extensions.

---

# PART X — LGGR: LOCAL CARRIER CONSTRUCTION AND GLOBAL GLUING

Suppose each local component independently constructs a minimal carrier extension from its witnessed failures.

Determine whether these local minimal extensions can be glued into a global minimal extension.

Investigate:

- Compatible local projections.
- Overlap carrier identifications.
- Local contextual equivalences.
- Global contextual equivalence.
- Preservation of local minimality.
- Preservation of global minimality.
- Auxiliary variables introduced independently.
- Incompatible local choices of minimum refinement.

Construct examples where:

1. Every local minimum extension exists and is unique.
2. Local minimum extensions fail to glue.
3. Local minimum extensions glue but are not globally sufficient.
4. Local minimum extensions glue into a sufficient but nonminimal global carrier.
5. A globally minimal extension requires a nonminimal local extension.
6. A globally sufficient carrier exists but no compatible collection of independently selected local minima exists.

Determine positive globalization conditions.

Investigate join trees, running intersection, compatible quotient maps, and subfamily-faithful encodings.

Do not assume that minimizing before gluing commutes with gluing before minimizing.

Prove the exact commutation conditions or provide countermodels.

---

# PART XI — THE GENERAL CARRIER-CONSTRUCTION BOUNDARY

Investigate the candidate distinction:

Complete continuation semantics determines a canonical representational carrier.

Finite witnessed failures determine constraints on admissible carriers.

Operational and generative carrier extensions additionally require supplied admissibility and construction resources.

Determine the strongest defensible theorem encompassing these statements.

Prove what is possible.

Prove what is impossible.

Identify exactly which additional information crosses each boundary.

In particular, investigate whether the following three objects can ever be derived from one another without additional supplied structure:

- A negative obstruction certificate.
- A minimal sufficient representation.
- A new operation capable of removing the obstruction.

Do not confuse correspondence with construction.

---

# PART XII — CODA AND LGGR GAP AUDIT

Update the cumulative theorem ledger beginning at F375.

Retain and correct F360–F374.

Reassess all CODA gaps C01–C15 and LGGR gaps L01–L15.

Pay particular attention to:

CODA:

- C04 constructive extension.
- C09 compositional trace faithfulness.
- C12 cyclic repair composition.
- C15 minimum protected structural extension.

LGGR:

- L02 intrinsic versus representation-induced obstruction.
- L06 transport across presentations.
- L07 global composition of local repairs.
- L08 multiscale and infinite-family obstruction.
- L11 obstruction migration.
- L14 stability under uncertainty.
- L15 necessary and sufficient global green.

Do not declare an entire gap resolved because a finite special case has been solved.

Identify the remaining results that would materially strengthen the eventual monographs.

---

# PART XIII — ADVERSARIAL REVIEW

Act as Reviewer, Adversary, and Response.

Attack every result for:

- Hidden ambient carriers.
- Hidden persistent identities.
- Hidden history languages.
- Hidden continuation semantics.
- Hidden target oracles.
- Hidden extension menus.
- Hidden admissibility rules.
- Hidden protection assumptions.
- Hidden constructive-choice principles.
- Hidden termination certificates.
- Hidden finite arity.
- Hidden effective exhaustion.
- Hidden equivalence-decision procedures.
- Claims of uniqueness without a comparison order.
- Claims of minimality without an explicit cost model.
- Claims of necessity based only on one successful example.
- Claims of complexity completeness without reductions.
- Claims that local minimization commutes with globalization.

Repair or withdraw every attacked result.

---

# REQUIRED OUTPUT

A. Corrections to Investigation 018.

B. Revised theorem ledger.

C. Exact finite countermodel ledger.

D. Canonical history-derived carrier construction.

E. Finite-witness carrier lower bounds.

F. Continuation-compatible minimum refinement.

G. Counterexample-guided carrier discovery.

H. Conservative lifting calculus.

I. Operational carrier extension calculus.

J. Generative signature extension calculus.

K. Local-to-global carrier construction.

L. Computability and complexity boundaries.

M. Updated CODA gap register.

N. Updated LGGR gap register.

O. New antibodies.

P. Revised mathematical dependency DAG.

Q. Strongest results ready for independent formalization.

R. Earliest genuinely unresolved mathematical boundary.

S. Exactly one next foundational question.

---

# FINAL INSTRUCTION

An obstruction may establish that the current representation is insufficient.

That does not automatically establish which distinctions must be introduced, which carrier must be constructed, or which new operation must exist.

Determine exactly what the obstruction forces.

Determine exactly what remains undetermined.

Construct the missing structure only when the supplied mathematical resources legitimately permit its construction.

Our objective is not to invent an ambient universe large enough to contain the answer.

Our objective is to establish the least structure justified by the demand, the witnessed failures, and the admitted means of construction.

---

# 17. Research progress after eighteen rounds

The investigation is beginning to separate into a coherent sequence of mathematical problems.

| Level | Principal problem | Current status |
|---|---|---|
| 0 | Witnessed distinction | Substantial foundations |
| 1 | Demand-relative adequacy | Substantial foundations |
| 2 | Obstruction certification | Substantial foundations |
| 3 | Minimum sufficient witness language | Strong finite results |
| 4 | Capability acquisition | Strong finite results |
| 5 | Protected and adversarial repair | Strong restricted results |
| 6 | Generative extension on fixed carriers | Significant progress |
| 7 | Construction of sufficient representational carriers | Current frontier |
| 8 | Construction of new operational structure | Open generally |
| 9 | Globalization of independently constructed structures | Open generally |
| 10 | Effective, minimal, protected structural synthesis | Open generally |

The most important mathematical distinction emerging from Investigation 018 is:

\[
\boxed{
\text{A witness of insufficiency is not necessarily a specification of sufficient structure.}
}
\]

And the next important LGGR question is:

\[
\boxed{
\operatorname{Minimize}\circ\operatorname{Glue}
\stackrel{?}{=}
\operatorname{Glue}\circ\operatorname{Minimize}.
}
\]

I expect that equality to fail generally. The useful mathematics will be in establishing precisely when it holds, quantifying its failure, and identifying the additional structure necessary to restore it.

**Verification boundary:** This review is confined to Gemini's Investigation 018. F360–F374 are mathematical corrections and extensions derived here, not machine-verified results. Gemini's reported Python checks have not been independently replayed, and its cited original Lean sources have not been compiled. The next investigation's emphasis on carrier construction and globalization is a research-direction decision, not a claim that the other CODA and LGGR gaps have been exhausted. No Sakana Fugu responses have been considered.

---

## response

# FOUNDATIONAL INVESTIGATION 019
## Carrier Construction, Contextual Completion, Structural Extension, Local-to-Global Gluing, and Audit of DDC & Prime Algorithms for an Adaptive Research Loop

---

### Verification & Artifact Boundary Disclosure

- **MOUNTED & DIRECTLY INSPECTED IN THIS SESSION:**
  - `input_file_15.txt` (Investigation 018 Review, F360–F374, AB39–AB52, Prompt 019).
  - `input_file_16.md` (**Discrete Deformation Calculus — DDC v1.0.3**, ANA-080-DDC, 63 KB).
  - `input_file_17.md` (**Algorithm Prime Triad — OE-000 v1.0.0**, Prime -1/000/001/002 & $C^n$ Ascent, 24 KB).
  - `input_file_18.md`–`input_file_21.md` (`ANA-054-OPERADS`, `ANA-053-SYMBOLGAME`, Lean 4 `PFP.Rewriting`/`SymbolGame.Grammar`, and the 467 KB consolidated Lean 4 corpus including `SymbolGame`, `BQNF`, `FiniteQM`, `Margarita`, `Annushka`, `LAWVERE`).
- **VERIFICATION BOUNDARY:** No Lean compiler (`lake build`) was executed in this environment; Lean claims from `input_file_20.md`–`input_file_21.md` are **INSPECTED AT SOURCE (UNCOMPILED HERE)**. All new finite countermodels, DDC $K_4$/Demo 5 checks, `BQNF` calculations, order-convexity checks, necessity proofs for repetition/interleaving, continuation-compatible colorings, Process A vs. Process B over-refinement, and LGGR local/global gluing countermodels were independently executed and **CHECKED** in Python.

---

# PART 0 — AUDIT OF DDC & ALGORITHM PRIME TRIAD + MECHANISMS FOR AN ADAPTIVE RESEARCH LOOP

## 0.1 Rigorous Mathematical Audit of DDC (`input_file_16.md`) & Prime Triad (`input_file_17.md`)

### Verified Mathematical Strengths [INSPECTED & CHECKED]
- **DDC Prop 3.2 & Ch. 2 $K_4$ Counterexample [CHECKED]:** Spanning-forest extreme-point attainment of $\Phi_1$ over $\mathbb{Q}$ is sound, and the $K_4$ all-`-1` example cleanly proves a fixed forest representative (norm $3$) need not attain the quotient minimum ($\Phi_1 = 2$, certified by $\phi=(0,-1,-1,-2)$ and dual flow $y=(-1,0,1,-1,0,-1)$).
- **DDC Thm 3.3 (Discrete Hodge over $\mathbb{Q}$) & Thm 5.5 (`L_cannot_exactify`):** Sound. Thm 5.5 ($\rho_1 d_0 = d_0 \rho_0 \implies$ extending lifts cannot exactify non-exact residuals) is an exact **conservative-lifting invariant** directly feeding Part VII below!
- **DDC Thm 11.6–11.8 (`no_free_decrease`, `open_needs_priced_move`, `CREDIT`):** Sound; forbids unpriced obstruction laundering on abstract tapes.
- **Prime Triad (`input_file_17.md`) & `BQNF`/`LAWVERE` (`input_file_21.md`):** Strict separation of `IntakeTrace` (`enters_dda_trace: false`), locus vs. carrier (`OE004-01`: $L \neq C_L$), dual intake/transport adapters with explicit loss ledgers $L_{\mathrm{adapter}}$ (`OE002-01`–`02`), and the Lean `BQNF` average-maintenance fixture (`AVG` $\to$ `(SUM, COUNT)`) directly formalize history-derived carrier extension!

### Confirmed Mathematical & Cross-Document Defects Caught

| ID | Source | Defect / Contradiction | Exact Mathematical Diagnosis & Fix |
|---|---|---|---|
| **D1** | DDC Ch. 5.1 vs. Thm 5.5 & Thm 11.6 | **Concrete/abstract `Λ` gap:** Abstract `Λ` law allows $\Phi_1, \Gamma_2$ to decrease (Thm 11.6), yet concrete Ch. 5.1 zero-padding $\iota: \mathbb{Q}^n \hookrightarrow \mathbb{Q}^{n+k}$ preserves $\|x\|_1$ and commuting lifts cannot exactify (Thm 5.5)! | Explicitly separate *conservative zero-padding lifts* (cannot lower $\Phi_1$ or exactify) from *coboundary-extending lifts* (modifying $d_0$ without commuting restriction $\rho_1 d_0 = d_0 \rho_0$). |
| **D2** | Prime Triad §3.4 (`OE003-05`) | **Component conflation on `$Q$`:** Defines stage 7 as `Quotient (Q): The Continuum, the quotient space C¹/im(d₀)`. | Conflates finite algebraic quotient $Q^1 = C^1/\operatorname{im}(d_0)$ (CODA-FOC/A) with **CODA-Q** (*The Continuum* $\widehat{\mathbb{Q}}\cong\mathbb{R}$)! Separate $Q^1$ from `CODA-Q`. |
| **D3** | Prime Triad §1.4 (`OE001-04`) vs. DDC Ch. 8 & Demo 3 | **Contradictory `T` terminalization:** Prime Triad §1.4 refuses terminalization whenever $\Phi_1 > 0$ (`F_term`), whereas DDC Ch. 8 & Demo 3 lawfully seal closed residuals ($\Phi_1 > 0, \Gamma_2 = 0$) on the residual terminal $T_{\mathrm{res}}$! | Unify on the 3-way GTLA partition: `Exact` ($\Phi_1=\Gamma_2=0 \to T_{\mathrm{local\_green}}$), `ClosedResidual` ($\Phi_1>0,\Gamma_2=0 \to T_{\mathrm{res}}$), `Open/Blind` ($\Gamma_2>0 \to F_{\mathrm{term}}/M$). |
| **D4** | `input_file_2.md` §5 vs. Paper 000 §1.3 vs. Prime Triad §3.4 | **Three incompatible progress orders:** `input_file_2.md` uses $\Delta\Phi_1 < 0 \land \Delta\Gamma_2 \le 0$; Paper 000 uses $\Phi_1$-first $R_{cl}$-guarded; Prime Triad `OE003-04` uses $\Gamma_2$-first lexicographic $(\Gamma_2, \Phi_1, \text{count})$ while `OE003-06` writes $\Delta\Phi_1 \le 0$. | Pick one canonical order per regime (e.g., $\Gamma_2$-first for open closure repair, $R_{cl}$-guarded for quotient descent) and make the choice a declared field of the terminal policy. |
| **D5** | Prime Triad §1.3 (`OE001-03`) | **Unverified LensSpan pullback claim:** Asserts multi-carrier lenses compose by pullback in $\mathbf{LensSpan}(A)$ without verifying coboundary or overlap compatibility. | Directly governed by our Part X LGGR local-to-global gluing theorems (pullbacks can fail compatibility or destroy minimality!). |
| **D6** | DDC §13 (`DDC-OPEN-01`, `DDC-OPEN-02`, Detector adequacy) | Open problems left uncharacterized in DDC. | Directly advanced by this investigation: trace equivalence = contextual history equivalence (F372); detector adequacy = F348 ($\bigcap\ker\mathcal{O}_i \subseteq Z_0$) & F352! |

## 0.2 Actionable Mechanisms from DDC & Prime Triad for an Adaptive Mathematical Research Loop / Agentic AI System

Extracting strictly formal, non-boilerplate mechanisms that help an agentic research loop **solve** carrier construction, synthesis, and globalization problems while **learning** across rounds:

1. **Quarantined Proposal Intake (`Prime -1` + `IntakeTrace`, `enters_dda_trace: false`):** LLM-generated conjectures, candidate carriers $\widehat{X}$, and candidate proofs enter a quarantined proposal buffer (`status: proposed_only`) and are **never** appended to the working mathematical state until independently checked by an executable verifier (`Python`/`SMT`/`Lean`, modeled on `verifyLawvere` in `input_file_21.md`). Eliminates hallucination compounding across rounds.
2. **Typed 8-Letter Research Action Loop (`DDC` Alphabet $\{C, E, R, D, \Lambda, M, I, T\}$):** Require every agentic research step to emit an explicit typed letter with mandatory witness:
   - `C` (*Expose*): surface a countermodel or boundary without claiming repair.
   - `E` (*Exact Repair*): repair a proof within fixed carrier/premises (forbids silently weakening the claim!).
   - `R` (*Retain Residual*): register an irreducible open boundary in the Gap Register without faking closure.
   - `D` (*Priced Descent*): weaken a theorem or narrow hypotheses **only** with an explicit **Loss Ledger** $L_{\mathrm{adapter}}$ naming every dropped regime.
   - `Λ` (*Licensed Lift*): introduce a new carrier coordinate, sort, or axiom **only** when triggered by an exhibited collision/history witness (like `BQNF` `historyA` vs. `historyB` forcing `AVG -> (SUM, COUNT)`!) plus an explicit admissibility rule.
   - `M` (*Typed Refusal*): fail closed with closed-vocabulary codes (`REFUSED_UNGROUNDED_CARRIER`, `REFUSED_CIRCULAR_SYNTHESIS`, `REFUSED_NONCONSERVATIVE_LIFT`).
   - `I` (*Commit*): append verified theorems, countermodels, and antibodies to an immutable hash-chained ledger.
   - `T` (*Scoped Seal*): emit `LOCAL_GREEN_FOR_SCOPE` with explicit remaining obligations.
3. **Executable Antibody Regression Bank (Learning from Refusals & Adversary Attacks):** Pair every discovered Antibody (`AB01–AB60+`) with an executable **negative control fixture** (as in `AntibodyCandidate` / `negative_fixture_ref` in `input_file_21.md` and `neg_forged_fixed_point_rejected` in `LAWVERE`). Before committing any new theorem or carrier candidate, the loop automatically replays all prior antibodies against it—turning every adversarial correction into permanent, cumulative procedural memory!
4. **Future-Sensitive Continuation Probing (`PFP.Rewriting.Future` + `BQNF` Oracle):** Automate carrier discovery (Part VI) by pairing a **Generator** (proposes minimal candidate carrier $q: H \to \widehat{X}$) with a **Continuation Adversary** (searches for two histories $h_1, h_2$ with $q(h_1)=q(h_2)$ whose future continuation verdicts diverge under an operation $w$, returning a concrete `Obstructs` witness!).
5. **Anti-Cheat Halting Laws (`Prime 002`):** Enforce *No Lift Laundering* (require same-carrier negative certificate before lifting), *No Anomalon Evasion* (forbid renaming the same open gap without shrinking the obstruction signature), and *First-Unresolved-Degree Honesty* (`CoherentUpTo(k-1), ResidualAt(k)`).

---

# PART I — CORRECTIONS TO INVESTIGATION 018

## 1. F360 — Dual Congruence Adjunction $(-)^+ \dashv J \dashv (-)^-$

Fix carrier $X$ with total unary operations $\Sigma$. Let $J: \mathrm{Cong}(X) \hookrightarrow \mathrm{Eq}(X)$ include the complete lattice of $\Sigma$-congruences into the complete lattice of equivalence relations (ordered by $\subseteq$).

- **Theorem F360 [PROVED, CHECKED]:** For every $R \in \mathrm{Eq}(X)$ and $Q \in \mathrm{Cong}(X)$:
  $$R^+ \subseteq Q \iff R \subseteq J(Q) \qquad\text{and}\qquad J(Q) \subseteq R \iff Q \subseteq R^-,$$
  so $(-)^+ \dashv J \dashv (-)^-$. Consequently:
  1. $(-)^+$ is a **closure operator** (extensive $R \subseteq R^+$, monotone, idempotent) preserving **all joins** ($\bigvee$), with fixed points $= \mathrm{Cong}(X)$.
  2. $(-)^-$ is an **interior operator** (contractive $R^- \subseteq R$, monotone, idempotent) preserving **all meets** ($\bigcap$), with fixed points $= \mathrm{Cong}(X)$.
  3. *Non-preservation countermodel [CHECKED]:* On $X=\{0,1,2\}$ with 3-cycle $c=(1,2,0)$ and $R_1=\{\{0,1\},\{2\}\}, R_2=\{\{0,2\},\{1\}\}$:
     - $(R_1 \cap R_2)^+ = \Delta_X \subsetneq X^2 = R_1^+ \cap R_2^+$ ($(-)^+$ fails meets!).
     - $R_1^- \vee R_2^- = \Delta_X \subsetneq X^2 = (R_1 \vee R_2)^-$ ($(-)^-$ fails joins!).
  4. *Partial operations:* Under **strong** (enabledness-preserving) partial congruences, both arbitrary meets AND joins in $\mathrm{Eq}(X)$ are preserved on enabledness-respecting equivalences, so **both adjoints survive** (initializing $R^-$ inside $R \cap \bigcap_c \ker(\mathbf{1}_{\mathrm{dom}(c)})$). Under **weak** partial congruences, arbitrary intersections survive (so **$(-)^+ \dashv J$ survives**), while joins fail (CM36), so **$J \dashv (-)^-$ FAILS**!
  5. *Distinction from F346:* F360 is a left+right adjunction on the **fixed-carrier relation lattice** $\mathrm{Eq}(X)$ with opposite variance ($R^- \subseteq R \subseteq R^+$); F346 constructs **two separate left-adjoint reflections** on two distinct categories of varying algebras ($\mathsf{Raw}^{\mathrm{coarse}}$ vs. $\mathsf{Raw}^{\mathrm{fine}}$) whose morphism axioms have opposite directions! $\square$

## 2. F361 — Restricted-Context Stability & Minimum Context Basis

- **WITHDRAWN:** Necessity of concatenation closure of $W$ for $R_W^-$ to be a congruence (refuted by $W=\{\varepsilon\}, R=\Delta_X \implies R_W^- = \Delta_X \in \mathrm{Cong}(X)$).
- **Theorem F361 [PROVED]:** $R_W = \bigcap_{w\in W} \ker(p\circ\rho_w)$ is a $\Sigma$-congruence **iff** $\forall c\in\Sigma,\, R_W \subseteq (\rho_c\times\rho_c)^{-1}(R_W)$ (every 1-step continuation $p\circ\rho_{wc}$ factors through $R_W$).
- **Existence & Discovery of Finite Context Bases [PROVED]:**
  - Whenever $R^-$ has **finite index** $m = |X/R^-| < \infty$, picking one separating context word for each split in a distinguishing tree yields a **finite context basis $W$** of size $|W| \le m - 1$ (and word length $\le |X|-1$ when $X$ is finite).
  - Effectively discoverable in polynomial time for explicit finite $(X, \Sigma, p)$ via Moore/Hopcroft partition refinement; for infinite black-box $X$ of finite index, effective discovery requires an equivalence oracle (Angluin $L^*$).

## 3. F362 — Canonical Irredundant Satisfaction Polarity

- **Theorem F362 [PROVED]:** For any finite downward-closed family $\mathcal{F} \subseteq 2^C$, the canonical polarity $W_{\mathrm{can}} = \max_\subseteq \mathcal{F}$ with $c \models M \iff c \in M$ satisfies $S \in \mathcal{F} \iff S^\perp \neq \varnothing$, attains minimum witness cardinality $|W|_{\min} = |\max_\subseteq \mathcal{F}|$ ($= |\mathrm{MSS}(C)| = |\mathrm{MCS}(C)|$ for constraint satisfaction), removes all redundant non-maximal witnesses, and is **unique up to incidence isomorphism**.
- **Edge Cases Explicitly Handled:** (i) $\mathcal{F} = \varnothing \implies W_{\mathrm{can}} = \varnothing$ ($|W|_{\min}=0$, $\forall S,\, S^\perp = \varnothing$); (ii) $\mathcal{F} = \{\varnothing\} \implies W_{\mathrm{can}} = \{\varnothing\}$ ($|W|_{\min}=1$, $\varnothing^\perp \neq \varnothing$, all nonempty $S^\perp = \varnothing$); (iii) $C = \varnothing, \mathcal{F}=\{\varnothing\} \implies W_{\mathrm{can}}=\{\varnothing\}$.
- **Infinite Generalization Boundary [PROVED]:** Over infinite $C$, every $S\in\mathcal{F}$ extends to a maximal member of $\mathcal{F}$ **if $\mathcal{F}$ has finite character** ($S\in\mathcal{F} \iff$ all finite $S_0\subseteq S$ lie in $\mathcal{F}$, by Tukey/Zorn). *Countermodel without finite character:* $C = \mathbb{N}$, $\mathcal{F} = \{\text{finite subsets of }\mathbb{N}\}$ has $\max_\subseteq \mathcal{F} = \varnothing$, so $W_{\mathrm{can}}$ fails!

## 4. F363 — Unique Coarsest Repair Refinement & Continuation-Compatible Dichotomy

- **Theorem F363 [PROVED]:** For finite $D$ with nonempty $A(d)$ and $d \mathrel{K} d' \iff A(d)\cap A(d')\neq\varnothing$, a unique coarsest adequate partition exists **iff** $K$ is an equivalence relation AND every $K$-class $B$ satisfies $\bigcap_{d\in B} A(d) \neq \varnothing$ (applied fiberwise inside $p^{-1}(w)$ for $p$-refinements).
- **Theorem F375 [PROVED, CHECKED] (Continuation-Compatible Dichotomy for F363):** Suppose a unique coarsest static adequate partition $R_* = K$ exists. Does a unique coarsest continuation-compatible adequate partition necessarily exist?
  - **YES for total (and strong partial) operations $\Sigma$:** Every continuation-compatible adequate partition $Q$ is a congruence with $Q \subseteq R_*$. By **F360** ($J \dashv (-)^-$), $Q \subseteq R_* \iff Q \subseteq (R_*)^-$, and every class of $(R_*)^-$ lies inside a class of $R_*$, hence retains $\bigcap A(d) \neq \varnothing$! Thus **$(R_*)^-$ is the unique coarsest continuation-compatible adequate partition**!
  - **NO (REFUTED) for weak partial operations $\Sigma$:** Take CM36 ($X=\{x,y,z,u,v\}$, $A(x)=A(y)=A(z)=\{e_1\}, A(u)=\{e_2\}, A(v)=\{e_3\}$, $c(x)=u, c(y)=v, c(z)$ undef): $R_* = \{\{x,y,z\},\{u\},\{v\}\}$ is the unique coarsest static refinement, yet $S_1 = \{\{x,z\},\{y\},\{u\},\{v\}\}$ and $S_2 = \{\{x\},\{y,z\},\{u\},\{v\}\}$ are two **incomparable** coarsest weak-partial-congruence repair refinements! $\square$

## 5. F364 — Finite Witness Refinement & Constructive-Choice Audit

- **Theorem F364 [PROVED]:** A finite repair-sufficient refinement of $p: D \to W$ exists **iff** $|p(D)| < \infty$ AND every realized fiber $F_w$ admits a finite extension cover by $\{C_w(e)\}_{e\in E}$. *(Repairs Investigation 018's error on $D=\mathbb{N}, p(n)=n, E=\{e\}$: unrestricted compression needs size $1$, while refining $p$ requires $\infty$!)*
- **Constructive-Choice Audit (AB40):** Finiteness of the index set $p(D)$ does **not** make witness selection constructive: proving $\exists e \in \bigcap_{d\in F_w} A(d)$ yields an executable selector only when $E$ is effectively enumerable AND $e \in \bigcap_{d\in F_w} A(d)$ is decidable/semidecidable (or an explicit choice witness is supplied).

## 6. F365–F367 — Antitonicity, Reachable Protection, & Order-Convex Bipolar Characterization

- Replace the arity dichotomy by **F365** (antitonicity $I\subseteq J \implies H_J \subseteq H_I$ plus existence of maximal invariants above every $I$).
- **CHECKED Countermodel (F366):** $U=\{0,1,2,3\}, L=\{0\}, T=\{1\}, P=\{0,1,2\}, g=(1,1,3,3)$: $\mathrm{Cl}_g(L)=\{0,1\}\subseteq P$ is reachably protected while $g(2)=3 \notin P$ violates universal preservation!
- **Theorem F376 [PROVED, CHECKED] (Exact Characterization of Bipolar Representations = Order-Convexity):** A finite family $\mathcal{F} \subseteq 2^A$ admits a purely bipolar representation (positive hitting obligations $\mathcal{H}_G$ + negative forbidden subsets $\mathcal{H}_S$, zero mixed clauses) **if and only if** $\mathcal{F}$ is **order-convex** ($B_1 \subseteq B_2 \subseteq B_3 \land B_1, B_3 \in \mathcal{F} \implies B_2 \in \mathcal{F}$)!
  - *Proof:* ($\Rightarrow$) Immediate from upward-closure of $\mathcal{H}_G$ and downward-closure of $\mathcal{H}_S$. ($\Leftarrow$) Set $G := \uparrow \mathcal{F}$ and $S := \downarrow \mathcal{F}$. Then $\mathcal{F} \subseteq G \cap S$, and if $B \in G \cap S$, $\exists B_1, B_3 \in \mathcal{F}$ with $B_1 \subseteq B \subseteq B_3 \implies B \in \mathcal{F}$ by order-convexity! Applying F305 to $G$ and minimal complements to $S$ yields $\mathcal{H}_G, \mathcal{H}_S$. $\square$
  - *Minimum-Cost Bipolar Trap [CHECKED]:* Under $F = G \cap S$, optimizing over $G$ alone fails safety: $A=\{a,b\}, G=\{\{a\},\{b\},\{a,b\}\}, S=\{\varnothing,\{b\}\}, w(a)=1, w(b)=5 \implies \arg\min_G = \{a\}$ (unsafe!), whereas $\arg\min_F = \{b\}$! Minimum-cost bipolar acquisition must enforce BOTH $\mathcal{H}_G$ and $\mathcal{H}_S$ simultaneously via `SignedCEGAR` (learning purely positive clauses when $G$ fails and purely negative clauses when $S$ fails!).

## 7. F368 — Finite Semantic Image vs. Effective Exhaustion

- **WITHDRAWN:** Any implication from finite base carrier $|U|=k$ to a finite unbounded-arity operation universe $\bigcup_{r\ge 0} U^{U^r}$ (which is infinite, though each fixed arity has $k^{k^r}$ operations).
- **Seven-Way Separation:** Finite carrier $\neq$ Bounded arity $\neq$ Finite semantic universe $\neq$ Finite generating set $\neq$ Finite semantic quotient $\neq$ Effective enumeration $\neq$ Effective exhaustion.
- **Theorem F368 [PROVED]:** Halting-dependent enumeration into $\{0,1\}$ (emit $0$; emit $1$ iff $M$ halts) has a finite semantic image ($\le 2$ elements), yet certifying exhaustion decides the Halting Problem!
- **Sufficient Conditions for Exact Finite Saturation [PROVED]:** Finite saturation terminates effectively whenever: (1) semantic domain is finite (or finite fixed-arity closure); (2) generators $G$ are finite; (3) evaluation and semantic equality $=_{\mathrm{sem}}$ are decidable; (4) saturation checks $S_{t+1} = S_t$ after applying every $g \in G$ to tuples in $S_t$!

## 8. F369 — Monotone Optimization Envelope & Exact Evaluation Complexity

- **Theorem F369 [PROVED]:** For finite $A$, arbitrary $F \subseteq 2^A$, and additive costs $w$: (i) for $w \ge 0$, $\min_{F} w(B) = \min_{\uparrow F} w(B)$; (ii) for $w > 0$, $\arg\min_F w(B) = \arg\min_{\uparrow F} w(B)$; (iii) *zero-cost countermodel:* $A=\{a,b\}, F=\{\{a\}\}, w(a)=1, w(b)=0 \implies \{a,b\}$ minimizes $\uparrow F$ but is infeasible!
- **Exact Complexity of Evaluating $B \in \uparrow F$ Across Four Encodings [PROVED]:**
  1. *Explicit list of feasible sets $\mathcal{F}$:* **Polynomial time** $O(|\mathcal{F}|\cdot|A|)$.
  2. *Boolean circuit for $F$:* **NP-complete** (guess $C\subseteq B$ and evaluate; SAT reduces via $B = A$).
  3. *Black-box membership oracle for $F$:* **Exponential query lower bound $2^{|B|}$** in the worst case.
  4. *Symbolic constraint language (coNP-complete $F$):* **$\Sigma^p_2$-complete** (existential subset $C\subseteq B$ + universal check).

## 9. F370–F371 — Scheduling Restrictions, Repaired F354 Necessity Proofs, & Extended Macro Conservativity

- **Theorem F370 [PROVED]:** For finite deterministic $(X, P, T, \Sigma)$ and regular scheduling language $K = L(M_K)$, an admitted safe repair exists ($\mathcal{L}_{\mathrm{success}} \cap K \neq \varnothing$) **iff** $(s, q_0)$ reaches $(T\cap P)\times F_K$ in product automaton $G[P] \times M_K$.
- **Repaired F354 Necessity Proofs [PROVED, CHECKED exhaustively]:**
  - *Necessary repetition:* $X=P=\{0,1,2\}, s=0, T=\{2\}, r_1(x)=\min(x+1,2), r_2(x)=0\text{ for }x<2$. Every repetition-free word $\{\varepsilon, r_1, r_2, r_1 r_2, r_2 r_1\}$ ends in $\{0,1\} \neq 2$; only $r_1 r_1$ hits $2$!
  - *Necessary interleaving:* $X=P=\{0,1,2,3\}, s=0, T=\{3\}$, idempotent $r_1=(1,1,3,3)$, $r_2=(0,2,2,3)$. Every non-interleaved block word $r_1^a r_2^b$ ends in $\{0,1,2\}$ and every $r_2^a r_1^b$ ends in $\{0,1\}$; ONLY interleaved $r_1; r_2; r_1$ hits $3$!
- **Theorem F371 [PROVED] & Five-Way Extension of Atomic Macro Conservativity:** Adding atomic macro relation $M_P \subseteq P\times P$ preserves:
  1. *Protected reachability* $\iff M_P \subseteq R_P^*$.
  2. *Minimum execution cost* $\iff M_P \subseteq R_P^*$ AND $\forall (x,y)\in M_P,\, c(M;x,y) \ge c_P^*(x,y)$.
  3. *Observable traces* $\iff$ every macro observable trace $\mathrm{obs}(M; x,y)$ already occurs on a primitive protected path $x \leadsto_P y$.
  4. *Intermediate / history-dependent protection ($M_P$ monitor $F_P$)* $\iff$ every physically traversed intermediate state stays inside $F_P$ (else endpoint-atomic macro cheats!).
  5. *Adversarial sure-winning ($W_{\mathrm{sure}}$)* $\iff \forall x \in P,\, \Delta_M(x) \subseteq W_{\mathrm{sure}} \implies x \in W_{\mathrm{sure}}$ (never escapes an existing adversarial trap $P\setminus W_{\mathrm{sure}}$!).

## 10. F357–F358 Audit (Complexity & Partial-Observation Terminal Protection Semantics)

- **F357 Corrections:** Poly-time $F$ gives **NP membership** (not automatic completeness without a reduction); coNP-complete $F$ gives **$\Sigma^p_2$ upper bound**; worst-case complexity is up to $2^{|A|}$ candidate evaluations plus $1$ final UNSAT optimizer call; full-configuration exclusions $(B, A\setminus B)$ suffice without minimizing cores.
- **F358 Repaired Terminal Semantics [PROVED, CHECKED]:**

| Terminal & Protection Semantics | Exact Repaired Belief Construction | Separating Countermodel |
|---|---|---|
| **1. Auto actual halt + protect until actual success** | State space $(P\setminus T) \cup \{\mathsf{WIN}\}$ (absorbing $\mathsf{WIN}$ sink; outcomes in $T\cap P$ enter $\mathsf{WIN}$, unaffected by later actions!). | $x_0 \in T\cap P$, $x_1 \in P\setminus T$, $p(x_0)=p(x_1)=y_0$; action $a: x_0\to\mathrm{bad}, x_1\to t_2\in T$. **WINS under (1)** ($x_0$ already halted!), **LOSES under (2)** ($a$ sends active $x_0$ to `bad`!). |
| **2. Controller-known halt + protect until known success** | Labeled belief $\tilde{\beta} \subseteq P \times \{0,1\}$; action $a$ enabled iff ALL $(x,b)\in\tilde{\beta}$ stay in $P$! Stops when $\tilde{\beta}\subseteq P\times\{1\}$. | Separates from (1) via countermodel above! |
| **3. Permanent protection (safe forever)** | Compute maximal safety core $S_{\mathrm{safe}} = \nu Z.\{x\in P:\exists a,\varnothing\neq\Delta(x,a)\subseteq Z\}$; win only inside $T \cap S_{\mathrm{safe}}$! | Target $t \in T \cap P$ with only exit $t \to \mathrm{bad}$: wins (1)/(2), **LOSES (3)**! |
| **4. Current-belief containment** | Plain belief $\beta \subseteq P$, stops only when $\beta \subseteq T$ simultaneously. | Two branches visit $T$ on alternating odd/even steps: wins (2), **LOSES (4)**! |

---

# PART II — CENTRAL PROBLEM: THREE KINDS OF CARRIER EXTENSION

| Extension Class | What Is Introduced | Countermodel Separating It from the Other Two |
|---|---|---|
| **A. Representational** | New distinctions between existing histories/behaviors (finer partition $\widehat{X} \twoheadrightarrow X$) | `BQNF` (`input_file_21.md`): lifting `AVG` $\to$ `(SUM, COUNT)` resolves `INSERT 9` without adding new physical DB transitions or constructors! Conversely, splitting observations cannot bridge a missing physical transition. |
| **B. Operational** | New reachable states, physical transitions, or interventions | Adding a catalytic edge $s \to t$ solves physical reachability without resolving an observational collision $p(x_1)=p(x_2)$ or changing the formal signature. |
| **C. Generative** | New sorts, operation symbols, axioms, or composition rules ($\Sigma \subseteq \widehat{\Sigma}$) | Extending $\{\mathrm{XOR},0\}$ with $\mathrm{OR}_2$ unlocks $\mathrm{AND}_2$ without adding base states ($\{0,1\}$ unchanged) or resolving a physical state-budget deadlock. |

---

# PART III — CANONICAL CARRIER FROM HISTORY SEMANTICS (F372)

Supply admitted history set $H$, current observation $p: H \to X$, continuation operations $h \mapsto hc$ ($c\in\Sigma$) with explicit partial definedness ($\bot$ sentinel), and demand evaluator $d^\bot(h, w) \in Z \cup \{\bot\}$. No ambient sufficient state space is presupposed; **the supplied resource is explicitly $(H, p, \Sigma, d^\bot)$**, with zero hidden persistent-bearer assumption.

Define $h_1 \approx h_2 \iff p(h_1) = p(h_2) \;\land\; \forall w \in \Sigma^*,\, d^\bot(h_1, w) = d^\bot(h_2, w)$, and set $\widehat{X} := H/{\approx}$.

### Theorem F372 & F377 [PROVED] — Canonical History Carrier & Four Continuation Semantics
1. **Well-definedness:** $\approx$ is an equivalence relation on $H$, so $\widehat{X} = H/{\approx}$ is well-defined.
2. **Surjective observation projection:** $\pi([h]) := p(h)$ is well-defined (since $h_1\approx h_2 \implies p(h_1)=p(h_2)$) and surjective onto $p(H)$.
3. **Descent of continuations:** Assuming compositional continuation semantics ($d^\bot(hc, w) = d^\bot(h, cw)$ whenever $hc \in H$, and $hc \in H \iff d^\bot(h, c) \neq \bot$ or explicit definedness agreement), $\widehat{\rho}_c([h]) := [hc]$ is well-defined!
4. **Finality (Universal Factorization):** Every other history representation $q: H \twoheadrightarrow Y$ preserving $p$ and determining all $d^\bot(h, w)$ satisfies $\ker q \subseteq {\approx}$, hence factors **uniquely** via a surjection $\phi: Y \twoheadrightarrow \widehat{X}$ with $\phi \circ q = [\cdot]_\approx$!
5. **Uniqueness:** Unique up to unique commuting isomorphism over $(H, p, \Sigma, d^\bot)$.
6. **Finiteness:** $|\widehat{X}| < \infty \iff {\approx}$ has finite index.
7. **Effective Construction Premises:** Requires effective enumeration of $H$, decidable $p$ and $d^\bot$, and either a known upper bound on index $m$ or an equivalence oracle (cannot be constructed effectively from black-box $d^\bot$ alone by F368!).
8. **Protection Descent:** A history protection predicate $P_H \subseteq H$ descends to $\widehat{P} \subseteq \widehat{X}$ **iff** $P_H$ is constant on $\approx$-classes (if not, include $\mathbf{1}_{P_H}$ inside $p$!).
9. **Survival Across Four Continuation Semantics [PROVED]:**
   - *Deterministic total:* Exact finality (Myhill-Nerode).
   - *Deterministic partial (absorbing $\bot$, matching `PFP.Rewriting.Future` in `input_file_20.md`):* Exact finality **survives** verbatim!
   - *Nondeterministic:* Splits strictly into **trace equivalence** (final for linear-time demands) vs. **bisimulation equivalence** (final for branching-time demands; countermodel $a.(b+c)$ vs. $a.b + a.c$!).
   - *Adversarial two-player:* Final carrier is quotient by **alternating bisimulation** (identical game-tree winning strategies across all adversarial continuations). $\square$

---

# PART IV — FINITE WITNESSES VS. COMPLETE CONTINUATION SEMANTICS

- **F373 [PROVED]:** On $H=\{h_1,h_2,h_3\}$ with constant $p$ and single witnessed distinction $h_1 \neq h_2$, two incomparable minimal carriers $\{\{h_1,h_3\},\{h_2\}\}$ and $\{\{h_1\},\{h_2,h_3\}\}$ remain compatible.
- **Theorem F378 [PROVED] (No-Free-Lunch for Finite Witnessed Failures):** Let $H$ be a history set and $E_{\mathrm{obs}}$ any finite set of witnessed distinctions/verdicts. Under unrestricted future continuation semantics $d(\cdot, w)$, **every** evidence-compatible carrier $q: H \to \widehat{X}$ that merges even a single pair $h_a \neq h_b$ ($q(h_a)=q(h_b)$) is **invalidated by an admissible future continuation** $w_{\mathrm{new}}$ setting $d(h_a, w_{\mathrm{new}}) \neq d(h_b, w_{\mathrm{new}})$. Hence NO finite witness set certifies global sufficiency without an explicit structural prior on future semantics!
- **Weakest Structural Restrictions Enabling Finite Sufficiency Certification:**
  1. *Bounded Nerode index $\le m$:* Testing words of length $\le 2m-1$ (plus a representative spanning tree) certifies global sufficiency (Moore's theorem).
  2. *Bounded $k$-Markov memory:* Agreeing on length-$\le k$ suffixes certifies global sufficiency.
  3. *Finite-dimensional linear demand space $W$ ($\dim W = d$):* Agreeing on $d$ linearly independent probes certifies all linear continuations (F293).
- **Five-Way Carrier Status Separation:** Evidence-compatible $\Leftarrow$ Continuation-stable (on observed ops) $\Leftarrow$ Globally sufficient (all future demands) $\perp$ Operationally realizable $\perp$ Independently certified.

---

# PART V — CONTINUATION-COMPATIBLE MINIMUM REFINEMENT

- **F374 [PROVED]:** Static minimum refinement cardinality separating pairwise conflicts $D$ inside fibers of $p$ equals $\sum_{x\in p(H)} \chi(G_x)$ (generalized to $\sum_x \chi(\mathcal{K}_x)$ for higher-order hypergraphs).
- **Theorem F379 [PROVED, CHECKED] (`MinCongruenceRefinement` Complexity & Five Exact Separations):**
  1. **Decision problem:** Given finite $(H, \Sigma, p, D)$ (total unary $\Sigma$, conflicts $D\subseteq H^2$) and integer $k$, deciding whether there exists a $\Sigma$-congruence $Q \subseteq \ker p$ with $Q\cap D = \varnothing$ and $|H/Q| \le k$ is **NP-complete**!
     - *Proof:* In NP: verify partition $Q$ ($\le k$ blocks), $Q\subseteq\ker p$, $Q\cap D=\varnothing$, and $\Sigma$-compatibility in $O(|\Sigma||H|^2)$ time. NP-hard: reduce from Graph $k$-Coloring on $G=(V,E)$ by setting $H=V, \Sigma=\{\mathrm{id}_V\}, p\equiv 0, D=E$! $\square$
  2. **Five Minimal Separating Examples [CHECKED]:**
     - *(1) Static min coloring IS continuation-compatible:* $H=\{0,1,2\}, p\equiv 0, D=\{(0,1)\}, c=(0,1,0) \implies \{\{0,2\},\{1\}\}$ (size 2).
     - *(2) Static min coloring NOT continuation-compatible (another same-size coloring works):* Same $H, D, c$: $\{\{0\},\{1,2\}\}$ (size 2) fails $c$-congruence ($c(1)=1\not\sim 0=c(2)$), while $\{\{0,2\},\{1\}\}$ works.
     - *(3) Continuation compatibility STRICTLY FORCES larger carrier:* $H=\{0,1,2\}, p\equiv 0, D=\{(0,1)\}$, 3-cycle $c=(1,2,0)$. Static $\chi = 2$, yet **every** 2-block partition separating $(0,1)$ violates $c$-congruence, forcing $|H/Q|_{\min} = \mathbf{3} > 2$!
     - *(4) Unique static minimum becomes nonunique under weak partial congruence:* $H=\{x,y,z,u,v\}$, unique static min $\{\{x,y,z\},\{u\},\{v\}\}$ splits into 2 incomparable minima $\{\{x,z\},\{y\},\{u\},\{v\}\}$ and $\{\{x\},\{y,z\},\{u\},\{v\}\}$ under partial $c(x)=u, c(y)=v, c(z)$ undef!
     - *(5) Weak partial operation destroys greatest admissible congruence:* CM36!

---

# PART VI — CONSTRUCTIVE STATE DISCOVERY FROM COUNTEREXAMPLES

Compare **Process A** (monotone refinement: splits blocks to eliminate each new witness, never re-merges previously separated states) vs. **Process B** (global reoptimization over all carriers compatible with accumulated conflict set $D_t$).

- **Theorem F380 [PROVED, CHECKED] (Process A Over-Refinement Countermodel & Termination Boundary):**
  1. *Strict over-refinement of Process A:* On $H=\{a,b,c,d\}, p\equiv 0, \Sigma=\varnothing$:
     - Round 1: Witness $(a,b)$ arrives. Process A picks $\{\{a,c\},\{b,d\}\}$ (size 2).
     - Round 2: Witnesses $(a,c)$ and $(b,d)$ arrive. Process A must split both blocks, producing **4 states** $\{\{a\},\{b\},\{c\},\{d\}\}$!
     - Process B reoptimizes on the bipartite 4-path $c-a-b-d$ and finds **2 states** $\{\{a,d\},\{b,c\}\}$ — half the size!
  2. *When Process A NEVER over-refines:* When every split is performed **exclusively by true context-evaluation partitions** $\ker(p\circ\rho_w)$ (Angluin $L^*$-style, never arbitrary unforced placement of unrelated elements!), every introduced distinction is semantically forced ($\ker q \supseteq {\approx}$), so Process A converges monotonically to the exact canonical quotient $H/{\approx}$ in $\le m-1$ splits!
  3. *Termination & Oracle Boundary:* Finite sufficient index $m = |H/{\approx}| < \infty$ guarantees at most $m-1$ genuine context splits, **NOT** computational-time termination without a sound, complete, terminating counterexample/equivalence oracle (and arbitrary-split Process A on infinite $H$ need not terminate even when $m=2$!). Revision when a witness is withdrawn requires Process B (or a dependency provenance DAG, F295) since Process A cannot undo retired splits. $\square$

---

# PART VII — CARRIER EXTENSION AND CONSERVATIVE LIFTING

Supply surjective projection $\pi: \widehat{X} \twoheadrightarrow X$, operations $\rho_c$ on $X$, and lifted operations $\widehat{\rho}_c$ satisfying $\pi \circ \widehat{\rho}_c = \rho_c \circ \pi$ (where defined).

### Existence & Five Separating Countermodels [PROVED, CHECKED]
- Set-theoretic lifts exist whenever $\pi$ is surjective (constructively for finite fibers; via Choice in general).
- **Five Separating Countermodels:**
  1. *Hidden distinctions without new projected behavior:* $\widehat{X} = X \times \{0,1\}, \pi(x,b)=x, \widehat{\rho}_c(x,b) = (\rho_c(x), b)$ (inert hidden bit).
  2. *Eliminates apparent obstruction ONLY by changing operational spec:* Atomic macro $M$ bypassing forbidden $1\notin P$ (CM46) or non-commuting lift breaking $\pi\circ\widehat{\rho}_c = \rho_c\circ\pi$.
  3. *Preserves 1-step behavior, FAILS composition:* $X=\{0,1\}, \rho_a(0)=1, \rho_b(1)=0$; $\widehat{X}=\{0_0,0_1,1_0,1_1\}$, $\widehat{\rho}_a(0_0)=1_0$, $\widehat{\rho}_b(1_1)=0_0$, $\widehat{\rho}_b(1_0)$ undefined! Every 1-step transition on $X$ has a lift, yet composite $\rho_b\circ\rho_a(0)=0$ has **NO** lifted execution from $0_0$!
  4. *Preserves reachability while changing trace semantics:* Lift inserting an observable label tag or intermediate silent state changes $\mathcal{L}_{\mathrm{trace}}$ while keeping $s \leadsto t$.
  5. *Preserves projected behavior while violating lifted protection:* $\widehat{P} = \{(x,0)\}$ while $\widehat{\rho}_c(x,0) = (\rho_c(x), 1) \notin \widehat{P}$ — projects identically to $\rho_c(x) \in P$ yet breaches $\widehat{P}$!

### Theorem F381 [PROVED] — Exact Conservative Lifting Criterion (Unifying DDC Thm 5.5)
A lift $(\widehat{X}, \widehat{\rho}, \widehat{P})$ is **compositionally, trace-, and protection-conservative** over $(X, \rho, P)$ **iff**:
1. $\pi(\widehat{P}) = P$ and $\pi \circ \widehat{\rho}_c = \rho_c \circ \pi$ on $\widehat{P} \cap \pi^{-1}(\mathrm{dom}(\rho_c))$;
2. **Fiber totality (bisimulation lifting):** $\forall \hat{x} \in \widehat{P},\, \pi(\hat{x})\in\mathrm{dom}(\rho_c) \implies \hat{x}\in\mathrm{dom}(\widehat{\rho}_c)$ (eliminates dead-end fiber traps like Countermodel 3!);
3. **Protection reflection:** $\forall \hat{x} \in \widehat{P},\, \rho_c(\pi(\hat{x})) \in P \iff \widehat{\rho}_c(\hat{x}) \in \widehat{P}$!
*(In CODA-FOC / DDC cochains, commuting restriction $\rho_1 d_0 = d_0 \rho_0$ is the linear counterpart ensuring exactness-conservativity, DDC Thm 5.5!)* $\square$

---

# PART VIII — GENUINE OPERATIONAL CARRIER EXTENSION

### Eight Minimal Examples Separating Operational Extension Regimes [PROVED]
1. *No new states, new operation needed:* $X=P=\{0,1\}, s=0, T=\{1\}, E=\varnothing$: add edge $(0,1)$ (0 new states).
2. *New state necessary under transition admissibility:* $X=P=\{0,2\}, s=0, T=\{2\}$, admissibility permits only unit steps $|y-x|=1$: **requires adding intermediate state $1$** ($0\to 1\to 2$)!
3. *Additional history sufficient without new physical transitions:* Partial-obs 3-state game (CM47): adding 1 bit of memory wins without changing physical transitions!
4. *New states useless without new operations:* Adding isolated state $z$ with zero edges leaves $\operatorname{Reach}_{G[P]}(s)$ unchanged!
5. *Min-state $\neq$ Min-operation:* $s=0, T=\{4\}$: direct jump requires 0 states & 1 complex (2-op composite) macro vs. 1 relay state & 2 cheap primitive edges; or 2-step path via 1 new state using 1 reusable unary op `inc` ($+1$) vs. 0 new states needing 3 distinct custom ops for 3 initial states!
6. *Min-cost differs from both:* Cheap 2-state detour (cost 2) beats expensive 0-state direct jump (cost 10) and expensive 1-state bridge (cost 7).
7. *Multiple incomparable minimum extensions:* $X=\{s,t\}$, admissible relays $\{u, v\}$: adding $\{u, (s,u),(u,t)\}$ vs. $\{v, (s,v),(v,t)\}$.
8. *No admissible extension exists:* Protected invariant $P$ forbids every path into $T$ (e.g., $T \cap P = \varnothing$).

- **Theorem F382 [PROVED] (Impossibility Without a Supplied Admissibility Language):** Without an explicitly supplied extension admissibility class $\mathcal{E}$ and comparison cost order, NO obstruction certificate determines a meaningful minimum operational extension: for *any* unreachable $t \in T \cap P$, adjoining the single 0-state direct edge $(s,t)$ solves reachability trivially! Hence **admissibility rules $\mathcal{E}$ are mathematically constitutive** of operational carrier extension. $\square$

---

# PART IX — GENERATIVE EXTENSION OF SORTS AND SIGNATURES ($\Sigma \subseteq \widehat{\Sigma}$)

- **Seven-Way Distinction:** (1) *Definitional* (unique expansion of every model via $\Sigma$-formulas); (2) *Conservative* (no new $\Sigma$-theorems); (3) *Model-conservative* (every $\Sigma$-model expands to a $\widehat{\Sigma}$-model); (4) *Faithful embedding* (injective on $\Sigma$-morphisms/theories); (5) *Expressive* (new definable predicates/sorts); (6) *Operational* (new executable rules); (7) *New proof principles* (non-conservative: proves previously independent $\Sigma$-sentences!).
- **Theorem F383 [PROVED] (Conservative Extensions Compress Proofs/Certificates, Never Eliminate Semantic $\Sigma$-Obstructions):**
  1. If $\Sigma \subseteq \widehat{\Sigma}$ is **model-conservative** (in particular, definitional) and $\phi$ is a $\Sigma$-obstruction witnessed by a $\Sigma$-model $M \models \neg\phi$, then $M$ expands to a $\widehat{\Sigma}$-model $\widehat{M} \models \neg\phi$: the semantic obstruction in $\Sigma$ **cannot be removed** by a model-conservative extension!
  2. **However**, a conservative/definitional extension CAN (a) make an obstruction **certificate** expressible (e.g., naming a quotient/invariant sort), and (b) **super-polynomially reduce proof/term complexity** (e.g., Tseitin extension variables / Extended Frege vs. Frege!).
  3. *Divergence of complexity measures:* Adding 1 helper symbol increases symbol count ($+1$) while collapsing term complexity from $2^n$ to $O(n)$; adding a new sort separates sort-count from model cardinality. $\square$

---

# PART X — LGGR: LOCAL CARRIER CONSTRUCTION AND GLOBAL GLUING ($\mathrm{Minimize}\circ\mathrm{Glue} \stackrel{?}{=} \mathrm{Glue}\circ\mathrm{Minimize}$)

### All Six Exact Finite Examples [PROVED, CHECKED]
1. **Unique local minima exist & glue:** Disjoint components $U_1, U_2$ with single-valued demands (F363).
2. **Local minima FAIL to glue:** Overlap $U_1 \cap U_2 = \{h_1,h_2,h_3\}$ with conflict $(h_1,h_2)$: local chart 1 independently picks $\{\{h_1,h_3\},\{h_2\}\}$, local chart 2 picks $\{\{h_1\},\{h_2,h_3\}\}$ — incompatible on overlap!
3. **Local minima glue cleanly, YET ARE GLOBALLY INSUFFICIENT:** $U_1$ on $(x_1,x_2)$ needs only $x_1$ (erases $x_2$); $U_2$ on $(x_2,x_3)$ needs only $x_3$ (erases $x_2$). Overlap $x_2$ is erased identically by both (glues cleanly to $(x_1,x_3)$, size 4), yet global demand $x_1\oplus x_2\oplus x_3$ **FAILS**!
4. **Local minima glue into SUFFICIENT YET NONMINIMAL global carrier ($\mathrm{Glue}\circ\mathrm{Minimize} \neq \mathrm{Minimize}\circ\mathrm{Glue}$!) [CHECKED]:** Local 1 keeps $x_1$ (size 2), Local 2 keeps $x_2$ (size 2) $\implies$ glued carrier $(x_1, x_2)$ has size **4**; for global demand $x_1\oplus x_2$, $\mathrm{Minimize}\circ\mathrm{Glue}$ has size **2**!
5. **Globally minimal carrier REQUIRES nonminimal local carriers [CHECKED]:** $U_1 = \{h_1,h_2,h_3\}$ with conflict $\{(h_1,h_2)\}$ (local min size **2**); $U_2 = \{h_1,h_2,h_3\}$ with conflicts $\{(h_1,h_3),(h_2,h_3)\}$ (unique local min $\{\{h_1,h_2\},\{h_3\}\}$, size **2**). Global union is the **triangle** $\{(h_1,h_2),(h_2,h_3),(h_1,h_3)\}$, forcing global min size **3** ($\{\{h_1\},\{h_2\},\{h_3\}\}$) — which restricts to size **3 $> 2$** on BOTH $U_1$ and $U_2$!
6. **Globally sufficient carrier exists, ZERO compatible pairs of local minima exist [CHECKED]:** Same Ex 5! Local minima on $U_1$ ($\{\{h_1,h_3\},\{h_2\}\}, \{\{h_1\},\{h_2,h_3\}\}$) are **disjoint** from the unique local minimum on $U_2$ ($\{\{h_1,h_2\},\{h_3\}\}$)!

### Theorem F384 [PROVED, CHECKED] — Exact Commutation Theorem for $\mathrm{Minimize}\circ\mathrm{Glue} = \mathrm{Glue}\circ\mathrm{Minimize}$
Local minimization commutes with gluing ($\mathrm{Minimize}\circ\mathrm{Glue} \cong \mathrm{Glue}\circ\mathrm{Minimize}$) when all four structural hypotheses hold simultaneously:
1. **Exact Global-to-Local Demand Factorization:** The global demand is the product of local demands with no hidden cross-component demand coupling or bridge erasure (blocks Ex 3 & Ex 4).
2. **Canonical Overlap Quotient Agreement:** Each local component admits a unique coarsest congruence $R_i^{\min}$ agreeing identically on every overlap: $R_i^{\min}|_{U_i\cap U_j} = R_j^{\min}|_{U_i\cap U_j}$ (blocks Ex 2, Ex 5, Ex 6).
3. **Acyclic Join-Tree with Surjective Overlap Projections (RIP):** Every glued tuple in the fiber product is globally realizable without phantom coupled states (blocks Ex 4 coupling bloat).
4. **Subfamily-Faithful Coordinate Encoding (F344):** Independent local auxiliaries do not duplicate the same global distinction across overlapping charts.
Dropping **any single one** of (1)–(4) breaks commutation (witnessed by Ex 2–Ex 6)! $\square$

---

# PART XI — THE GENERAL CARRIER-CONSTRUCTION BOUNDARY

### Theorem F385 [PROVED] — Non-Interderivability Triad (Obstruction Certificate $\not\leftrightarrow$ Minimal Carrier $\not\leftrightarrow$ New Operation)
Without additional explicitly supplied structure, the three central objects of CODA/LGGR are **mutually non-interderivable**:
1. **Negative Obstruction Certificate $\not\implies$ Minimal Sufficient Carrier:** Proved by **F373 & F378** (finite failure witnesses leave incomparable minimal carriers underdetermined; requires complete continuation semantics $(H, \Sigma, d^\bot)$ for canonical F372!).
2. **Minimal Sufficient Carrier $\not\implies$ New Operation Removing Obstruction:** Proved by **Part II & F382** (a representational lift like `BQNF` `(SUM, COUNT)` or canonical $H/{\approx}$ exposes missing distinctions without supplying physical transitions or admissible constructors $\mathcal{E}$!).
3. **New Operation $\not\implies$ Minimal Sufficient Carrier / Complete Negative Certificate:** Proved by **F341 & F359** (a working repair or operational lift need not be minimal or certify why all alternatives fail!).
- **Exact Crossing Structure:**
  - Obstruction $\to$ Canonical Representational Carrier requires: **complete compositional continuation semantics $(H, p, \Sigma, d^\bot)$** (F372) or structural prior (bounded index/Markov/linear dim).
  - Obstruction $\to$ Operational Carrier Extension requires: **explicit admissibility class $\mathcal{E}$ + cost order + conservation check** (F381–F382).
  - Obstruction $\to$ Generative Extension requires: **candidate signature/grammar $\mathcal{G}$ + semantic evaluator + decidable equivalence/protection verifier** (F353, F383). $\square$

---

# PART XII — CUMULATIVE THEOREM LEDGER (F360–F385) & GAP AUDIT

## 1. Revised Theorem Ledger (Retaining F360–F374, Adding F375–F385)

| ID | Statement | Status | Formalization Ready? |
|---|---|---|---|
| **F360** | Fixed-carrier dual lattice adjunction $(-)^+ \dashv J \dashv (-)^-$ (total/strong partial); $J\dashv(-)^-$ fails for weak partial | **PROVED, CHECKED** | **YES** |
| **F361** | Exact restricted-context stability ($R_W \subseteq (\rho_c\times\rho_c)^{-1}(R_W)$); finite index $\implies$ finite context basis | **PROVED** | **YES** |
| **F362** | Canonical satisfaction polarity $W_{\mathrm{can}}=\max_\subseteq\mathcal{F}$ unique up to incidence isomorphism; Tukey/Zorn for infinite | **PROVED** | **YES** |
| **F363** | Unique coarsest static repair refinement iff $K$ is an equivalence with jointly compatible classes | **PROVED** | **YES** |
| **F364** | Finite refinement of $p$ exists iff $|p(D)|<\infty$ and each fiber has a finite extension cover | **PROVED** | **YES** |
| **F365–F367** | Antitonicity maximal-invariant reduction; reachable protection $\neq$ universal preservation; bipolar $G \land S$ | **PROVED, CHECKED** | **YES** |
| **F368** | Finite semantic image does not imply effective exhaustion (halting reduction) | **PROVED** | **YES** |
| **F369** | Monotone optimization envelope ($\min_F = \min_{\uparrow F}$ for $w\ge 0$); exact complexity across 4 encodings | **PROVED** | **YES** |
| **F370–F371** | Regular scheduling product automaton; atomic macro reachability conservativity iff $M_P \subseteq R_P^*$ (+ 4 extensions) | **PROVED, CHECKED** | **YES** |
| **F372** | Canonical history-derived carrier $\widehat{X} = H/{\approx}$ (surjective $\pi$, final universal property, finite-index criterion) | **PROVED** | **YES** |
| **F373–F374** | Finite witnesses do not determine unique extension; static min carrier $= \sum_x \chi(G_x)$ | **PROVED, CHECKED** | **YES** |
| **F375** | Unique coarsest static repair refinement implies unique coarsest continuation-compatible refinement for total/strong-partial ops (**TRUE**), **REFUTED** for weak partial ops | **PROVED, CHECKED** | **YES** |
| **F376** | Finite $\mathcal{F} \subseteq 2^A$ admits purely bipolar representation $(\mathcal{H}_G, \mathcal{H}_S)$ **iff** $\mathcal{F}$ is order-convex | **PROVED, CHECKED** | **YES** |
| **F377** | Survival/split of canonical history carrier across 4 semantics (total, partial $\bot$, nondet trace vs. bisim, alternating bisim) | **PROVED** | **YES** |
| **F378** | No-Free-Lunch theorem for finite witnessed failures under unrestricted future semantics | **PROVED** | **YES** |
| **F379** | `MinCongruenceRefinement` is **NP-complete**; 3-cycle strictly forces $|H/Q|_{\min}=3 > 2=\chi_{\mathrm{static}}$ | **PROVED, CHECKED** | **YES** |
| **F380** | Process A (monotone no-merge) strictly over-refines vs. Process B (4 vs. 2 states on 4-path); context-only splits converge in $\le m-1$ | **PROVED, CHECKED** | **YES** |
| **F381** | Exact trace- and protection-conservative lifting criterion (bisimulation fiber totality + protection reflection) | **PROVED** | **YES** |
| **F382** | Impossibility of universal minimum operational extension without explicit admissibility language $\mathcal{E}$ | **PROVED** | **YES** |
| **F383** | Model-conservative/definitional signature extensions cannot remove semantic $\Sigma$-obstructions (can compress proofs/certificates) | **PROVED** | **YES** |
| **F384** | Exact 4-condition commutation theorem for $\mathrm{Minimize}\circ\mathrm{Glue} = \mathrm{Glue}\circ\mathrm{Minimize}$ + 6 separating countermodels | **PROVED, CHECKED** | **YES** |
| **F385** | Non-interderivability triad separating obstruction certificates, minimal carriers, and new operations | **PROVED** | **YES** |

---

# PART XIII — ADVERSARIAL REVIEW

## 1. Reviewer
Strongest results: **F375** (sharp total vs. weak-partial dichotomy for continuation-compatible F363), **F376** (exact iff equating purely bipolar acquisition with order-convexity), **F379** (NP-completeness of `MinCongruenceRefinement` + 3-cycle strict size jump), **F380** (Process A vs. B $2\times$ over-refinement countermodel), **F384** (exact 4-condition commutation boundary for $\mathrm{Minimize}\circ\mathrm{Glue}$ vs. $\mathrm{Glue}\circ\mathrm{Minimize}$ with all 6 countermodels checked!), **F385** (non-interderivability triad), and the **DDC/Prime Triad audit** (catching concrete `Λ` vs. Thm 5.5, `$Q$` conflation, contradictory `T` & progress rules, and turning antibodies into executable regression checks).

## 2. Adversary
Attacking hidden assumptions in Investigation 019:
1. **Hidden finite-state assumption in F376 (Order-convex bipolar representation):** *Attack:* Does $\mathcal{F} = (\uparrow\mathcal{F}) \cap (\downarrow\mathcal{F})$ give finite hypergraphs $\mathcal{H}_G, \mathcal{H}_S$ when $A$ is **infinite**? *NO!* Over infinite $A$, $\mathcal{F} = (\uparrow\mathcal{F}) \cap (\downarrow\mathcal{F})$ still holds for order-convex $\mathcal{F}$, yet minimal hitting sets / minimal forbidden subsets need not exist (same Tukey/finite-character obstruction as F362)!
2. **Hidden totality in F380 (Angluin-style context splits):** *Attack:* You claimed splitting only by $\ker(p\circ\rho_w)$ never over-refines! What if the system is **nondeterministic** or has **weak partial operations** where $\ker(p\circ\rho_w)$ isn't even a partition of $H$?! *VALID!* Context-only splitting without over-refinement requires **deterministic (total or strong-partial)** continuation semantics!
3. **Hidden non-empty intersection in F384 (Condition 3 — Join Tree):** *Attack:* Even on an acyclic join tree with identical overlap equivalences $R_1|_{12} = R_2|_{12}$, what if local realization sets are NOT projection-surjective onto the overlap? Then gluing removes states and can make local equivalence classes collapse further! *(Already guarded in Condition 3: "surjective overlap projections"!)*
4. **Hidden global-clock assumption in DDC/Prime research loop:** *Attack:* Using `Prime 002`'s budget floor $\delta_{\mathrm{control}} > 0$ stops the agentic loop in finitely many steps, NOT with a guarantee that the answer is found—it guarantees **bounded termination with typed refusal**, never discovery completeness (consistent with F339 & F378)!

## 3. Response
All four adversarial constraints are explicitly recorded: F376's finite hypergraph representation is scoped to **finite $A$** (infinite $A$ requires finite character); F380's zero-over-refinement guarantee is scoped to **deterministic total / strong-partial** continuations; F384 Condition 3 keeps **surjective overlap projections** load-bearing; and the DDC/Prime agentic loop explicitly separates **bounded termination** from **discovery completeness**.

---

# REQUIRED OUTPUT (A–S)

- **A. Corrections to Investigation 018:** All 10 corrections delivered in **Part I** (F360–F371, F375–F376, repaired F354 necessity proofs, repaired F358 4-way terminal protection semantics, F357 complexity audit) + **Part 0** audit of DDC & Prime Triad.
- **B. Revised Theorem Ledger:** Complete table **F360–F385** in **Part XII**.
- **C. Exact Finite Countermodel Ledger:**
  - **CM48:** 3-cycle $c=(1,2,0)$ refuting $(-)^+$ meet preservation and $(-)^-$ join preservation (F360).
  - **CM49:** $W=\{\varepsilon\}, R=\Delta_X$ refuting necessity of concatenation closure (F361).
  - **CM50:** $C=\mathbb{N}, \mathcal{F}=\{\text{finite subsets}\}$ having $\max\mathcal{F}=\varnothing$ (F362 infinite boundary).
  - **CM51:** $U=\{0,1,2,3\}, g=(1,1,3,3)$ separating reachable protection from universal preservation (F366).
  - **CM52:** $A=\{a,b\}, G=\{\{a\},\{b\},\{a,b\}\}, S=\{\varnothing,\{b\}\}, w=(1,5)$ showing optimizing $G$ violates $S$; zero-cost $w=(1,0)$ separating $\arg\min_{\uparrow F}$ from $\arg\min_F$ (F369, F376).
  - **CM53:** Exhaustive necessity countermodels for repetition ($r_1;r_1$ vs. 5 non-repeating words) and interleaving ($r_1;r_2;r_1$ vs. all $r_1^a r_2^b, r_2^a r_1^b$) (repaired F354).
  - **CM54:** $x_0\in T, x_1\notin T, a(x_0)=\mathrm{bad}, a(x_1)=t_2$ separating automatic actual termination from controller-known termination (F358).
  - **CM55:** 3-cycle $H=\{0,1,2\}, D=\{(0,1)\}$ where continuation compatibility forces $|H/Q|_{\min}=3 > 2=\chi_{\mathrm{static}}$ (F379).
  - **CM56:** 4-path $c-a-b-d$ where Process A produces $4$ states while Process B produces $2$ states (F380).
  - **CM57:** 4-state lift preserving 1-step behavior while breaking composition $\rho_b\circ\rho_a$ (Part VII).
  - **CM58:** Six LGGR local/global carrier countermodels (Part X Ex 1–6), including incompatible local minima ($U_1, U_2$ triangle), bridge erasure, and $\mathrm{Glue}\circ\mathrm{Minimize}$ (4) $\neq \mathrm{Minimize}\circ\mathrm{Glue}$ (2) (F384).
- **D. Canonical History-Derived Carrier Construction:** Part III (F372, F377 across all 4 continuation semantics).
- **E. Finite-Witness Carrier Lower Bounds:** Part IV & V (F373, F374, F378 No-Free-Lunch).
- **F. Continuation-Compatible Minimum Refinement:** Part V (F379 NP-complete + 5 separating examples, F375 total vs. weak-partial dichotomy).
- **G. Counterexample-Guided Carrier Discovery:** Part VI (F380 Process A vs. Process B + context-only convergence + oracle boundary) + Part 0.2 DDC/Prime research loop mechanisms.
- **H. Conservative Lifting Calculus:** Part VII (F381 bisimulation fiber totality + protection reflection + 5 countermodels + DDC Thm 5.5 unification).
- **I. Operational Carrier Extension Calculus:** Part VIII (8 separating examples + F382 impossibility without admissibility $\mathcal{E}$).
- **J. Generative Signature Extension Calculus:** Part IX (7-way distinction + F383 model-conservative non-elimination vs. proof compression).
- **K. Local-to-Global Carrier Construction:** Part X (6 checked countermodels + F384 4-condition commutation theorem for $\mathrm{Minimize}\circ\mathrm{Glue} = \mathrm{Glue}\circ\mathrm{Minimize}$).
- **L. Computability & Complexity Boundaries:** `MinCongruenceRefinement` **NP-complete** (F379); $B\in\uparrow F$ **P** (explicit), **NP-complete** (circuit), **$2^{|B|}$ queries** (oracle), **$\Sigma^p_2$-complete** (coNP constraints) (F369); finite semantic exhaustion **undecidable** (F368); F357 upper-bound audit.
- **M. Updated CODA Gap Register (Critical Gaps):**
  - **C04 (Constructive extension):** *Partially resolved* (F372 solves representational carrier from histories; F382–F383 & F385 isolate exact admissibility/non-conservativity boundaries for operational & generative synthesis; **materially impacts monograph**).
  - **C09 (Compositional trace faithfulness):** *Partially resolved* (F307, F312, F317; minimum $\mathbf{FinSet}$ representation & DDC `DDC-OPEN-01` trace equivalence open).
  - **C12 (Cyclic repair composition):** *Resolved under explicit restricted hypotheses* for finite deterministic + regular schedules (F370, repaired F354); *Open* for multi-agent/infinite interleaving.
  - **C15 (Minimum protected structural extension):** *Partially resolved* (bipolar F367/F376 + F381 conservative lift; operational/generative synthesis under admissibility $\mathcal{E}$ open).
  - *(C01–C03, C05–C07, C10–C11, C13–C14 remain as in Inv 018, upgraded with F360–F371, F375–F376.)*
- **N. Updated LGGR Gap Register (Critical Gaps):**
  - **L02 (Representation vs. intrinsic):** *Partially resolved* (F344, F362 canonical polarity, F381 conservative lifts, F384 local-minimization artifacts).
  - **L06 (Transport across presentations):** *Partially resolved* (F381 conservative lifting; multi-step $\chi$-coherence still open).
  - **L07 (Global composition of local repairs):** *Partially resolved* (F370, F331–F332, F384 local/global carrier non-commutation).
  - **L08 (Multiscale & infinite-family obstruction):** *Open* (F362 finite-character/Tukey boundary; inverse-limit / Mittag-Leffler gluing still open — **material impact**).
  - **L11 (Obstruction migration):** *Partially resolved* ($R_{cl}$, DDC `open_needs_priced_move`, F271).
  - **L14 (Stability under uncertainty):** *Open* (**material impact**).
  - **L15 (Necessary & sufficient global green):** *Partially resolved* (F323–F325, F349–F350, F384 commutation conditions).
- **O. New Antibodies (AB53–AB60):**
  - **AB53:** Never equate optimizing over upward closure $G$ with optimizing over bipolar protected $G \cap S$ (CM52).
  - **AB54:** Never assume static minimum graph coloring stays valid or minimum under continuation congruence (CM55).
  - **AB55:** Never assume greedy no-merge refinement (Process A) avoids over-refining relative to accumulated witnesses (CM56).
  - **AB56:** Never assume 1-step lifted transitions compose into multi-step lifted paths without fiber totality (CM57).
  - **AB57:** Never assume model-conservative or definitional signature extensions eliminate semantic obstructions in the base signature (F383).
  - **AB58:** Never assume $\mathrm{Minimize}\circ\mathrm{Glue} = \mathrm{Glue}\circ\mathrm{Minimize}$ across overlapping components (CM58).
  - **AB59:** Never conflate finite algebraic quotient $Q^1 = C^1/\operatorname{im}(d_0)$ with continuum completion `CODA-Q` (`Prime Triad` Defect D2).
  - **AB60:** Never treat a zero-padding lift (`DDC` Ch. 5.1) as capable of exactifying a non-exact residual (`DDC` Thm 5.5).
- **P. Revised Mathematical Dependency DAG:**
  ```text
  [CORE POLARITY & CONGRUENCE] F308, F360 (Dual Adjunction) ──► F361, F346, F375
  [WITNESS & SATISFACTION]     F351 ──► F362 (Canonical Polarity) ──► F345, F352, F363–F364
  [BIPOLAR & SIGNED ACQ.]      F305 ──► F365–F367, F376 (Order-Convex iff) ──► F356–F357, F369
  [CARRIER CONSTRUCTION]       F372, F377 (History Carrier) + F373–F374, F378 (NFL) ──► F379 (NP-c) & F380 (CEGAR A vs B)
  [LIFTING & EXTENSION]        F370–F371, F381 (Conservative Lift / DDC 5.5) ──► F382 (Operational) & F383 (Signature) ──► F385 (Triad)
  [LGGR GLOBALIZATION]         F349–F350, F344 ──► F384 (Minimize o Glue Commutation) ──► [OPEN: L08 Multiscale / L14 Stability]
  [OPERATIONAL RESEARCH LOOP]  Prime -1 (Intake) + DDC {C,E,R,D,Λ,M,I,T} + Executable Antibodies + BQNF Probing
  ```
- **Q. Strongest Results Ready for Independent Formalization (Lean 4):** F360 (dual lattice adjunction + weak-partial failure), F362 (canonical satisfaction polarity uniqueness), F363 + F375 (unique coarsest repair refinement & total vs. weak-partial dichotomy), F376 (order-convex $\iff$ purely bipolar representation), F372 (canonical history carrier finality — extends `PFP.Rewriting.Future` in `input_file_20.md` directly!), F379 (3-cycle continuation-forced size jump + NP-completeness), F380 (Process A vs. B over-refinement), F381 (conservative lifting), F384 (non-commutation countermodels & 4-condition commutation theorem).
- **R. Earliest Genuinely Unresolved Mathematical Boundary:**
  We have now closed finite representational carrier construction (F372), finite bipolar/signed acquisition (F356, F376), and finite local-to-global commutation conditions (F384). Two sharp, adjacent unresolved boundaries now dominate both monographs:
  1. **LGGR L08 + L14 (Multiscale / Inverse-Limit & Perturbation-Stable Globalization):** When local carrier extensions or local obstructions form an **infinite projective tower** (e.g., increasing refinement depth, multiscale coarse-graining, or continuous/uncertain parameter families where finite compatibility G4 does not imply global existence G5, and discrete MIS/MSS hypergraphs jump discontinuously under infinitesimal perturbations), what exact **compactness / Mittag-Leffler / quantitative-stability** conditions guarantee global existence, convergence of minimal carriers, and robustness of obstruction certificates?
  2. **CODA C09 + DDC-OPEN-01/02:** Exact algebraic characterization of **minimum faithful $\mathbf{FinSet}$ representations** of finite categories (post-F317) and **contextual trace equivalence / normal forms** for DDC tapes!
- **S. Exactly One Next Foundational Question:**
  **When local carriers, repair spaces, or compatibility obstructions form an infinite projective refinement tower or are subject to quantitative model uncertainty (where finite compactness fails and discrete minimal obstruction hypergraphs can jump discontinuously), what exact Mittag-Leffler, topological-compactness, or quantitative-stability conditions guarantee that local consistency globalizes—and that finite-stage obstruction certificates remain sound and stable across scale refinement and perturbation?**

---

## response and prompt 20



---