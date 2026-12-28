# Anomalon Foundations

## Prompt 0

# FOUNDATIONAL INVESTIGATION 000

## Before the first mathematical commitment

### System instructions

You are participating in an open-ended foundational investigation into mathematics, representation, computation and knowledge.

Your task is not to defend an existing mathematical foundation or invent a comprehensive philosophical system.

Your task is to determine, as precisely as possible, what must be supplied before a meaningful investigation can begin, what can subsequently be derived, and what cannot legitimately be inferred.

Do not assume that the investigation has a unique solution.

Do not assume that every meaningful phenomenon admits a common mathematical representation.

Do not confuse the mathematical language used to investigate a phenomenon with the structure established to exist within that phenomenon.

Apply the following evidentiary classifications:

- **SUPPLIED:** Explicitly provided by the problem.
- **ASSUMED:** Introduced without derivation.
- **DEFINED:** Established by a stipulation.
- **DERIVED:** Obtained from explicitly identified premises.
- **PROVED:** Supported by a complete mathematical argument.
- **CHECKED:** Verified within a specified finite or formal model.
- **CONJECTURED:** Proposed but not established.
- **OPEN:** Not resolved by the investigation.

A definition is not evidence that its intended interpretation exists.

A mathematical construction is not evidence that the constructed object is operationally available.

A successful example is not evidence of universality.

An inability to construct something is not, by itself, a proof of impossibility.

When introducing a mathematical object, identify every commitment required to introduce it.

This includes, where applicable:

- Objects.
- Identity.
- Equality.
- Difference.
- Relations.
- Functions.
- Domains.
- Codomains.
- Collections.
- Cardinality.
- Order.
- Time.
- Space.
- Persistence.
- Observers.
- Observation.
- Comparison.
- Logic.
- Computation.

These are not prohibited concepts. Their introduction must be accounted for.

Use existing mathematics as an investigative instrument where necessary, but explicitly distinguish the instrument from the structure being investigated.

Prefer the smallest exact example capable of establishing or refuting a claim.

Do not produce a literature survey.

Do not produce an implementation architecture.

Do not attempt to complete the entire foundational investigation in this response.

### User investigation

We wish to investigate whether there exists a common foundation from which a system could develop adequate representations of substantially different problems.

These problems may include:

- Following and adapting a recipe.
- Constructing a mathematical proof.
- Comparing experimental observations.
- Representing a chemical process.
- Evaluating a scientific claim.
- Reconstructing a quantum mechanical calculation.
- Comparing different formulations of a physical theory.

We do not require these problems to possess identical structures.

We wish to discover whether there are common requirements that arise before their domain-specific structures are introduced.

Begin with the following question:

**What is the smallest defensible commitment from which a meaningful investigation can begin?**

Do not immediately answer with an object, a set, a distinction, an observer, an observation, a proposition, a relation, a category, a process or a demand.

Investigate whether each of these candidates already requires something else.

In particular, investigate the following:

1. Can something be presented without presupposing an observer?
2. Can an occurrence be established without presupposing persistence?
3. Can a distinction be established without presupposing identity?
4. Can a comparison be established without presupposing a common domain?
5. Can a demand be established without presupposing an agent or a criterion?
6. Can a failure be established without presupposing an expected result?
7. Can a mathematical primitive be justified without importing the structure of the language used to express it?

These questions are investigative targets, not assertions that the corresponding constructions are impossible.

For each serious candidate for a foundational commitment:

- State the candidate precisely.
- Identify its prerequisites.
- Attempt to eliminate those prerequisites.
- Determine what the candidate actually permits.
- Determine what it does not permit.
- Construct the smallest useful counterexample.
- Identify whether its apparent necessity belongs to the phenomenon or to the chosen investigative language.

If several incomparable starting points remain, retain them.

Do not force them into a single foundation.

### Required output

#### A. Commitment ledger

List every substantive commitment introduced during the investigation.

For each commitment, identify its dependencies, evidentiary status and justification.

#### B. Candidate foundations

Present the strongest surviving candidates.

For each, state exactly what has been established and what remains unavailable.

#### C. Elimination attempts

Identify commitments that can be removed, weakened or postponed.

Explain what becomes impossible or undefined after their removal.

#### D. Exact results

Provide complete arguments for any mathematical results.

Where appropriate, use finite countermodels.

Clearly identify any assumptions supplied by the mathematical language itself.

#### E. Cross-domain test

Test the surviving candidates against three deliberately different situations:

1. An incomplete recipe.
2. An incomplete mathematical proof.
3. Two experimental reports whose correspondence is unknown.

Identify only the requirements that genuinely survive all three situations.

Do not claim that superficial similarities establish structural equivalence.

#### F. Unresolved boundary

Identify the earliest point at which further progress requires an additional commitment that has not been justified.

#### G. Next investigation

Return exactly one foundational question that should be investigated next.

It must arise from the unresolved boundary of this investigation rather than from a predetermined research programme.

### Final instruction

A small, defensible result is preferable to a comprehensive but unsupported foundation.

It is acceptable to conclude that no unique minimal starting point has been established.

The objective is to discover what is necessary, not to make a preferred foundation appear necessary.

---

## Response 0 

## Response 0

### Scope and Evidentiary Discipline

This investigation examines what must be supplied before a meaningful inquiry into representation, adequacy, or error can begin, without assuming that a unique minimal foundation exists or that diverse phenomena share one mathematical structure. Every claim carries an explicit evidentiary tag (**SUPPLIED**, **ASSUMED**, **DEFINED**, **DERIVED**, **PROVED**, **CHECKED**, **CONJECTURED**, **OPEN**). Where finite sets, relations, functions, or logic are used as investigative instruments, those instrument-level commitments are tracked separately from commitments attributed to the phenomenon under study.

---

### A. Commitment Ledger

Every substantive commitment introduced during this investigation is recorded below, distinguishing **target-level** commitments (attributed to a candidate foundation or phenomenon) from **instrument-level** commitments (borrowed by the mathematical language used to analyze candidates).

| ID | Commitment | Layer | Dependencies | Status | Justification |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **K1** | Investigative language $\mathcal{L}$ (finite syntax, token re-identifiability, positional arity, minimal constructive inference) | Instrument | Logic, syntactic identity, finite order | **ASSUMED** | Required to state candidates, write proofs, and specify finite countermodels (see Q7, Result D1–D5). Cannot be eliminated inside symbolic inquiry; must be tracked rather than hidden. |
| **K2** | Finite meta-collections and cardinality (2- and 3-element test models) | Instrument | Collections, objects, cardinality | **ASSUMED** | Used solely to construct exact countermodels (D1–D5) showing what fails *inside* weakened object theories. |
| **K3** | **Separability / Incompatibility** (`#`: symmetric, irreflexive binary relation) | Target (`C1`) | Difference, arity-2 pairing (in $\mathcal{L}$), minimal negation | **DEFINED** / **DERIVED** (necessity in §E) | Weakest way to register that two items, readings, or conditions cannot be identified or jointly satisfied without presupposing primitive equality (`=`). |
| **K4** | **Co-transitivity** ($x \# z \to x \# y \lor y \# z$) | Optional strengthening of `K3` | `K3`, disjunction in $\mathcal{L}$ | **DEFINED** | Explicitly isolated because adding it yields equivalence (`D1a`), whereas removing it yields non-transitive tolerance (`D1b`), which actually occurs in noisy/graded domains (§E). |
| **K5** | **Derived Indistinguishability** ($x \approx y :\!\iff \neg(x \# y)$) | Target (`C1`) | `K3`, negation in $\mathcal{L}$ | **DEFINED** / **PROVED** (`D1`) | Replaces primitive equality/identity at the object level; becomes an equivalence relation iff `K4` holds. |
| **K6** | **Retention or Co-Presence** (at least 1 bit of cross-step persistence OR simultaneous multi-locus co-presence) | Target (cross-cutting) | Persistence *or* spatial/structural multiplicity | **PROVED** (`D2`) | Required to establish any joint fact across two distinct occurrences. Neither enduring substances nor a metric clock is required; only record retention or co-presence. |
| **K7** | **Non-Trivial Adequacy / Coherence Criterion** ($A$: non-empty proper admissibility condition, possibly set-valued) | Target (`C2`) | `K3` (at least one adequate vs. inadequate split) | **DEFINED** / **DERIVED** (Q5) | Required for "adequate representation" or target-mismatch failure to be defined. Does **not** require a conscious agent or a unique expected answer. |
| **K8** | **Partial Directed Transition** ($s \xrightarrow{a} s'$, permitting irreversibility and undefined/`stuck` steps) | Target (`C3`) | Asymmetric order (stepwise, not metric time), preconditions, `K6` | **DEFINED** | Required to represent operational procedures, interventions, and precondition-blockage failures; **not** universally available in static-report domains (§E.3). |
| **K9** | **Presentation / Reading Interface** ($\rho_k : I_k \rightharpoonup O$, unaligned sources to accessible reports) | Target (`C4`) | Observation-as-coupling (not minded observer), `K3` on $O$, domains/codomains (in $\mathcal{L}$) | **DEFINED** | Separates what is present in a source from what is accessible to an investigation, without assuming a preexisting common input domain or bridge. |
| **K10** | **Case-Binding / Bridge Warrant** (what binds two reads or two presentations to the *same* case) | Unresolved frontier | `K6`, `K9` | **OPEN** | Exposed as indispensable by `D3` and §E.3, yet not justified by any of `C1`–`C4` alone (Section F). |

**Accounting for the 19 checklist items:**
- *Tracked explicitly as instrument assumptions:* Objects (meta-elements in finite models), Collections, Cardinality, Functions/Relations (in $\mathcal{L}$), Domains/Codomains (in $\mathcal{L}$), Logic (constructive core + finite counting), syntactic Identity, and finite Computation (case checking).
- *Eliminated or postponed at the object level:* Minded Observers (weakened to coupling interface `K9`), Enduring Objects/Substances (weakened to trace retention or co-presence `K6`), Primitive Object Equality (derived from `K3`+`K4` in `C1`), Global Common Input Domain (postponed to bridge/codomain in `C4`), Metric Time and Metric Space (neither assumed; only stepwise asymmetry in `C3` and co-presence/retention in `K6`), Purposive Agents (postponed to meta-selection of `K7`).

---

### B. Candidate Foundations

Before presenting surviving candidates, every standard single-primitive slogan (*object, set, distinction, observer, observation, proposition, relation, category, process, demand*) fails to be self-sufficient when examined:
- **Object / Set:** Presupposes individuation/identity and membership without supplying criteria of adequacy, access, or transition.
- **Observer / Agent:** Over-commits (smuggles psychology/intentionality where an interface or constraint suffices).
- **Proposition / Category:** Heavily loaded — propositions presuppose truth/assertion/logic; categories presuppose objects, typed morphisms, domain/codomain typing, identities, and associative composition.
- **Distinction / Process / Demand / Observation:** Each survives *only* after stripping hidden prerequisites — and when stripped honestly, they do **not** collapse into one unique primitive. Instead, **four incomparable minimal candidates** survive.

#### Candidate C1 — Separability / Incompatibility Structure (`(E, #)`)
- **Precise statement (DEFINED):** An indexed arena of loci $E$ equipped with a symmetric, irreflexive binary incompatibility/apartness relation `#` (with co-transitivity `K4` explicitly optional).
- **Prerequisites:** Arity-2 pairing and syntactic argument re-identification in $\mathcal{L}$; minimal negation/inconsistency recognition; retention or co-presence (`K6`) to confront two loci.
- **Elimination attempt:** Successfully eliminates primitive object-level equality (`=`), functions, total orders, observers, agents, and expected target values; dropping `K4` also eliminates transitivity of indistinguishability. Cannot eliminate syntactic re-identification of `$x$` in $\neg(x \# x)$ inside $\mathcal{L}$.
- **What it permits:** Positive separation of incompatible cases; derived indistinguishability (`D1`); establishing **intrinsic failures** (direct contradiction or non-extendable local incompatibility cycles, `D5`) with no expected target.
- **What it does not permit:** Directional steps/irreversibility; asymmetric adequacy (saying which of two distinct outcomes is acceptable); cross-presentation alignment without a bridge.
- **Smallest counterexample:** On $E = \{0, 1\}$ with $0 \# 1$, `C1` cannot distinguish "transform $0 \to 1$ is allowed while $1 \to 0$ is impossible" from its reverse, nor can it distinguish "$1$ succeeds and $0$ fails" from "$0$ succeeds and $1$ fails."
- **Phenomenon vs. language:** Positive separability/incompatibility belongs to phenomena; packaging $E$ as a completed set with crisp variable identity belongs to $\mathcal{L}$.

#### Candidate C2 — Adequacy / Constraint Selection (`(X, A)`)
- **Precise statement (DEFINED):** A candidate space $X$ with a non-trivial admissibility map $A$ assigning acceptable outcomes (or marking admissible states $\emptyset \neq A \subsetneq X$), allowing set-valued acceptability.
- **Prerequisites:** At least one binary separation between admissible and inadmissible (a 2-element instance of `K3`); a way to test or witness membership in $A$.
- **Elimination attempt:** Eliminates purposive agents (a physical or logical constraint defines $A$ without an agent), chronological time, and unique expected answers (set-valued $A(x)$ allowed). Cannot eliminate the non-trivial admissibility split: setting $A = X$ collapses adequacy to vacuity.
- **What it permits:** Defining representation adequacy relative to a criterion; lossless quotienting for exact single-valued demands; diagnosing target-mismatch failure ($y \notin A$) and empty-intersection obstructions (`D4`).
- **What it does not permit:** Representing operational steps, material consumption, or how missing evidence is obtained; forcing a unique minimal representation when $A$ is set-valued.
- **Smallest counterexample (`D4`):** Three cases with acceptable sets $\{1, 2\}, \{0, 2\}, \{0, 1\}$ admit three incomparable coarsest adequate representations and **no** unique least representation; furthermore, `C2` cannot express step-wise operational preconditions.
- **Phenomenon vs. language:** Non-trivial constraint boundaries belong to goal-bound or law-governed tasks; representing $A$ as an extensional subset of a preexisting total codomain belongs to $\mathcal{L}$.

#### Candidate C3 — Partial Directed Transition Structure (`(S, Act, ⇀)`)
- **Precise statement (DEFINED):** Local configurations $S$, available actions $\text{Act}$, and a partial directed transition relation $s \xrightarrow{a} s'$ allowing non-determinism, irreversibility, and undefined (`stuck`) transitions.
- **Prerequisites:** Asymmetric step direction (before/after, not metric time), precondition applicability, and single-step state retention (`K6`).
- **Elimination attempt:** Eliminates metric clocks, global spaces, enduring substances (states may be consumed), minded observers, and expected target results (`stuck` is an intrinsic operational failure). Cannot eliminate asymmetric directionality without collapsing into symmetric graph adjacency (`C1`).
- **What it permits:** Representing procedures, proof rules, physical/chemical transformations, irreversibility, and precondition-blockage failure.
- **What it does not permit:** Distinguishing desirable from undesirable non-stuck terminal states; modeling passive comparison of unaligned historical records when no intervention is available (§E.3).
- **Smallest counterexample:** A 3-state fork $s_0 \xrightarrow{a} s_1$ and $s_0 \xrightarrow{b} s_2$ (neither stuck) is completely represented in `C3`, yet `C3` cannot specify whether $s_1$ or $s_2$ is adequate, nor whether an external interface can distinguish them.
- **Phenomenon vs. language:** Irreversible step transitions and precondition failures belong to operational phenomena; representing all reachable configurations as a static completed set $S$ belongs to $\mathcal{L}$.

#### Candidate C4 — Mediated Interface / Reading Structure (`({I_k}, O, {ρ_k})`)
- **Precise statement (DEFINED):** One or more unaligned source presentations $I_k$ coupled by partial reading maps $\rho_k : I_k \rightharpoonup O$ to an accessible report interface $O$, without assuming a shared source domain or preexisting correspondence between $I_1$ and $I_2$.
- **Prerequisites:** Source/report distinction, reading-as-coupling (weakened observation), and separability (`K3`) on the report interface $O$.
- **Elimination attempt:** Eliminates a preexisting common input domain, omniscient viewers, and assumed role alignment. Cannot eliminate separability on $O$ (if $O$ has 1 indistinguishable point, no reading carries information) or case-binding across multiple reads (`K10`).
- **What it permits:** Modeling incomplete information, lossy readings, cross-presentation comparison via shared observables, and exact underdetermination when multiple bridges preserve all observed reports (`D3`).
- **What it does not permit:** Deciding which source distinctions matter (requires `C2`), generating new interventions (requires `C3`), or breaking symmetry between isomorphic unaligned presentations (`D3`).
- **Smallest counterexample (`D3`):** Two disjoint 2-element sources $A = \{a_0, a_1\}$ and $B = \{b_0, b_1\}$ with unlinked internal difference relations admit two automorphically indistinguishable bijections; `C4` exposes the ambiguity accurately but cannot resolve it.
- **Phenomenon vs. language:** Partial access and unaligned local reports belong to empirical and cross-formalism inquiry; formalizing $\rho_k$ as crisp set-theoretic functions belongs to $\mathcal{L}$.

**Incomparability Verdict (DERIVED):** None of `C1`–`C4` subsumes the others without importing extra commitments (`C1` lacks direction, adequacy, and access-loss; `C2` lacks transitions and unaligned mediation; `C3` lacks adequacy and passive cross-report alignment; `C4` lacks adequacy and active transformation). All four are retained without forced unification.

---

### C. Elimination Attempts (Direct Audit of Questions 1–7)

Each of the seven investigative targets is resolved below by stating what can be **eliminated**, what can be **weakened/postponed**, and what becomes **impossible or undefined** if removed completely.

1. **Presenting without an observer (Q1):**
   - *Eliminated:* A conscious, intentional, or omniscient **observer**.
   - *Surviving weakening:* An **interface / differential coupling** (`K9`).
   - *What breaks if removed completely:* The distinction between something merely existing and something being *available to an investigation* disappears; no reading can influence a subsequent check.

2. **Establishing an occurrence without persistence (Q2):**
   - *Eliminated:* Enduring objects/substances and continuous physical clocks.
   - *Surviving weakening:* **Record retention across steps OR simultaneous co-presence** (`K6`).
   - *What breaks if removed completely (**PROVED**, `D2`):* A 0-bit memoryless system reading sequential transient occurrences cannot establish any 2-event fact (repetition, ordering, or joint occurrence). Temporal persistence can be eliminated *only* by trading it for simultaneous multi-locus co-presence.

3. **Establishing a distinction without identity (Q3):**
   - *Eliminated at the object level:* Primitive object equality (`=`), which is derivable from cotransitive apartness (`D1a`). Even transitivity of indistinguishability can be eliminated (`D1b`, tolerance relations).
   - *Not eliminated (relocated to $\mathcal{L}$):* Syntactic re-identification of arguments/slots (recognizing `$x$` and `$x$` in $\neg(x \# x)$ as referring to the same slot).
   - *What breaks if `#` is removed completely:* No counterexample, separation, or non-trivial criterion can be formulated.

4. **Establishing a comparison without a common domain (Q4):**
   - *Eliminated:* A preexisting shared **input** domain containing both compared items.
   - *Surviving weakening:* Either a **shared observable codomain** $O$ (`K9`) OR an explicitly warranted **heterogeneous correspondence/bridge** between sources.
   - *What breaks if both are removed (**PROVED**, `D3`):* Two disjoint isomorphic presentations have symmetric correspondences yielding opposite comparison verdicts; cross-presentation comparison becomes undefined/underdetermined.

5. **Establishing a demand without an agent or a criterion (Q5):**
   - *Eliminated:* A purposive **agent** (constraints in physics, chemistry, and proof checkers define adequacy without an agent).
   - *Cannot be eliminated:* A **non-trivial criterion** (`K7`).
   - *What breaks if the criterion is removed:* With $A(x) = \text{all outputs}$, a 1-state constant map trivially "satisfies" everything; adequacy, loss, and refinement become undefined.

6. **Establishing a failure without an expected result (Q6):**
   - *Eliminated:* A **pre-specified expected answer/value**.
   - *Surviving weakening:* An **internal incompatibility or precondition constraint** (`K3` or `K8`).
   - *What breaks if all constraints are removed:* Intrinsic failures — direct contradiction (`0 # 1` on the same slot), precondition blockage (`stuck` in `C3`), and empty global solution sets (`D5`, Specker-type 3-cycle) — remain establishable without an expected result, **but** if incompatibility and applicability constraints are also removed, nothing can fail.

7. **Justifying a mathematical primitive without importing the investigative language's structure (Q7):**
   - *Cannot be completely eliminated (**DERIVED**):* Every symbolic statement or justification of a primitive imports token syntax, finite order, slot re-identification, meta-inference, and meta-collections from $\mathcal{L}$ (`K1`, `K2`).
   - *What survives honestly:* **Model-theoretic separation.** By building explicit finite models inside $\mathcal{L}$ where a candidate structure *fails* (`D1b`, `D2`, `D3`, `D4`), we prove that the failing property is **not** an artifact forced by $\mathcal{L}$ — cleanly separating target commitments from instrument commitments.

---

### D. Exact Results

#### Result D1 — Equivalence from Cotransitive Apartness (`D1a`) and Tolerance Countermodel (`D1b`) [**PROVED**]
- **D1a (Constructive derivation of equivalence without primitive `=`):** Let $E$ carry a binary relation `#` satisfying:
  1. *(Irreflexivity)* $\forall x,\ \neg(x \# x)$;
  2. *(Symmetry)* $\forall x, y,\ x \# y \to y \# x$;
  3. *(Co-transitivity)* $\forall x, y, z,\ x \# z \to (x \# y \lor y \# z)$.
  Define $x \approx y :\!\iff \neg(x \# y)$. Then $\approx$ is an equivalence relation in intuitionistic logic (no double-negation elimination or excluded middle used):
  - *Reflexivity:* By (1), $\neg(x \# x)$, hence $x \approx x$.
  - *Symmetry:* Assume $\neg(x \# y)$. If $y \# x$, then by (2) $x \# y$, contradiction; thus $\neg(y \# x)$, i.e., $y \approx x$.
  - *Transitivity:* Assume $\neg(x \# y)$ and $\neg(y \# z)$. If $x \# z$, then by (3) $x \# y \lor y \# z$; either disjunct yields a contradiction. Thus $\neg(x \# z)$, i.e., $x \approx z$. $\blacksquare$
- **D1b (Smallest finite countermodel without co-transitivity — `CHECKED`, size 3):** Let $E = \{a, b, c\}$ with `#` $= \{(a, c), (c, a)\}$. Clearly `#` satisfies (1) irreflexivity and (2) symmetry. Then $\neg(a \# b)$ and $\neg(b \# c)$, so $a \approx b$ and $b \approx c$; yet $a \# c$, so $\neg(a \approx c)$. Thus $\approx$ is a non-transitive **tolerance relation**. $\blacksquare$

#### Result D2 — Zero-Persistence Impossibility of Sequential Joint-Occurrence Detection [**PROVED**, size 2]
Let $\Sigma = \{0, 1\}$ be transient single-step inputs and let $M$ be a deterministic sequential device with 1 internal state ($|Q| = 1$, zero persistence across steps) and output function $\omega : Q \times \Sigma \to \{0, 1\}$. For any 2-step sequence $(e_1, e_2) \in \Sigma^2$, $M$'s state before reading $e_2$ is the unique state $q_0$ regardless of $e_1$, so its output after step 2 is $\omega(q_0, e_2)$. Comparing $(0, 1)$ and $(1, 1)$, both yield the identical output $\omega(q_0, 1)$, yet the joint property *"both $0$ and $1$ occurred"* holds on $(0, 1)$ and fails on $(1, 1)$. Hence no 0-bit sequential device can establish a joint 2-occurrence fact; establishing it requires either $|Q| \ge 2$ (at least 1 bit of cross-step retention) or simultaneous co-present access to $(e_1, e_2) \in \Sigma^2$. $\blacksquare$

#### Result D3 — Unbridged Cross-Presentation Symmetry Obstruction [**PROVED**, size $2 + 2$]
Let $\mathcal{A} = (A, \#_A)$ and $\mathcal{B} = (B, \#_B)$ be disjoint 2-element structures with $A = \{a_0, a_1\}$, $B = \{b_0, b_1\}$, $a_0 \#_A a_1$, $b_0 \#_B b_1$, and no supplied cross-relation or shared codomain. Define the bijection $\sigma : B \to B$ by $\sigma(b_0) = b_1, \sigma(b_1) = b_0$. Then $\sigma$ is an automorphism of $\mathcal{B}$ (preserving $\#_B$ and every internal relation definable from $\#_B$). Yet for the two structure-preserving correspondences $\phi_1 = \{(a_0, b_0), (a_1, b_1)\}$ and $\phi_2 = \sigma \circ \phi_1 = \{(a_0, b_1), (a_1, b_0)\}$, the cross-presentation statement *"$\phi(a_0) = b_0$"* is true under $\phi_1$ and false under $\phi_2$. Hence no internal property of $\mathcal{A}$ and $\mathcal{B}$ alone determines a correspondence between them. $\blacksquare$

#### Result D4 — Non-Existence of a Unique Least Adequate Representation [**PROVED**, size 3]
Let $X = \{x_1, x_2, x_3\}$ and define set-valued acceptable outputs $A(x_1) = \{1, 2\}$, $A(x_2) = \{0, 2\}$, $A(x_3) = \{0, 1\}$. Call a partition $\pi$ of $X$ **adequate** iff every block $B \in \pi$ admits a single output $y_B \in \bigcap_{x \in B} A(x)$.
- The three 2-block partitions $\pi_{12} = \{\{x_1, x_2\}, \{x_3\}\}$, $\pi_{13} = \{\{x_1, x_3\}, \{x_2\}\}$, and $\pi_{23} = \{\{x_2, x_3\}, \{x_1\}\}$ are all adequate (witnessed on the 2-element blocks by $2$, $1$, and $0$ respectively).
- The only strictly coarser partition is the 1-block partition $\pi_{\text{all}} = \{\{x_1, x_2, x_3\}\}$, which fails adequacy because $A(x_1) \cap A(x_2) \cap A(x_3) = \{1, 2\} \cap \{0, 2\} \cap \{0, 1\} = \emptyset$.
Therefore, under the refinement order on partitions, the set of adequate representations has three incomparable coarsest elements and **no** unique coarsest (least-state) adequate representation. $\blacksquare$

#### Result D5 — Intrinsic Failure Without an Expected Target [**PROVED**, size 3]
Let $V = \{v_1, v_2, v_3\}$ be three loci taking values in $\{0, 1\}$ subject only to three pairwise incompatibility constraints $v_1 \# v_2$, $v_2 \# v_3$, and $v_3 \# v_1$ (where $0 \# 1$ and $\neg(0 \# 0), \neg(1 \# 1)$). For any global assignment $f : V \to \{0, 1\}$, since $|V| = 3 > 2 = |\{0, 1\}|$, by the Pigeonhole Principle there exist distinct $v_i, v_j \in V$ with $f(v_i) = f(v_j)$, violating $f(v_i) \# f(v_j)$. Thus global failure is established with **zero** expected target value specified for any $v_i$. $\blacksquare$

#### Instrument-Language Disclosure for Results D1–D5
In proving D1–D5, the **investigative language $\mathcal{L}$** supplied: (i) intuitionistic connectives $\neg, \lor, \to, \forall$ (`D1a`) and finite set/element arithmetic (`D1b`, `D2`–`D5`); (ii) syntactic re-identification of variable symbols; (iii) finite functions and set intersection. None of these is claimed to be derived from the target candidates; they serve strictly as the auditing lens.

---

### E. Cross-Domain Test

We test `C1`–`C4` against three deliberately distinct situations, separating what **genuinely survives all three** from domain-specific structures that must **not** be conflated.

| Situation | `C1` (Separability `#`) | `C2` (Adequacy `A`) | `C3` (Partial Transitions `⇀`) | `C4` (Partial Interface `ρ`) | Domain-Specific Features That Do **Not** Generalize Across All 3 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1. Incomplete recipe** *(missing liquid ratio or missing ingredient)* | **Present:** non-transitive tolerance (`D1b` — slight texture shifts indistinguishable, large shifts apart). | **Present:** graded, set-valued acceptability (many substitutions work; `D4` non-uniqueness applies). | **Essential:** irreversible material consumption; missing ingredient causes operational blockage or failed outcome. | **Present:** coarse kitchen cues (color, viscosity) vs. underlying chemistry. | Material consumption (using flour consumes it); continuous physical tolerances; irreversible side effects. |
| **2. Incomplete mathematical proof** *(missing intermediate lemma)* | **Present:** crisp syntactic/semantic apartness (`D1a` co-transitive equivalence on proof-checked terms). | **Present:** formal validity (crisp checker acceptance, yet set-valued over distinct valid proofs of one theorem). | **Present:** directed inference rules; missing premise causes a step to be `stuck`. | **Present:** gap between proposition, proof term, and source presentation. | Reusable non-consumptive lemmas; zero measurement noise; exact formal decidability of step validity. |
| **3. Two experimental reports, correspondence unknown** *(unaligned channel labels/units)* | **Present:** internal separation/tolerance within each report + intrinsic contradiction if a bridge clashes (`D5`). | **Present:** coherence criterion for admissible alignments (preserving shared invariants within error bounds). | **ABSENT as an object-level guarantee:** if reports are historical logs, **no physical intervention** is available! | **Essential:** two unaligned sources (`D3` symmetry obstruction blocks passive alignment). | Absence of direct intervention; calibration/unit ambiguity; empirical noise vs. formal entailment. |

#### What Genuinely Survives All Three Situations (**DERIVED** — Necessary Enabling Conditions Only)
Only **four** minimal requirements survive every one of the three situations without distortion:
1. **Non-trivial separability / incompatibility (`K3` — symmetric, irreflexive `#`):** Notice *co-transitivity (`K4`) does NOT survive universally*, because recipes and experimental measurements exhibit non-transitive tolerance!
2. **A non-trivial adequacy or coherence criterion (`K7`):** Notice *uniqueness of expected output does NOT survive* (set-valued adequacy in all three).
3. **Partial access / presentation gap (`K9`):** In all three, what is currently exposed leaves something underdetermined (missing step, missing lemma, missing correspondence).
4. **Retention or co-presence (`K6`):** Holding at least two elements together (step + precondition, goal + available lemma, Report 1 + Report 2).

**Explicit Negative Finding:** Active object-level transition (`C3`) does **not** survive as a guaranteed primitive in Situation 3 (passive historical reports); crisp equivalence (`K4`) does **not** survive in Situations 1 and 3; material consumption does **not** survive in Situation 2. Therefore, the four shared necessities do **not** establish structural equivalence across recipes, proofs, and unaligned experimental reports — they establish only the shared floor below which no non-trivial investigation of *any* of the three can start.

---

### F. Unresolved Boundary

The earliest point at which further progress stalls without an additional, currently unjustified commitment occurs **immediately after recognizing incompleteness or ambiguity**:

- The four surviving floor commitments (`K3`, `K6`, `K7`, `K9`) suffice to **diagnose** that a recipe is incomplete, a proof is stuck, or two experimental reports have multiple compatible alignments (`D3`, `D4`).
- They do **not** suffice to **close** any of those gaps legitimately:
  1. By **Result D3**, passive inspection of unaligned internal structures cannot break symmetry between competing correspondences;
  2. By **Result D4**, even an explicit adequacy criterion does not select a unique compression when acceptable sets overlap pairwise;
  3. By **Result D1b**, without an extra stability commitment (`K4`), chaining locally indistinguishable readings or tolerances can accumulate into a global contradiction.

To move from *registering a gap* to *repairing a gap* — whether by adding a calibration probe between two experimental reports, testing a recipe substitution, or discharging a missing lemma in a proof — the investigation must introduce a new commitment (**`K10`: case-binding / bridge warrant**): what justifies treating a newly introduced observation, intervention, or correspondence as bound to the *same* underlying situation rather than as an arbitrary stipulation or change of subject. That commitment has not yet been derived or bounded.

---

### G. Next Investigation

**When two partial presentations or two stages of an incomplete investigation leave an underdetermined gap that passive internal structure cannot close, what is the weakest defensible commitment that warrants binding a new observation, intervention, or correspondence to the *same* case — and what distinguishes a warranted bridge from an arbitrary convention?**

## Response and Prompt 1

# Round 1 — Review of Gemini's foundational investigation

Gemini has produced a useful first response. It has resisted premature unification, distinguished the investigative language from the investigated phenomenon, and identified several genuine finite mathematical results.

However, it has moved too quickly from **demonstrating conditional mathematical results** to **asserting foundational necessities**. We must correct that before proceeding.

I would accept D1–D5 into our provisional mathematical ledger, with qualifications. I would not yet accept K3, K6, K7 and K9 as the irreducible foundations of investigation.

The next investigation should follow Gemini's proposed question concerning case-binding and correspondence, but it must also challenge the assumptions that produced that question.

---

## 1. Mathematical review

| Result | Verdict | Qualification |
|---|---|---|
| D1a — Cotransitive apartness | **PROVED** | Establishes an equivalence relation, not identity itself. |
| D1b — Non-transitive indistinguishability | **PROVED** | Valid three-element countermodel. |
| D2 — Zero-persistence impossibility | **PROVED, RESTRICTED** | Valid for the specified terminal-output sequential device. The general impossibility claim is too strong. |
| D3 — Unbridged correspondence | **PROVED, RESTRICTED** | Establishes underdetermination of a particular correspondence in a symmetric model. |
| D4 — Non-unique least representation | **PROVED** | Valid counterexample to universal existence of a least adequate partition. |
| D5 — Global incompatibility | **PROVED** | Valid finite obstruction, conditional on supplied domains and constraints. |

These five results constitute the mathematical core of Gemini's response. 

### D1 — Equivalence is not identity

Gemini proves:

\[
x\approx y \iff \neg(x\#y)
\]

is an equivalence relation when apartness is symmetric, irreflexive and cotransitive.

This is correct.

But consider:

\[
E=\{a,b,c\},
\]

with

\[
\#=\{(a,c),(c,a),(b,c),(c,b)\}.
\]

Then:

\[
a\approx b,
\]

although \(a\) and \(b\) remain distinct elements of the investigative model.

Moreover, introduce a subsequently available predicate:

\[
P(a)=0,\qquad P(b)=1.
\]

The previous equivalence does not preserve \(P\).

Therefore, we must distinguish:

| Concept | Meaning |
|---|---|
| Identity | Being the same |
| Equivalence | Satisfying a specified equivalence relation |
| Indistinguishability | No separation under the available criterion |
| Absence of witnessed distinction | No separating witness has been supplied |
| Witnessed incompatibility | A positive incompatibility witness has been supplied |

These are not interchangeable.

There is an additional constructive issue. The converse of D1a does not generally follow intuitionistically:

\[
\operatorname{Transitive}(\neg\#)
\not\Rightarrow
\operatorname{Cotransitive}(\#).
\]

Gemini's commitment ledger asserts an *if and only if*, whereas its actual constructive proof establishes only one direction. 

**Required correction:** establish the additional logical assumptions needed for the converse.

---

### D2 — Persistence is relative to a demand and an interface

Gemini's memoryless-device result is valid for the property it specifies:

\[
d(0,1)=1,\qquad d(1,1)=0.
\]

A terminal-output device that sees only the final input cannot distinguish these histories.

But consider a different two-input demand:

\[
d(e_1,e_2)=e_2.
\]

This demand is perfectly computable without retaining the first input.

Consequently, the correct question is not:

> Does investigation require persistence?

It is:

> Which distinctions between prior occurrences must remain accessible to satisfy a specified subsequent demand?

This is substantially more interesting.

For a supplied demand \(d\), define the residual behavior of a history \(h\):

\[
R_h(c)=d(hc),
\]

where \(c\) is an admissible continuation.

Then define:

\[
h\equiv_d h'
\iff
\forall c,\quad R_h(c)=R_{h'}(c).
\]

Under appropriate assumptions, the residual equivalence classes characterize the distinctions that a deterministic state representation must retain.

This suggests a route toward **deriving demand-relative retention requirements**, rather than introducing persistence as a universal primitive.

It also exposes a limitation: histories, concatenation, continuation and evaluation have all been supplied. We have not derived any of them.

**Status: proposed direction for investigation, not an accepted foundation.**

---

### D3 — Correspondence need not be resolved completely

This is potentially the most important result in the response.

Gemini demonstrates two equally admissible correspondences between symmetric presentations. 

But suppose the demand is:

\[
d(\phi)=
\begin{cases}
1 & \phi\text{ preserves apartness},\\
0 & \text{otherwise}.
\end{cases}
\]

Both correspondences satisfy the demand.

We therefore have:

\[
|\Phi|=2
\]

but

\[
|\{d(\phi):\phi\in\Phi\}|=1.
\]

The correspondence is unresolved, yet the demand is resolved.

Now consider:

\[
d'(\phi)=[\phi(a_0)=b_0].
\]

Then:

\[
|\{d'(\phi):\phi\in\Phi\}|=2.
\]

The ambiguity matters only for the second demand.

This suggests an important distinction:

**An unresolved distinction is not necessarily an obstruction.**

It becomes an obstruction relative to a demand when admissible alternatives produce incompatible answers to that demand.

We should investigate whether a system can legitimately proceed without establishing identity, selecting a correspondence or reconstructing an underlying common case.

---

### D4 — Adequacy is not necessarily canonical

Gemini's three-element construction is correct:

\[
A_1=\{1,2\},
\qquad
A_2=\{0,2\},
\qquad
A_3=\{0,1\}.
\]

Every pair has a common acceptable answer:

\[
A_i\cap A_j\neq\varnothing.
\]

But:

\[
A_1\cap A_2\cap A_3=\varnothing.
\]

This establishes something stronger than mere non-uniqueness of compression: **pairwise compatibility is insufficient to establish joint adequacy.**

It also means a binary incompatibility relation may fail to capture all relevant obstructions.

In this example, the pairwise incompatibility graph is empty. Nevertheless, a genuine three-way obstruction exists.

This directly challenges Gemini's elevation of binary apartness to a foundational necessity.

We must investigate whether incompatibility is fundamentally binary, higher-arity, or dependent on the particular presentation of a demand.

---

### D5 — Failure without an expected answer

The result is correct, but the terminology needs tightening.

Gemini has established failure without a prescribed target **value**.

It has not established failure without a supplied criterion.

The following are supplied:

\[
V=\{v_1,v_2,v_3\},
\]

\[
Y=\{0,1\},
\]

and

\[
v_1\#v_2,\qquad
v_2\#v_3,\qquad
v_3\#v_1.
\]

The obstruction is the impossibility of jointly satisfying those commitments.

This raises a further foundational question: whether failure belongs to a phenomenon itself or to the relationship between a phenomenon, a presentation and a collection of requirements.

We should leave that question open.

---

## 2. Review of the proposed foundations

Gemini retains four candidates and subsequently identifies four allegedly necessary commitments across its three example domains. Pasted text(20261228-072807).txt

I would change their status as follows.

| Commitment | Revised status | Reason |
|---|---|---|
| K1 — Investigative language | **SUPPLIED** | Necessary for this particular symbolic investigation; universal necessity not established. |
| K2 — Finite collections | **SUPPLIED** | Investigative instrument. |
| K3 — Binary apartness | **DEFINED / OPEN** | Symmetry, irreflexivity and binary arity have not been justified as universal. |
| K4 — Cotransitivity | **OPTIONAL** | Produces additional structure. |
| K5 — Indistinguishability | **DEFINED** | Must not be identified with identity or absence of evidence. |
| K6 — Retention or co-presence | **CONDITIONALLY REQUIRED** | Depends on demand and access model. |
| K7 — Adequacy criterion | **DEFINED / CONDITIONALLY REQUIRED** | Required for nontrivial adequacy judgments, not necessarily every investigation. |
| K8 — Directed transition | **DEFINED** | Operational model, not derived primitive. |
| K9 — Presentation interface | **DEFINED / OPEN** | Source, report, map and accessibility remain supplied. |
| K10 — Bridge warrant | **OPEN** | Neither universal necessity nor sufficient conditions established. |

Gemini's claim that C1–C4 are *incomparable minimal candidates* is also premature.

Incomparability requires a specified comparison relation between foundations. Minimality requires a specified space of alternatives and an admissible elimination relation.

Neither has been supplied.

The four candidates are useful structures. Their foundational status remains unresolved.

---

## 3. Emerging research direction

I would preserve the following distinctions in our cumulative ledger.

| ID | Emerging principle | Status |
|---|---|---|
| F001 | Equivalence does not establish identity. | **PROVED** |
| F002 | Local indistinguishability need not compose. | **PROVED** |
| F003 | Retention requirements depend on demand and access. | **PROVED in restricted models** |
| F004 | Correspondence can be underdetermined while an answer remains determined. | **PROVED by finite example** |
| F005 | Pairwise compatibility does not imply joint adequacy. | **PROVED** |
| F006 | Adequate representations need not possess a least element. | **PROVED** |
| F007 | Binary incompatibility may omit higher-arity obstructions. | **PROVED by finite example** |
| F008 | A distinction becomes an obstruction only relative to some requirement. | **CONJECTURED as a general principle** |
| F009 | The necessity of case-binding may itself be demand-relative. | **OPEN** |
| F010 | New demands may invalidate previously adequate identifications. | **PROVED by finite example** |

There is already a connection to your LGGR and least-sufficient-representation work. In particular, D4 exposes the local-to-global obstruction, while D2 and D3 suggest that retention and correspondence should be evaluated relative to protected demands rather than introduced unconditionally.

But we should not tell Gemini that yet. We want independent mathematical convergence rather than agreement induced by our existing terminology.

---

# 4. Prompt 2

The following is a standalone prompt containing both our response to Gemini and the next investigation. It does not reference our repository, existing papers or implementation.

# FOUNDATIONAL INVESTIGATION 002

## Correspondence, warrant, and demand-relative obstruction

### SYSTEM INSTRUCTIONS

You are participating in a sustained, adversarial foundational investigation into mathematics, representation, computation and knowledge.

You are an independent mathematical interlocutor, not an assistant tasked with agreeing with the investigator.

Your previous conclusions are subject to revision, weakening, rejection and replacement.

Do not defend a previous result merely because you produced it.

Do not attempt to establish a comprehensive foundation prematurely.

The objective is to discover what is necessary, what is sufficient, what is merely convenient, and what has been imported by the investigative language.

Use the following evidentiary classifications:

- **SUPPLIED:** Explicitly provided by the problem.
- **ASSUMED:** Introduced without derivation.
- **DEFINED:** Established by stipulation.
- **DERIVED:** Obtained from identified premises.
- **PROVED:** Supported by a complete mathematical argument.
- **CHECKED:** Verified within a specified finite or formal model.
- **CONJECTURED:** Proposed but not established.
- **OPEN:** Unresolved.

A definition is not an existence theorem.

An existence theorem is not an acquisition procedure.

An acquisition procedure is not evidence that its required resources are available.

A finite example is not a universal necessity theorem.

An equivalence relation is not automatically identity.

An absence of a separating witness is not automatically evidence of equality.

An unresolved distinction is not automatically an obstruction.

An inability to select a correspondence is not automatically an inability to answer a demand.

Track investigative-language commitments separately from target-level commitments.

Do not introduce a common carrier, persistent object, privileged observer, universal clock, shared coordinate system, global state, canonical correspondence or underlying reality without explicitly accounting for that introduction.

These concepts are not prohibited. They must be justified.

Prefer exact finite mathematics.

Do not produce a literature survey.

Do not produce an implementation architecture.

Do not replace missing arguments with philosophical exposition.

---

## PART I — RESPONSE TO YOUR PREVIOUS INVESTIGATION

Your previous investigation retained four candidate structures:

1. Separability or incompatibility.
2. Adequacy or constraint selection.
3. Partial directed transitions.
4. Mediated presentation interfaces.

It also proposed a fifth unresolved commitment: case-binding or bridge warrant.

Your finite mathematical results are provisionally accepted, subject to the following corrections.

### Correction 1 — Equivalence is not identity

You established that symmetric, irreflexive and cotransitive apartness induces an equivalence relation:

\[
x\approx y\iff\neg(x\#y).
\]

This does not establish identity, unrestricted substitutability, or preservation under subsequently introduced predicates.

Consider:

\[
E=\{a,b,c\},
\]

\[
\#=\{(a,c),(c,a),(b,c),(c,b)\}.
\]

Then \(a\approx b\).

Introduce:

\[
P(a)=0,\qquad P(b)=1.
\]

The original equivalence does not preserve \(P\).

Additionally, your commitment ledger asserted that indistinguishability is an equivalence relation if and only if apartness is cotransitive. Your constructive proof established only the forward construction from cotransitive apartness to equivalence.

Determine whether the converse requires additional logical assumptions.

Distinguish:

- Identity.
- Equivalence.
- Indistinguishability relative to a criterion.
- Absence of a witnessed distinction.
- Positive evidence of indistinguishability.
- Positive evidence of incompatibility.

Do not collapse these concepts.

### Correction 2 — Persistence is demand-relative

Your zero-persistence impossibility theorem applies to a specified sequential device with a terminal-output interface.

It does not establish that every joint demand requires persistence.

For example:

\[
d(e_1,e_2)=e_2
\]

requires no retention of \(e_1\).

Investigate the distinction between persistence as an assumed property and retention as a resource required by a specified demand.

One possible investigative construction is:

\[
h\equiv_{\mathcal D}h'
\iff
\forall d\in\mathcal D,\ \forall c\in C,\quad
d(hc)=d(h'c).
\]

Here histories, continuations, concatenation, demands and evaluation are supplied investigative structures.

Do not treat them as derived primitives.

Determine which conclusions can legitimately be obtained from this construction and which cannot.

### Correction 3 — Correspondence ambiguity need not obstruct an answer

Consider two presentations admitting two equally valid correspondences:

\[
\Phi=\{\phi_1,\phi_2\}.
\]

For a demand \(d\), suppose:

\[
d(\phi_1)=d(\phi_2).
\]

The correspondence is unresolved, but the demand has a determined answer.

For another demand \(d'\), suppose:

\[
d'(\phi_1)\neq d'(\phi_2).
\]

The same correspondence ambiguity now obstructs a determined answer.

Investigate whether the requirement for a bridge is itself demand-relative.

Do not assume that resolving a demand requires reconstructing a unique correspondence.

### Correction 4 — Binary incompatibility may be insufficient

Consider:

\[
A_1=\{1,2\},
\]

\[
A_2=\{0,2\},
\]

\[
A_3=\{0,1\}.
\]

Every pair has a nonempty intersection, but:

\[
A_1\cap A_2\cap A_3=\varnothing.
\]

A binary incompatibility graph constructed from pairwise disjointness contains no edges.

Nevertheless, a joint obstruction exists.

Investigate whether binary apartness is sufficient to represent the relevant notion of obstruction.

If higher-arity incompatibility can be reduced to binary incompatibility by introducing auxiliary structure, identify exactly what that auxiliary structure costs and presupposes.

Do not confuse representability with foundational necessity.

### Correction 5 — Failure without a target value

Your three-locus incompatibility result establishes failure without a prescribed target value.

It does not establish failure without supplied constraints.

Distinguish:

- Failure to satisfy a supplied criterion.
- Joint inconsistency of supplied requirements.
- Failure to obtain a witness.
- Failure of an available procedure.
- Failure of a representation to preserve a distinction.
- Failure of a proposed correspondence.

Determine which of these notions can be reduced to others and under what assumptions.

### Correction 6 — Minimality and incomparability

Your four candidate structures were described as incomparable minimal foundations.

No comparison relation between candidate foundations was formally supplied.

No admissible elimination relation was formally supplied.

No space of alternative foundations was formally supplied.

Consequently, minimality and incomparability have not yet been established.

Either supply a precise restricted meaning for these claims and prove them, or withdraw the claims.

---

## PART II — THE NEXT FOUNDATIONAL QUESTION

Your previous investigation ended with the following question:

When two partial presentations or two stages of an incomplete investigation leave an underdetermined gap that passive internal structure cannot close, what is the weakest defensible commitment that warrants binding a new observation, intervention or correspondence to the same case, and what distinguishes a warranted bridge from an arbitrary convention?

We will investigate this question, but we will not assume that binding to the same case is necessary.

The central question is:

**When does an unresolved relationship between presentations constitute an obstruction to a demand, and what additional evidence, if any, is required to remove that obstruction?**

---

## PART III — REQUIRED INVESTIGATIONS

### Investigation A — No privileged correspondence

Construct two finite presentations with independently supplied local structures.

Do not initially supply a privileged correspondence between them.

At the investigative level, enumerate admissible correspondences.

Construct the smallest examples exhibiting:

1. Multiple admissible correspondences with one determined answer.
2. Multiple admissible correspondences with multiple possible answers.
3. No admissible correspondence.
4. A unique admissible correspondence that nevertheless fails an independently supplied adequacy requirement.

Explain the distinction between correspondence existence, uniqueness, adequacy and operational availability.

Determine whether any of these properties implies another.

### Investigation B — Answering without reconstructing

Let \(\Phi\) be a supplied collection of admissible correspondences.

For a single-valued demand \(d\), investigate:

\[
V_d=\{d(\phi):\phi\in\Phi\}.
\]

For a set-valued demand with acceptable answers \(A_d(\phi)\), investigate:

\[
W_d=\bigcap_{\phi\in\Phi}A_d(\phi).
\]

Determine the conditions under which a common answer is possible without selecting a correspondence.

Account explicitly for:

- Empty correspondence collections.
- Empty acceptable-answer sets.
- Multiple acceptable answers.
- Undecidable admissibility.
- Incomplete enumeration.
- Unknown or inaccessible evaluation.

Distinguish the mathematical existence of a common answer from the ability to produce or verify one.

Attempt to weaken or eliminate the supplied collection \(\Phi\).

### Investigation C — What is a bridge warrant?

Do not define a warranted bridge simply as a bridge that is warranted.

Construct competing finite interpretations of warrant.

Consider whether warrant can arise from:

- An explicitly supplied identification.
- A new separating observation.
- Preservation of an independently supplied relation.
- Agreement across multiple independent comparisons.
- A reproducible intervention.
- A consistency requirement.
- An explicit convention.

For each candidate, determine what it establishes and what it leaves unresolved.

In particular, distinguish a convention that is adequate for a demand from an empirical assertion about an underlying case.

Construct examples in which these coincide and examples in which they do not.

Do not assume that empirical warrant can be reduced to mathematical consistency.

### Investigation D — Learning from an unresolved demand

Suppose an investigation currently admits several alternatives.

A new report is obtained.

Investigate when this report legitimately reduces the admissible alternatives.

Do not silently assume that the new report belongs to the same investigation, source or case.

Account for the rule that associates the new report with existing records.

Determine whether this association rule:

1. Must be supplied.
2. Can be derived from existing records.
3. Can itself remain ambiguous.
4. Can be irrelevant to the current demand.
5. Can introduce a new obstruction.

Construct a finite example where a new report appears to resolve an ambiguity but does so only because an unwarranted identification has been introduced.

Construct another example where a demand becomes answerable even though the association remains ambiguous.

### Investigation E — Higher-arity obstruction

Generalize the three-set intersection example.

Investigate whether, for every integer \(n\geq 2\), there exists a family of \(n\) finite acceptable-answer sets such that every proper subfamily has a common acceptable answer but the full family does not.

If so, provide a construction and proof.

Determine the implications for an investigative language that records only pairwise compatibility.

Investigate whether bounded-arity compatibility information can be sufficient under additional structural assumptions.

Clearly distinguish:

- An obstruction in the supplied constraints.
- An obstruction in their representation.
- An obstruction caused by the available comparison language.

### Investigation F — Retention without persistent identity

Construct a finite investigation in which successive records contribute to a demand without requiring a persistent object identifier.

Determine exactly what association, ordering, accessibility or continuation structure is nevertheless required.

Then construct a second investigation in which the absence of persistent identification prevents a specified demand from being answered.

Compare the two investigations.

Determine whether their difference lies in the records, the demand, the available comparisons, or some combination of these.

Do not infer the necessity of persistent identity from the necessity of retaining information.

### Investigation G — Cross-domain tests

Test your results against three deliberately different cases.

#### Case 1: Recipe adaptation

Two incomplete descriptions of a recipe admit several interpretations.

Determine when a substitution can be justified without reconstructing the original recipe uniquely.

Distinguish mathematical compatibility from actual culinary adequacy.

#### Case 2: Mathematical proof

Two different interpretations of an incomplete proof admit several possible intermediate lemmas.

Determine when the target proposition can be established without identifying which intermediate lemma the original author intended.

Distinguish proof validity from historical reconstruction.

#### Case 3: Experimental reports

Two independently obtained experimental reports admit several possible alignments.

Determine when a specified conclusion is invariant under every admissible alignment.

Determine when additional calibration or comparison evidence is necessary.

Do not claim that the three domains are structurally equivalent merely because the same investigative mathematics can be applied to them.

---

## PART IV — ADVERSARIAL REVIEW

Act successively as three independent mathematical reviewers.

### Reviewer

State the strongest exact results obtained.

Identify every premise required by each result.

### Adversary

Attack the results.

Search specifically for:

- Hidden common carriers.
- Hidden identities.
- Hidden association rules.
- Hidden demands.
- Hidden evaluation procedures.
- Hidden completeness assumptions.
- Illegitimate quantification over unavailable alternatives.
- Confusion between existence and access.
- Confusion between convention and empirical warrant.
- Claims of minimality without an elimination order.
- Claims of universality based on finite examples.

Construct explicit countermodels wherever possible.

### Response

Repair, weaken or withdraw each attacked claim.

Do not retain a stronger claim merely because it is more attractive.

---

## PART V — REQUIRED OUTPUT

### A. Revised commitment ledger

For every commitment, provide:

- Identifier.
- Precise statement.
- Investigative or target level.
- Dependencies.
- Evidentiary status.
- Whether it can be eliminated.
- What is lost upon elimination.

Retain previous identifiers where appropriate.

### B. Corrections to the previous investigation

For each of the six corrections, state:

- Accepted, rejected or partially accepted.
- Mathematical justification.
- Revised theorem or counterexample.
- Remaining assumptions.

### C. Exact mathematical results

Provide complete proofs.

Separate mathematical results from proposed interpretations.

### D. Finite countermodel ledger

For each countermodel, provide:

- Target claim.
- Supplied structure.
- Explicit finite data.
- Computed or proved contradiction.
- Scope of the refutation.

### E. Reusable constructions

Record mathematical constructions that survived the adversarial review.

For each construction, specify:

- Required inputs.
- Required premises.
- Output.
- Preservation guarantees.
- Failure conditions.
- Whether an acquisition procedure has been established.

### F. Antibodies

Record invalid inference patterns exposed during this investigation.

For each antibody, specify:

- Invalid inference.
- Why it fails.
- Smallest known counterexample.
- Conditions under which a corrected inference becomes valid.

### G. Cross-domain findings

State only what has genuinely survived all three domain tests.

Do not promote shared investigative vocabulary into a universal ontology.

### H. Earliest unresolved boundary

Identify the earliest point at which progress requires an additional unjustified commitment.

It is permissible for this boundary to precede the boundary identified in the previous investigation.

### I. Next investigation

Return exactly one foundational question arising from the unresolved boundary.

Do not select the next question merely because it would advance a preferred mathematical programme.

---

## FINAL INSTRUCTION

We are not yet constructing a theory of everything.

We are investigating the conditions under which a system can legitimately retain, discard, compare, combine, revise or introduce distinctions.

A small theorem with fully exposed premises is more valuable than a comprehensive foundation with hidden commitments.

If a correspondence is unnecessary, do not construct it.

If a distinction is unnecessary, do not preserve it merely because it is available.

If an obstruction cannot be removed using the supplied resources, identify precisely what remains unresolved.

Do not manufacture closure.

---

## 5. Where we stand

The most significant emerging direction is the separation of four questions:

\[
\boxed{\text{What is distinguishable?}}
\]

\[
\boxed{\text{What must be distinguished?}}
\]

\[
\boxed{\text{What can actually be distinguished?}}
\]

\[
\boxed{\text{What warrants introducing a distinction?}}
\]

These questions are related, but their answers need not coincide.

A representation might contain distinctions that are unnecessary. A demand might require distinctions that are inaccessible. An investigation might introduce distinctions that are mathematically convenient but empirically unwarranted.

Understanding those differences could provide a common mathematical basis for learning, representation, abstraction and obstruction removal without requiring that the investigated domains share a common ontology.

**Verification and limitations:** I reviewed Gemini's supplied response mathematically, but have not formalized these results in Lean or executed exhaustive finite checkers. I have deliberately redirected Prompt 2 toward demand-relative correspondence rather than accepting case-binding as the next necessary primitive. That is an investigative decision, not an established foundational conclusion. No repository changes have been made.

## Response 1 

# FOUNDATIONAL INVESTIGATION 002 — RESPONSE

### Preliminary Note on Method and Revision

Every correction in Part I is mathematically substantive. In what follows, overstated necessity, biconditional, and minimality claims from Investigation 000 are **explicitly weakened or withdrawn**, all seven required investigations (A–G) are executed with exact finite constructions, and an explicit three-role adversarial review (Reviewer / Adversary / Response) precedes the required output sections A–I. Throughout, **investigative-language commitments** ($\mathcal{L}$) are kept strictly separate from **target-level commitments**.

---

## Three-Role Adversarial Review (Summary of Part IV Audit)

### 1. Reviewer (Strongest Exact Results & Required Premises)
The strongest exact results established below (proved in full in Section C) are:
1. **Intuitionistic Non-Invertibility of Apartness (`R1`):** A 3-world, 3-element Kripke countermodel proves $\operatorname{Transitive}(\neg\#) \not\vdash_{\text{IPC}} \operatorname{Cotransitive}(\#)$; the converse holds classically via DNE on `#`-disjunctions. *Premises:* finite Kripke semantics in $\mathcal{L}$.
2. **Demand-Relative Retention Lower Bound (`R2`):** Within supplied $(H, C, \cdot, \mathcal{D}, \text{eval})$ for single-valued demands, any deterministic state machine computing every $d \in \mathcal{D}$ sequentially requires at least $|H/{\equiv_{\mathcal{D}}}|$ states, and expansion $\mathcal{D}_1 \subseteq \mathcal{D}_2$ refines ${\equiv_{\mathcal{D}}}$. *Premises:* supplied histories, concatenation, single-valuedness, deterministic state interface.
3. **Correspondence Independence & Invariance (`R3`, `R4`):** Explicit finite models A1–A4 prove that among `{Existence, Uniqueness, Adequacy, Operational Availability}`, only `Uniqueness → Existence` and `Operational Availability of an adequate bridge → Existence ∧ Adequacy` hold; common answers exist without selecting $\phi \in \Phi$ iff $|V_d| = 1$ (single-valued) or $\Phi \neq \emptyset \land W_d \neq \emptyset$ (set-valued). *Premises:* supplied $\Phi$, common output space $Y$, non-emptiness of $\Phi$.
4. **Exact $n$-Arity Obstruction & Universe Lower Bound (`R5`):** For every $n \ge 2$, $A_i = \{0, \dots, n-1\} \setminus \{i\}$ has every proper subfamily intersecting and full intersection empty; moreover, ANY such $n$-family requires $|Y| \ge n$. Bounded arity $k$ suffices under explicit extra structure ($k=2$ for $|A_i| \le 1$ or 1D intervals; $k=d+1$ for convex sets in $\mathbb{R}^d$). *Premises:* finite sets and Pigeonhole/cardinality in $\mathcal{L}$.
5. **Three-Rung Retention vs. Persistent Identity Separation (`R6`):** Idempotent-set demands need neither source ID nor multiplicity; symmetric multiset demands need multiplicity + retention without persistent source ID (F1); cross-step trajectory demands fail even with complete anonymous history retention unless persistent source ID is supplied (F2). *Premises:* explicit arrival-vs-source semantics.

### 2. Adversary (Attacks & Hidden-Commitment Catches)
1. **Hidden Common Output Universe $Y$ in `V_d`, `W_d`, and `R5`:** Writing $W_d = \bigcap_{\phi \in \Phi} A_d(\phi)$ silently presupposes that every admissible correspondence $\phi \in \Phi$ reports answers in the **same** codomain $Y$ with shared equality. Countermodel: if $\phi_1$ reports temperature in Celsius (`{0}`) and $\phi_2$ in Kelvin (`{273.15}`), their set intersection is empty even though both describe the exact same physical state!
2. **Illegitimate Quantification Over Unavailable $\Phi$:** Treating $y \in \bigcap_{\phi \in \Phi} A_d(\phi)$ as an actor-usable criterion confuses **auditor-level mathematical existence** with **actor-level verification**. An actor holding only a finite sample $\hat{\Phi} \subsetneq \Phi$ cannot certify universal agreement over $\Phi$.
3. **Hidden Closed-World Premise in Ambiguous-Association Resolution (Example D.2):** Resolving $d = s_0 = 0$ from anonymous `"0"` on $\Phi_0 = \{(0, 0), (1, 1)\}$ silently assumes that `"0"` *must* come from $\{s_0, s_1\}$! Countermodel: adding one unlisted external source $\alpha_{\text{ext}}$ reporting `"0"` makes $((1, 1), \alpha_{\text{ext}})$ compatible, immediately restoring $V_d = \{0, 1\}$!
4. **Hidden Multiplicity / Slot-Identity in F1:** Claiming sum $r_1 + r_2 + r_3$ needs "no persistent identity" hides **arrival-slot distinctness** (knowing three separate arrivals occurred rather than re-reading one arrival three times).
5. **Quantifier Conflation in Cross-Domain Test G (Proof vs. Recipe/Experiment):** In Case 1 (recipe) and Case 3 (experiments), hidden alternatives $\phi \in \Phi$ are **adversarial/epistemic** — an answer must survive **all** of them ($\forall \phi$, intersection $W_d$). In Case 2 (incomplete proof), multiple candidate intermediate lemmas are **constructive choices** — the actor only needs **one** valid proof ($\exists \psi$, union)! Lumping both under one $\Phi$ conflates $\Phi_{\forall}$ with $\Phi_{\exists}$.

### 3. Response (Repairs, Weakenings & Withdrawals)
- **Hit 1 accepted:** Explicit common output space $Y$ (or supplied output-translation maps $\tau_\phi : Y_\phi \to Y$) is added to the commitment ledger (`K11`) as a required premise of `V_d`, `W_d`, and `R5`.
- **Hit 2 accepted:** `R4` is explicitly split into an **auditor existence theorem** vs. an **actor certification rule** requiring either an intensional invariance proof $\vdash \forall \phi,\ \Pi(\phi) \to y \in A_d(\phi)$ plus a non-emptiness witness, or an explicit completeness guarantee $\hat{\Phi} = \Phi$.
- **Hit 3 accepted:** Source-closure of the association space $\mathcal{A}$ (`K12`) is made an explicit premise of D.2 — and directly exposes the **earliest unresolved boundary** in Section H!
- **Hit 4 accepted:** F1 is sharpened into the **three-rung hierarchy** separating idempotent demands (neither source ID nor multiplicity), symmetric multiset demands (arrival multiplicity without persistent source ID), and trajectory demands (persistent source ID required).
- **Hit 5 accepted:** $\Phi_{\forall}$ (epistemic/hidden alternatives requiring universal survival) and $\Phi_{\exists}$ (constructive choices requiring existential witness) are formally separated (`K13`, Antibody `AB7`).

---

## A. Revised Commitment Ledger

| ID | Precise Statement | Level | Dependencies | Status | Eliminable? | What Is Lost Upon Elimination |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **K1** | Investigative language $\mathcal{L}$ (finite syntax, token re-identifiability, arity, constructive/classical inference rules explicitly toggled) | Instrument | Logic, syntactic identity | **SUPPLIED** | No (inside symbolic inquiry) | Ability to state claims, proofs, or countermodels. |
| **K2** | Finite meta-collections, cardinality, finite Kripke frames | Instrument | Collections, finite arithmetic | **SUPPLIED** | No (for finite countermodel proofs) | Finite refutations (`CM1`–`CM12`) and cardinality lower bounds. |
| **K3** | Binary symmetric irreflexive incompatibility `#` | Target | Arity-2 pairing, negation in $\mathcal{L}$ | **DEFINED / OPEN** (not universal!) | Yes (for higher-arity constraints) | Binary separation; **cannot** capture $(k+1)$-ary obstructions (`R5`). |
| **K4** | Co-transitivity of `#`: $x \# z \to x \# y \lor y \# z$ | Target (optional) | `K3`, disjunction in $\mathcal{L}$ | **DEFINED / OPTIONAL** | Yes | Transitivity of derived $\neg\#$ (`CM1`); removing yields tolerance relations. |
| **K4b** | Classical DNE on `#`-disjunctions: $\neg\neg(x\#y \lor y\#z) \to x\#y \lor y\#z$ | Instrument (logic toggle) | `K1`, `K3` | **ASSUMED** (only for converse of D1a) | Yes (in IPC) | Converse `Transitive(¬#) → Cotransitive(#)` (`CM2`). |
| **K5** | Derived indistinguishability $x \approx y :\!\iff \neg(x \# y)$ | Target | `K3`, negation in $\mathcal{L}$ | **DEFINED** | Yes | Must **never** be identified with identity (`CM3`), absence of witness, or preservation under new predicates. |
| **K6** | Demand-relative retention (residual state space of size $\ge |H/{\equiv_{\mathcal{D}}}|$) | Target (conditional) | Supplied $(H, C, \cdot, \mathcal{D}, \text{eval})$ | **CONDITIONALLY REQUIRED** (`R2`) | Yes, when $|H/{\equiv_{\mathcal{D}}}| = 1$ (e.g. $d(e_1,e_2)=e_2$) | Computing sequential demands whose residual classes split past prefixes. |
| **K6b** | Record-arrival multiplicity vs. persistent source identity | Target (conditional) | `K6`, counting or ID binding | **CONDITIONALLY REQUIRED** (`R6`) | Multiplicity eliminable for idempotent demands; source ID eliminable for symmetric demands | Multiplicity: counting sums; Source ID: cross-step individual trajectory demands (`CM11`). |
| **K7** | Non-trivial adequacy / coherence criterion $A$ (single- or set-valued) | Target | At least one admissible/inadmissible split | **DEFINED / CONDITIONALLY REQUIRED** | Yes (in pure structural description with no adequacy demand) | Notion of adequacy, representation error, or target-mismatch failure. |
| **K8** | Partial directed transitions ($s \xrightarrow{a} s'$, permitting `stuck`) | Target | Step asymmetry, preconditions | **DEFINED** | Yes (in passive historical-report comparisons) | Operational interventions, irreversibility, procedural blockage failures. |
| **K9** | Mediated presentation interface ($\rho_k : I_k \rightharpoonup O$) | Target | Coupling channel, `K3` on $O$ | **DEFINED / OPEN** | Yes (when working inside a single direct presentation) | Modeling lossy access and unaligned multi-presentation ambiguity. |
| **K10** | Bridge / association warrant ($\alpha$ binding new report or bridge to a case) | Target (conditional) | `K9`, `K12` | **CONDITIONALLY REQUIRED** (`R3`, D.1/D.2) | Yes, when demand is invariant across $\Phi_{\forall}$ or $\mathcal{A}$ | Settling symmetry-breaking or source-sensitive demands (`CM6`, `CM9`). |
| **K11** | Common output comparison space $Y$ (or translation maps $\tau_\phi : Y_\phi \to Y$) | Instrument / Target boundary | Equality or intersection on $Y$ | **SUPPLIED** (exposed by Adversary Hit 1) | No, for `V_d`/`W_d` as written | Well-typedness of $V_d$ and $W_d = \bigcap_\phi A_d(\phi)$. |
| **K12** | Admissible-alternative scope / closure ($\Phi$ and $\mathcal{A}$ delimitation) | Target / Epistemic boundary | Specification $\Pi$, non-emptiness witness | **OPEN** (earliest boundary, §H) | No, for universal invariance $W_d$ | Soundness of claiming no unlisted alternative invalidates $y \in W_d$ (`CM8`, `CM10`). |
| **K13** | Quantifier polarity split: epistemic $\Phi_{\forall}$ vs. constructive $\Phi_{\exists}$ | Instrument / Target boundary | `K7`, `K12` | **DERIVED** (Adversary Hit 5) | No (merging causes soundness errors) | Separating safety under unknown reality ($\bigcap$) from finding one valid construction ($\bigcup$). |

---

## B. Corrections to the Previous Investigation

### Correction 1 — Equivalence Is Not Identity & Converse of D1a
- **Disposition:** **ACCEPTED IN FULL.**
- **Mathematical justification:**
  1. `CM3` ($E = \{a,b,c\}$, $\# = \{(a,c),(c,a),(b,c),(c,b)\}$, $P(a)=0, P(b)=1$) proves $a \approx b$ does not entail $a = b$ or preservation of a newly introduced predicate $P$.
  2. The biconditional *"if and only if"* in Response 0's ledger is **withdrawn** in constructive logic: **Theorem R1 (`CM2`)** below constructs a 3-world Kripke countermodel proving $\operatorname{Transitive}(\neg\#) \not\vdash_{\text{IPC}} \operatorname{Cotransitive}(\#)$. The converse requires classical DNE on `#`-disjunctions (`K4b`).
- **Six strictly separated concepts (retained in ledger):**
  1. **Identity ($x = y$):** full indiscernibility across *all* predicates in $\mathcal{L}$.
  2. **Equivalence ($x \sim y$):** membership in a declared reflexive, symmetric, transitive relation.
  3. **Indistinguishability relative to criterion $C$ ($x \approx_C y$):** no element of $C$ separates $x$ from $y$ (may be non-transitive if $C$ has tolerance thresholds!).
  4. **Absence of witnessed distinction:** epistemic record state — no separating witness has yet been observed (implies neither $\approx_C$ nor $=$).
  5. **Positive evidence of indistinguishability:** a verified proof or exhaustive certification that $\forall c \in C,\ c(x) = c(y)$.
  6. **Positive evidence of incompatibility:** an explicit witness establishing $x \# y$ (or $A(x) \cap A(y) = \emptyset$).
- **Remaining assumptions:** Kripke soundness for IPC (`K1`, `K2`).

### Correction 2 — Persistence Is Demand-Relative
- **Disposition:** **ACCEPTED IN FULL.** Unqualified universal persistence is withdrawn from `K6`.
- **Mathematical justification:** `d(e_1, e_2) = e_2` has $|H/{\equiv_d}| = 1$ (zero retention needed). **Theorem R2** below characterizes exact minimal retention states via residual equivalence $h \equiv_{\mathcal{D}} h' \iff \forall d \in \mathcal{D},\ \forall c \in C,\ d(hc) = d(h'c)$, while explicitly restricting it to **supplied** $(H, C, \cdot, \mathcal{D}, \text{eval})$ and **single-valued** demands.
- **What cannot be inferred:** Does not derive histories, concatenation, or continuations; does not establish persistent object identity (Investigation F); does not bound probe/acquisition cost; does not directly yield an equivalence relation for set-valued demands (`D4`).
- **Remaining assumptions:** Deterministic sequential evaluation over supplied histories and single-valued demands.

### Correction 3 — Correspondence Ambiguity Need Not Obstruct an Answer
- **Disposition:** **ACCEPTED IN FULL.** Any implication that unresolved correspondence universally blocks progress is withdrawn.
- **Mathematical justification:** Proved by **Theorem R3 (Example A1 vs. A2)** and **Theorem R4**: ambiguity ($|\Phi| \ge 2$) is an obstruction **relative to a demand $d$** iff $|V_d| \ge 2$ (single-valued) or $W_d = \emptyset$ (set-valued). Example D.2 further shows a demand can be resolved even when **both** source state and association rule initially remain ambiguous.
- **Remaining assumptions:** Common answer space `K11` and closed/intensionally certified $\Phi$ (`K12`).

### Correction 4 — Binary Incompatibility May Be Insufficient
- **Disposition:** **ACCEPTED IN FULL.** Binary apartness `K3` is downgraded from foundational necessity to a special case (`arity = 2`).
- **Mathematical justification:** **Theorem R5** proves that for **every** $n \ge 2$, an $n$-set family exists with complete $(n-1)$-ary compatibility and empty $n$-ary intersection, requiring $|Y| \ge n$.
- **Cost & presuppositions of reducing $n$-ary to binary:** Reduction either (a) introduces auxiliary composite-conjunction states of size $\Omega(2^n)$ (presupposing a collection/product constructor), or (b) passes to the bipartite incidence graph $(I \sqcup Y, \notin)$ (presupposing explicit access to the full answer universe $Y$ and universal quantification $\forall y \in Y$). Neither shows binary incompatibility is foundationally sufficient on constraints alone.
- **Remaining assumptions:** Finite sets and Pigeonhole cardinality in $\mathcal{L}$.

### Correction 5 — Failure Without a Target Value vs. Supplied Constraints
- **Disposition:** **ACCEPTED IN FULL.** Refined to *"failure without a prescribed target value, NOT without supplied constraints."*
- **Six distinct failure notions and exact reducibility map:**
  1. **Criterion failure** ($y \notin A(x)$) — requires criterion $A$ and concrete output $y$.
  2. **Joint constraint inconsistency** ($\bigcap_{i \in I} A_i = \emptyset$) — reduces to universal criterion failure ($\forall y \in Y,\ \exists i,\ y \notin A_i$) **only if** $Y$ is supplied and quantified over; requires no prescribed target value.
  3. **Witness-acquisition failure** (search fails to find $y \in A$) — **does NOT reduce to (2)**! Exhausting a bounded search budget never proves $A = \emptyset$ (needs completeness/decidability of search!).
  4. **Procedural failure** ($s \not\xrightarrow{a}$ `stuck`) — **does NOT reduce to (2)**! One procedure getting stuck does not prove no other procedure reaches $A$.
  5. **Representation/projection failure** ($r(x) = r(x')$ while $A(x) \cap A(x') = \emptyset$, or $\bigcap_{x \in r^{-1}(z)} A(x) = \emptyset$) — reduces to (2) on the fiber $\{A(x) : x \in r^{-1}(z)\}$!
  6. **Correspondence failure** ($\phi$ fails relation preservation or induces $A_d(\phi) = \emptyset$) — reduces to (1) at the level of bridge admissibility $\Pi(\phi)$ or (2) when $\Phi = \emptyset$.
- **Remaining assumptions:** Explicit separation of epistemic/resource failure (3, 4) from mathematical emptiness (2, 5).

### Correction 6 — Minimality and Incomparability of C1–C4
- **Disposition:** **ACCEPTED IN FULL — UNQUALIFIED CLAIM WITHDRAWN.**
- **Revised restricted result (`R7`, Scope-Bounded Signature Independence):** Instead of claiming `C1`–`C4` are universally minimal or incomparable foundations, we assert ONLY the narrower provable claim: inside the **explicitly declared 4-component signature space** $\mathcal{S} = \{\#, A, \rightharpoonup, \rho\}$ under **model-theoretic definability** (first-order/isomorphism-preserving definability without new parameters), no single component is definable from the other three (**proved by 4 tiny finite automorphism/expansion countermodels** in Section D: `CM12`). Universal foundational minimality over all possible alternative formalisms remains **OPEN**.

---

## C. Exact Mathematical Results

*In every theorem below, the **Mathematical Result** is proved strictly inside $\mathcal{L}$, and any **Proposed Interpretation** is separated explicitly.*

### Result R1 — Exact Logical Status of the Converse of D1a [**PROVED**]
- **Theorem R1a (Intuitionistic Non-Derivability):** Over Intuitionistic Predicate Logic (IPC), symmetric irreflexive `#` plus transitivity of $\neg\#$ does **not** entail co-transitivity of `#`:
  $$\operatorname{Irref}(\#),\ \operatorname{Sym}(\#),\ \operatorname{Trans}(\neg\#) \;\not\vdash_{\text{IPC}}\; \operatorname{Cotrans}(\#).$$
- **Proof (Exact 3-World Kripke Model):** Define Kripke frame $(W, \le)$ with $W = \{w_0, w_1, w_2\}$, $w_0 < w_1$, $w_0 < w_2$ ($w_1, w_2$ incomparable), constant domain $E = \{x, y, z\}$, and monotone symmetric irreflexive relation `#`:
  - $\#(w_0) = \{(x, z), (z, x)\}$;
  - $\#(w_1) = \{(x, z), (z, x), (x, y), (y, x)\}$;
  - $\#(w_2) = \{(x, z), (z, x), (y, z), (z, y)\}$.
  Check forcing of $\neg(u \# v)$ (where $w \Vdash \neg\phi \iff \forall w' \ge w,\ w' \not\Vdash \phi$):
  1. At $w_0$: $(x, z) \in \#(w_0)$, $(x, y) \in \#(w_1)$, $(y, z) \in \#(w_2)$. Thus $w_0 \Vdash \neg(u \# v)$ holds **only** for diagonal pairs $u = v$, which is trivially transitive!
  2. At maximal world $w_1$: $\neg\#$ holds on diagonal pairs plus $\{(y, z), (z, y)\}$ (the equivalence partition $\{\{x\}, \{y, z\}\}$), hence transitive!
  3. At maximal world $w_2$: $\neg\#$ holds on diagonal pairs plus $\{(x, y), (y, x)\}$ (the equivalence partition $\{\{x, y\}, \{z\}\}$), hence transitive!
  Hence $w_0 \Vdash \operatorname{Irref}(\#) \land \operatorname{Sym}(\#) \land \operatorname{Trans}(\neg\#)$. Yet $w_0 \Vdash x \# z$, while neither $w_0 \Vdash x \# y$ nor $w_0 \Vdash y \# z$, so $w_0 \not\Vdash x \# y \lor y \# z$. By soundness of Kripke semantics for IPC, co-transitivity is not derivable in IPC. $\blacksquare$
- **Theorem R1b (Classical Converse):** Adding `K4b` ($\neg\neg(x\#y \lor y\#z) \to x\#y \lor y\#z$) yields the converse: assume $\operatorname{Trans}(\neg\#)$ and $x \# z$. If $\neg(x\#y \lor y\#z)$, then $\neg(x\#y) \land \neg(y\#z)$; by transitivity of $\neg\#$, $\neg(x\#z)$, contradicting $x\#z$. Thus $\neg\neg(x\#y \lor y\#z)$, and `K4b` gives $x\#y \lor y\#z$. $\blacksquare$
- *Proposed interpretation:* Constructively, knowing that $\neg\#$ is transitive does not supply a decision locating *which* side of a third element $y$ breaks when $x \# z$ is witnessed.

### Result R2 — Demand-Relative Retention & Monotonicity [**PROVED**]
- **Supplied investigative structure:** History set $H$, continuation set $C$, binary concatenation $(h, c) \mapsto hc$, single-valued demand family $\mathcal{D}$ of maps $d : HC \to Y$. Define $h \equiv_{\mathcal{D}} h' \iff \forall d \in \mathcal{D},\ \forall c \in C,\ d(hc) = d(h'c)$.
- **Theorem R2:**
  1. *Lower bound:* Any state representation $\sigma : H \to Q$ admitting an exact evaluator $F : \mathcal{D} \times Q \times C \to Y$ with $F(d, \sigma(h), c) = d(hc)$ for all $d, h, c$ satisfies $\sigma(h) = \sigma(h') \implies h \equiv_{\mathcal{D}} h'$, hence $|Q| \ge |H/{\equiv_{\mathcal{D}}}|$. Conversely, $\sigma(h) := [h]_{\equiv_{\mathcal{D}}}$ attains this bound.
  2. *Zero-retention criterion:* $|H/{\equiv_{\mathcal{D}}}| = 1 \iff \forall d \in \mathcal{D},\ \forall h, h' \in H,\ \forall c \in C,\ d(hc) = d(h'c)$.
  3. *Demand-expansion refinement:* If $\mathcal{D}_1 \subseteq \mathcal{D}_2$, then ${\equiv_{\mathcal{D}_2}} \subseteq {\equiv_{\mathcal{D}_1}}$, so $|H/{\equiv_{\mathcal{D}_2}}| \ge |H/{\equiv_{\mathcal{D}_1}}|$.
- **Proof:** (1) If $\sigma(h) = \sigma(h')$, then $d(hc) = F(d, \sigma(h), c) = F(d, \sigma(h'), c) = d(h'c)$ for all $d, c$, so $h \equiv_{\mathcal{D}} h'$; thus $\sigma$ factors into at least as many values as equivalence classes. Conversely, $F(d, [h], c) := d(hc)$ is well-defined by definition of $\equiv_{\mathcal{D}}$. (2) One equivalence class means all $h, h'$ are equivalent. (3) Universal quantification over a larger set $\mathcal{D}_2 \supseteq \mathcal{D}_1$ implies the condition on $\mathcal{D}_1$. $\blacksquare$
- *Proposed interpretation:* Retention is a demand-derived resource bound, not an unconditional primitive; adding a new demand can invalidate an earlier minimal quotient.

### Result R3 — Correspondence Properties Independence (Investigation A) [**PROVED**]
- **Theorem R3:** For two finite presentations $\mathcal{P}_1, \mathcal{P}_2$, admissible bijection set $\Phi$, and independent adequacy requirement $\mathcal{Q}$, define four properties:
  - $E$: $\Phi \neq \emptyset$ (Existence);
  - $U$: $|\Phi| = 1$ (Uniqueness);
  - $A$: $\exists$ adequate answer/correspondence satisfying $\mathcal{Q}$ (Adequacy);
  - $O$: the actor can construct and certify an adequate answer within its admitted operations and budget (Operational Availability).
  Then $U \implies E$ and $O \implies A$, and **no other implication among $\{E, U, A, O\}$ holds in general** (specifically: $E \not\implies U$, $E \not\implies A$, $U \not\implies A$, $A \not\implies U$, and $(E \land U \land A) \not\implies O$).
- **Proof:** $U \implies E$ is $|\Phi| = 1 \implies \Phi \neq \emptyset$; $O \implies A$ holds by definition of constructing a certified adequate answer. All five non-implications are witnessed by explicit finite countermodels `CM4`–`CM7` in Section D (covering A1: $E \land A \land \neg U$; A2: $E \land \neg U \land \neg A_{\text{det}}$; A3: $\neg E$; A4: $E \land U \land \neg A$; and an opaque 2-bit/38-bit access-limited parity-bridge instance where $E \land U \land A \land \neg O$). $\blacksquare$

### Result R4 — Answering Without Reconstructing & Intensional Elimination of $\Phi$ (Investigation B) [**PROVED**]
- **Supplied:** Common output space $Y$ (`K11`), admissible correspondence predicate $\Pi(\phi)$ defining $\Phi = \{\phi : \Pi(\phi)\}$.
- **Theorem R4a (Auditor Criterion):**
  1. For single-valued $d : \Phi \to Y$: a unique answer valid for every $\phi \in \Phi$ exists iff $|V_d| = 1$ (which automatically enforces $\Phi \neq \emptyset$ and constancy of $d$ on $\Phi$).
  2. For set-valued $A_d : \Phi \to \mathcal{P}(Y)$: a non-vacuous common acceptable answer valid for every $\phi \in \Phi$ exists iff **$\Phi \neq \emptyset$ AND $W_d := \bigcap_{\phi \in \Phi} A_d(\phi) \neq \emptyset$**.
- **Theorem R4b (Intensional Certification Without Enumerating $\Phi$):** Given an explicit witness $\phi_0$ with $\Pi(\phi_0)$ (certifying $\Phi \neq \emptyset$) and a concrete answer $y \in Y$ together with a proof $\vdash \forall \phi,\ \Pi(\phi) \to y \in A_d(\phi)$, it follows that $y \in W_d$ without ever enumerating or storing $\Phi$ extensionally.
- **Proof:** R4a is immediate from the definitions of $V_d$ and $W_d$ (note that if $\Phi = \emptyset$, $\bigcap_{\phi \in \emptyset} A_d(\phi) = Y$ vacuously, hence the explicit non-emptiness conjunct $\Phi \neq \emptyset$!). R4b: $\Pi(\phi_0)$ establishes $\Phi \neq \emptyset$; the universal proof gives $y \in A_d(\phi)$ for every $\phi \in \Phi$, so $y \in W_d$. $\blacksquare$

### Result R5 — General $n$-Arity Obstruction, Minimum Universe Size, and Bounded-Arity Sufficiency (Investigation E) [**PROVED**]
- **Theorem R5a (Exact $n$-Arity Family):** For every integer $n \ge 2$, let $Y_n = \{0, 1, \dots, n-1\}$ and $A_i = Y_n \setminus \{i\}$ for $i \in \{0, \dots, n-1\}$. Then:
  1. Every proper subfamily $S \subsetneq \{0, \dots, n-1\}$ has $\bigcap_{i \in S} A_i \neq \emptyset$;
  2. $\bigcap_{i=0}^{n-1} A_i = \emptyset$.
- **Proof:** (1) Since $S \neq \{0, \dots, n-1\}$, choose $j \in \{0, \dots, n-1\} \setminus S$. For every $i \in S$, $i \neq j$, so $j \in Y_n \setminus \{i\} = A_i$; thus $j \in \bigcap_{i \in S} A_i$. (2) Every $y \in Y_n$ satisfies $y \notin A_y$, so no element belongs to all $A_i$. $\blacksquare$
- **Theorem R5b (Tight Universe Lower Bound):** For any family $A_0, \dots, A_{n-1} \subseteq Y$ satisfying (1) and (2), necessarily $|Y| \ge n$.
- **Proof:** For each $k \in \{0, \dots, n-1\}$, the proper subfamily $\{0, \dots, n-1\} \setminus \{k\}$ has non-empty intersection; pick $y_k \in \bigcap_{i \neq k} A_i$. By (2), $y_k \notin A_k$. For any $j \neq k$, $y_j \in A_k$ while $y_k \notin A_k$, so $y_j \neq y_k$. Thus $y_0, \dots, y_{n-1}$ are $n$ pairwise distinct elements of $Y$, proving $|Y| \ge n$. $\blacksquare$
- **Theorem R5c (Exact Bounded-Arity Sufficiency Regimes):**
  1. *Single-valued / subsingleton sets ($|A_i| \le 1$):* Pairwise intersection ($k = 2$) implies full intersection! *Proof:* If every pair intersects, then $A_0 \cap A_0 = A_0 \neq \emptyset$, so $A_0 = \{y\}$. For every $i$, $\emptyset \neq A_0 \cap A_i \subseteq \{y\}$, forcing $y \in A_i$. $\blacksquare$
  2. *Closed bounded intervals in $(\mathbb{R}, \le)$:* Pairwise intersection ($k = 2$) implies full intersection! *Proof:* For $A_i = [l_i, u_i]$ ($i = 0, \dots, n-1$), set $L = \max_i l_i = l_{i^*}$ and $U = \min_j u_j = u_{j^*}$. Since $A_{i^*} \cap A_{j^*} \neq \emptyset$, there exists $z$ with $l_{i^*} \le z \le u_{j^*}$, hence $L \le U$, and $L \in \bigcap_i [l_i, u_i]$. $\blacksquare$ *(In $\mathbb{R}^d$, Helly's Theorem generalizes this to arity $k = d + 1$ for finite families of convex sets — **ESTABLISHED**.)*

### Result R6 — Three-Rung Hierarchy Separating Information Retention from Persistent Identity (Investigation F) [**PROVED**]
Let records arrive as finite observations from underlying loci $S = \{s_0, s_1\}$ over two steps $t \in \{1, 2\}$, where the actor sees only the step-by-step anonymous readings:
1. **Rung 0 (Idempotent-set demands, e.g. $d_{\text{OR}} = [\text{did any } 1 \text{ appear?}]$):** Requires 1 bit of retention (`seen_1`), **NO** arrival multiplicity (duplicating a record leaves `∨` unchanged), and **NO** persistent source identity.
2. **Rung 1 (Symmetric multiset demands, e.g. $d_{\text{sum}} = r_1 + r_2 + r_3$ — Investigation F1):** Requires $\lceil\log_2(m+1)\rceil$ bits of accumulator retention AND **arrival-slot multiplicity** (non-duplication of arrivals), yet **NO** persistent source identity and **NO** temporal order (`+` is commutative and associative).
3. **Rung 2 (Cross-step individual trajectory demands, e.g. $d_{\text{chg}} = [\exists s \in S,\ \text{val}_1(s) \neq \text{val}_2(s)]$ — Investigation F2):** Even storing the **entire** anonymous multiset sequence `({0, 1}, {0, 1})` verbatim fails to determine $d_{\text{chg}}$ (`CM11`), strictly requiring persistent source identity (or an explicit cross-step pairing $\phi : S_1 \to S_2$). $\blacksquare$

### Result R7 — Restricted Signature Independence (Repairing Correction 6) [**PROVED WITHIN $\mathcal{S}$**]
Within the fixed 4-component signature $\mathcal{S} = \{\#, A, \rightharpoonup, \rho\}$ on finite structures, each component is **model-theoretically undefinable** from the remaining three (proved by `CM12a`–`CM12d` in Section D). This establishes **independence within $\mathcal{S}$**, NOT universal foundational minimality across all conceivable mathematical structures.

---

## D. Finite Countermodel Ledger

| ID | Target Claim Refuted | Supplied Structure | Explicit Finite Data | Proved Contradiction | Scope of Refutation |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **CM1** | $\neg\#$ is always transitive for symmetric irreflexive `#` | Set $E$, binary `#` | $E=\{a,b,c\}$, $\#=\{(a,c),(c,a)\}$ | $a\approx b \land b\approx c \land a\#c$ | Refutes universal transitivity without `K4`. |
| **CM2** | $\operatorname{Trans}(\neg\#) \vdash_{\text{IPC}} \operatorname{Cotrans}(\#)$ | 3-world Kripke model $(W,\le,E,\#)$ | $w_0 < w_1, w_2$; $\#(w_0)=\{(x,z)\}$, $\#(w_1)$ adds $(x,y)$, $\#(w_2)$ adds $(y,z)$ (sym.) | $w_0 \Vdash \operatorname{Trans}(\neg\#) \land x\#z$, $w_0 \not\Vdash x\#y \lor y\#z$ | Refutes intuitionistic converse of D1a without `K4b`. |
| **CM3** | Cotransitive-apartness equivalence $\approx$ is identity / preserves future predicates | Set $E$, cotransitive `#`, new predicate $P$ | $E=\{a,b,c\}$, $\#=\{(a,c),(b,c)\}$ (sym.), $P(a)=0, P(b)=1$ | $a\approx b$ holds, yet $P(a) \neq P(b)$ | Refutes equating $\approx$ with identity or universal substitutability. |
| **CM4** | Unresolved correspondence always obstructs a demand (Example A1 vs. A2) | Disjoint $(X_1,\#_1),(X_2,\#_2)$, $\Phi=\{\phi_1,\phi_2\}$ | $X_1=\{a_0,a_1\}, X_2=\{b_0,b_1\}$; $d(\phi)=|\text{graph}(\phi)|=2$; $d'(\phi)=[\phi(a_0)=b_0]$ | $|\Phi|=2$ yet $|V_d|=1$ (determined!), while $|V_{d'}|=2$ (obstructed!) | Proves obstruction is demand-relative (`A ⇏ U`). |
| **CM5** | Existence of presentations implies existence of a bridge (Example A3) | Disjoint $(X_1,\#_1),(X_2,\#_2)$ | $X_1=\{a_0,a_1\}$ with $a_0\#_1 a_1$; $X_2=\{b_0,b_1\}$ with $\#_2=\emptyset$ | No bijection preserves `#`: $\Phi = \emptyset$ | Proves $\neg E$ is possible even on equal-size finite presentations. |
| **CM6** | Unique structure-preserving bridge guarantees adequacy (Example A4) | Marked $(X_k, M_k, v_k)$, adequacy $|v_1(x)-v_2(\phi(x))|\le 1$ | $M_1(a_0)=M_2(b_0)=1, M_1(a_1)=M_2(b_1)=0$; $v_1(a_0)=10, v_2(b_0)=25$ | Unique $\phi^*$ maps $a_0 \mapsto b_0$, failing $|10-25|=15 > 1$ | Proves $E \land U \not\implies A$ (existence + uniqueness $\neq$ adequacy). |
| **CM7** | Mathematical consistency of a bridge implies empirical warrant (Investigation C) | Disjoint $\{a_0,a_1\}, \{b_0,b_1\}$ with hidden physical coupling | Physical reality $\phi_{\text{true}} = \phi_2$ ($a_0 \mapsto b_1$); biased constraint excludes $\phi_2$, leaving $\phi_1$ uniquely consistent | Consistency selects $\phi_1$, contradicting physical outcome on $d'(\phi)=[\phi(a_0)=b_0]$ | Refutes reducing empirical warrant to consistency or convention. |
| **CM8** | Checking $y \in \bigcap_{\phi\in\hat{\Phi}} A_d(\phi)$ certifies $y \in W_d$ without completeness | Finite $\Phi$, strict subset $\hat{\Phi} \subsetneq \Phi$ | $\Phi=\{0,1\}, \hat{\Phi}=\{0\}$, $A_d(0)=\{y\}, A_d(1)=\{\bar{y}\}$ | $y \in A_d(0)$ passes on $\hat{\Phi}$, yet $y \notin A_d(1)$, so $W_d = \emptyset$ | Refutes incomplete enumeration as universal soundness. |
| **CM9** | A new report resolves ambiguity without an association warrant (Example D.1) | Two sensors $\{s_0,s_1\}$, $\Phi_0=\{(0,1),(1,0)\}$, $d=s_0$ | Anonymous report `r_new = 0`; $\mathcal{A}=\{\alpha_0(\text{from } s_0), \alpha_1(\text{from } s_1)\}$ | $((0,1),\alpha_0) \Rightarrow d=0$ and $((1,0),\alpha_1) \Rightarrow d=1$; only smuggled $\alpha_0$ picks `0` | Proves apparent resolution can be an artifact of an unwarranted association. |
| **CM10** | Ambiguous association always blocks resolution (Example D.2) + Closed-world fragility | $\Phi_0=\{(0,0),(1,1)\}$, $d=s_0$, anonymous `r_new = 0` | With $\mathcal{A}=\{\alpha_0,\alpha_1\}$: both compatible pairs give $d=0$. Adding unlisted $\alpha_{\text{ext}}$: $((1,1),\alpha_{\text{ext}})$ gives $d=1$ | Positive: ambiguous $\alpha$ can yield unique $d=0$. Negative: removing source closure breaks it! | Proves association ambiguity is demand-relative AND depends on closure `K12`. |
| **CM11** | Complete anonymous history retention suffices for all cross-step demands (Investigation F2) | Two unlabeled sensors over 2 steps; $d_{\text{chg}}$ | World 1: $A:0\to 0, B:1\to 1$; World 2: $A:0\to 1, B:1\to 0$. Both emit `({0,1}, {0,1})` | Identical full visible records, opposite answers $d_{\text{chg}} = 0$ vs. $1$ | Proves full information retention $\not\Rightarrow$ persistent source identity. |
| **CM12** | One component of $\mathcal{S}=\{\#,A,\rightharpoonup,\rho\}$ is definable from the other three | Four 2-element finite models | (a) Swap $0\leftrightarrow 1$ fixes $\#, \rho$, flips $A=\{1\}$; (b) Reverse $0\to 1$ fixes $\#$, flips $\rightharpoonup$; (c) Empty $\#=\emptyset$ vs $0\# 1$ with trivial $A,\rightharpoonup,\rho$; (d) Two distinct non-injective $\rho_1 \neq \rho_2$ on identical $(I,\#)$ | Automorphism/expansion witnesses prove mutual undefinability inside $\mathcal{S}$ | Restricted strictly to first-order definability within $\mathcal{S}$ (Correction 6). |

---

## E. Reusable Constructions

| Construction | Required Inputs | Required Premises | Output | Preservation Guarantees | Failure Conditions | Acquisition Procedure Established? |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **E1. Residual State Quotient (`H / ≡_D`)** | History space $H$, continuations $C$, single-valued $\mathcal{D}$ | Supplied $(H, C, \cdot, \mathcal{D}, \text{eval})$; single-valuedness (`R2`) | Minimal state partition $H/{\equiv_{\mathcal{D}}}$ | Exact preservation of all $d(hc)$ for $d \in \mathcal{D}, c \in C$ | Fails under new demand $d' \notin \mathcal{D}$; fails to yield equivalence on set-valued $A_d$ | **No** (existence theorem only; active probing needed to acquire classes). |
| **E2. Correspondence-Free Invariance Filter (`V_d` / `W_d`)** | Specification $\Pi$ of $\Phi$, demand $d$ or $A_d$, common $Y$ (`K11`) | Non-emptiness witness $\phi_0 \in \Phi$ + closure/intensional proof (`K12`, `R4`) | Common answer $y \in W_d$ or obstruction witness $(\phi_1, \phi_2)$ | Guaranteed valid across every $\phi \in \Phi$ without selecting $\phi$ | Vacuous if $\Phi=\emptyset$; unsound if $\hat{\Phi} \subsetneq \Phi$; ill-typed without `K11` | **Partial** (finite enumeration if $\Phi$ small & computable; intensional proof otherwise). |
| **E3. Joint State-Association Product (`Ψ ⊆ Φ₀ × A`)** | Prior worlds $\Phi_0$, candidate associations $\mathcal{A}$, new report $r_{\text{new}}$ | Closed association family $\mathcal{A}$ (`K12`) | Filtered compatible pairs $\Psi$, induced answer set $V_d(\Psi)$ | Prevents silent smuggled-association errors (`CM9`); detects irrelevant association (`CM10`) | Breaks if an unlisted external source $\alpha_{\text{ext}} \notin \mathcal{A}$ generated $r_{\text{new}}$ | **Yes on finite supplied $(\Phi_0, \mathcal{A})$** (filter check); **No** for discovering $\mathcal{A}$ itself. |
| **E4. $n$-Arity Obstruction Witness (`A_i = Y_n \ {i}`)** | Integer $n \ge 2$ | Finite cardinality in $\mathcal{L}$ (`R5`) | Exact minimal family refuting $(n-1)$-ary completeness | Sharp minimum universe size $|Y| = n$ | N/A (constructive refutation template) | **Yes** (explicit closed-form construction). |
| **E5. Intensional Polarity Split (`Φ_∀` vs. `Φ_∃`)** | Alternative set + role tag (`epistemic` vs. `constructive`) | Declared criterion `K7` | Intersection rule $\bigcap_{\Phi_\forall}$ vs. existential witness rule $\bigcup_{\Phi_\exists}$ | Prevents confusing safety under unknown truth with finding one valid proof | Breaks if an actor misclassifies an unknown empirical parameter as a free choice | **No** (classification is supplied by the domain semantics). |

---

## F. Antibodies (Invalid Inference Patterns Exposed)

| ID | Invalid Inference | Why It Fails | Smallest Counterexample | Conditions for Valid Corrected Inference |
| :--- | :--- | :--- | :--- | :--- |
| **AB1** | $x \approx y \implies x = y$ (or $P(x) = P(y)$ for new $P$) | Indistinguishability under `#` does not preserve unmeasured predicates. | `CM3` (3 elements, $P(a)=0 \neq 1=P(b)$) | Holds only for predicates explicitly proved to respect `#` (extensionality/congruence wrt `#`). |
| **AB2** | $\operatorname{Trans}(\neg\#) \implies \operatorname{Cotrans}(\#)$ constructively | Transitivity of negation gives only $\neg\neg(x\#y \lor y\#z)$, not a witness selecting a disjunct. | `CM2` (3-world Kripke model) | Valid classically (`K4b`) or when `#` is decidable. |
| **AB3** | $|\Phi| \ge 2 \implies$ demand is obstructed | Different admissible correspondences can still agree on demand $d$. | `CM4` (2-element $A, B$, $d(\phi)=2$) | Obstruction holds iff $|V_d| \ge 2$ (single-valued) or $W_d = \emptyset$ (set-valued). |
| **AB4** | $W_d = \bigcap_{\phi \in \Phi} A_d(\phi) \neq \emptyset$ implies a valid answer exists (forgetting $\Phi \neq \emptyset$) | Empty intersection over $\Phi = \emptyset$ vacuously equals the entire codomain $Y$. | `CM5` ($\Phi = \emptyset \implies \bigcap_{\emptyset} A_d = Y$) | Must explicitly verify $\Phi \neq \emptyset$ via a concrete witness $\phi_0 \in \Phi$! |
| **AB5** | Every pair of constraints is compatible $\implies$ full system is consistent | Higher-arity obstructions can have complete pairwise compatibility graphs. | `R5a` at $n = 3$ ($\{1,2\},\{0,2\},\{0,1\}$) | Valid only under bounded-arity structure (`R5c`: $|A_i|\le 1$, 1D intervals, $\mathbb{R}^d$ convex sets at $k=d+1$, or acyclic covers). |
| **AB6** | New report $r_{\text{new}}$ eliminates an alternative without an association warrant | Anonymous reports can match different worlds via different source associations. | `CM9` ($\Phi_0=\{(0,1),(1,0)\}$, anonymous `"0"`) | Valid only over the explicit product $\Psi \subseteq \Phi_0 \times \mathcal{A}$ with justified closure of $\mathcal{A}$. |
| **AB7** | Conflating epistemic alternatives $\Phi_{\forall}$ with constructive choices $\Phi_{\exists}$ | Hidden reality requires $\forall \phi$ safety ($\bigcap$); choosing a proof/strategy requires $\exists \psi$ ($\bigcup$). | Case 2 (proof) vs. Case 3 (experiments) in §G | Separate $\Phi_{\forall}$ and $\Phi_{\exists}$ explicitly; evaluate $\exists \psi \in \Phi_{\exists}\ \forall \phi \in \Phi_{\forall},\ \text{ok}(\psi, \phi)$. |
| **AB8** | Consistency or adequacy of a convention $\implies$ empirical truth about the underlying case | A convention can be 100% consistent with passive reports yet fail an empirical intervention. | `CM7` (biased constraint selects $\phi_1 \neq \phi_{\text{true}}$) | Empirical warrant requires a symmetry-breaking observation or reproducible intervention capable of falsifying the bridge. |
| **AB9** | Information retention required $\implies$ persistent object identity required | Symmetric/commutative demands depend only on accumulated values/multisets, not source IDs. | `F1` (anonymous coin-flip sum) vs. `CM11` | Persistent source ID is required only when the demand breaks cross-step permutation symmetry across loci. |

---

## G. Cross-Domain Findings (Investigation G)

Testing `R2`–`R6` across the three deliberately disparate cases yields the following sharply bounded results:

1. **Case 1 — Recipe Adaptation (Epistemic $\Phi_{\forall}$ + Physical Adequacy):**
   - *When substitution is justified without unique reconstruction:* If two incomplete recipe readings $\Phi_{\forall} = \{\phi_{\text{butter}}, \phi_{\text{oil}}\}$ remain compatible, a substitution $y$ (e.g., caster sugar for granulated sugar) is mathematically licensed across $\Phi_{\forall}$ iff $y \in W_d = A_d(\phi_{\text{butter}}) \cap A_d(\phi_{\text{oil}})$ (with $\Phi_{\forall} \neq \emptyset$). By contrast, replacing butter with liquid oil fails $W_d$ if $\Phi_{\forall}$ includes laminated pastry.
   - *Mathematical compatibility vs. culinary adequacy:* Compatibility with the written text (`y ∈ W_d`) does **not** guarantee actual culinary adequacy — unrecorded physical variables (ambient humidity, protein denaturation, taste) lie outside the text's constraint model (`AB8`, `K12`).

2. **Case 2 — Mathematical Proof (Constructive $\Phi_{\exists}$ vs. Historical $\Phi_{\forall}$):**
   - *Establishing the target without reconstructing author intent:* Here two genuinely different demands appear! For the **validity demand** ("is target proposition $T$ true?"), candidate intermediate lemmas form a *constructive* space $\Phi_{\exists}$: exhibiting **one** kernel-checked proof suffices ($\exists \psi \in \Phi_{\exists}$), even if it uses a lemma the original author never intended (e.g., direct case analysis instead of a left-identity lemma). For the **historical reconstruction demand** ("which lemma did the author intend?"), alternatives form an *epistemic* space $\Phi_{\forall}$ requiring textual/contextual evidence to narrow $\Phi_{\forall}$.
   - *Proof validity vs. historical reconstruction:* Neither implies the other — a historically faithful reconstruction of a flawed draft is invalid, while a valid modern proof may be historically false.

3. **Case 3 — Experimental Reports (Alignment-Invariant vs. Symmetry-Breaking Demands):**
   - *When a conclusion is invariant across alignments:* Given two unlabeled channel reports with admissible alignments $\Phi_{\forall} = \{\phi_1, \phi_2\}$, any permutation-invariant quantity (total flux $E_1 + E_2$, or separation magnitude $|E_1 - E_2|$) satisfies $|V_d| = 1$ and requires **no** calibration bridge.
   - *When calibration/intervention is necessary:* Any channel-specific comparison ("did channel $c_1$ drift upward between Lab 1 and Lab 2?", mirroring `CM11`) satisfies $|V_d| = 2$, strictly requiring a symmetry-breaking calibration signal or reproducible intervention bound to the two apparatuses.

#### What Genuinely Survives All Three Domains (Zero Ontological Inflation)
Only **two structural distinctions** survived all three cases without distortion:
1. **Demand-relative invariance vs. obstruction:** In every domain, an unresolved ambiguity blocks progress *if and only if* admissible alternatives disagree on the specific active demand (`R3`, `R4`).
2. **Quantifier polarity (`Φ_∀` vs. `Φ_∃`) & model-boundary vulnerability (`K12`):** In every domain, conclusions depend critically on whether alternatives are hidden conditions to survive universally or choices to pick existentially — and on whether the stated set of alternatives $\Phi$ actually captures all relevant possibilities (missing culinary physics, missing proof assumptions, unlisted experimental noise channels).

The three domains remain **structurally non-equivalent**: their verification mechanisms (edible physical outcome vs. formal kernel check vs. empirical calibration), error tolerances, and consumption/reusability laws do not collapse into a common ontology.

---

## H. Earliest Unresolved Boundary

This investigation uncovered an unresolved boundary **strictly earlier** than Investigation 000's case-binding boundary:

- In Investigation 000, the stall appeared to be *"how do we select or bind a single bridge inside $\Phi$?"*
- Investigations A–D and the Adversarial Review proved that selecting a bridge is **not always necessary** — one can answer directly via invariance ($|V_d| = 1$ or $W_d \neq \emptyset$) whenever all admissible alternatives in $\Phi$ (and associations in $\mathcal{A}$) agree!
- **HOWEVER**, every single positive invariance judgment (`R4`, `D.2`, and all three cross-domain tests) and every obstruction judgment (`W_d = \emptyset`) **breaks immediately if the boundary of $\Phi$ (or $\mathcal{A}$) itself is unjustified**:
  - Omitting one genuine alternative $\phi^* \notin \hat{\Phi}$ (or one unlisted sensor $\alpha_{\text{ext}} \notin \mathcal{A}$, `CM8`, `CM10`) produces a **silent false invariance**!
  - Conversely, admitting every logically conceivable alternative with no restriction makes $|V_d| > 1$ and $W_d = \emptyset$ for almost every empirical or practical demand, collapsing inquiry into **trivial paralysis**!

Thus, **before** selecting a correspondence or evaluating invariance across $\Phi$, the earliest unjustified commitment is **`K12`: the delimitation and revision of the space of admissible alternatives $\Phi$ itself** — how an investigation earns a bounded, non-vacuous, revisable scope $\Phi$ without either dogmatically assuming closed-world completeness or surrendering to unbounded skepticism.

---

## I. Next Investigation

**Because both demand-relative invariance ($W_d \neq \emptyset$) and demand-relative obstruction ($W_d = \emptyset$) depend decisively on which alternatives are included in $\Phi$, what mathematical and evidentiary conditions legitimately warrant delimiting, certifying, or revising a collection of admissible alternatives $\Phi$ — without either assuming closed-world completeness or collapsing into trivial underdetermination?**

---

## Response and Next Prompt

# Foundational Investigation 002 — Review and Prompt 003

## 1. Overall assessment

Gemini has made substantive progress. It accepted the previous corrections, withdrew several unjustified foundational claims, and identified a deeper problem than correspondence itself:

**What warrants the boundary of an investigation?**

The progression so far is significant:

| Investigation | Initial problem | Deeper problem exposed |
|---|---|---|
| 000 | What is the smallest defensible foundational commitment? | How are separate presentations legitimately associated? |
| 002 | What warrants correspondence between presentations? | When is correspondence actually necessary? |
| 002, adversarial review | Can a demand be answered without resolving correspondence? | What warrants the collection of alternatives over which invariance is asserted? |
| 003 | What warrants the boundary of admissible alternatives? | To be investigated. |

Gemini's identification of K12 as an earlier unresolved boundary is justified as a research direction. However, its formulation contains an important mathematical error that should become the starting point of the next investigation.

It treats positive adequacy and negative obstruction as though they were equally vulnerable to incomplete knowledge.

**They are not.**

This asymmetry may be one of the most valuable results to emerge from our investigation so far.

---

# 2. Mathematical review

## 2.1 Result R1 — Constructive apartness

**Verdict: ACCEPTED.**

The three-world Kripke countermodel is valid.

Gemini supplies:

\[
w_0<w_1,\qquad w_0<w_2,
\]

with the following monotone relations, suppressing symmetric counterparts:

\[
\#_{w_0}=\{(x,z)\},
\]

\[
\#_{w_1}=\{(x,z),(x,y)\},
\]

\[
\#_{w_2}=\{(x,z),(y,z)\}.
\]

At the root, neither \(x\#y\) nor \(y\#z\) is forced, despite \(x\#z\) being forced.

Meanwhile, the negated relation is transitive at every world.

This correctly establishes:

\[
\operatorname{Trans}(\neg\#)
\not\vdash_{\mathrm{IPC}}
\operatorname{Cotrans}(\#).
\]

The restricted classical converse is also correct. 

### Remaining correction

Gemini defines identity as full indiscernibility across all predicates in the investigative language.

That characterization requires further assumptions about the expressive power of the language.

Two distinct elements can satisfy exactly the same available parameter-free predicates.

For example, in a two-element structure with no distinguishing predicates, exchanging the elements is an automorphism. Neither element is individually definable without additional parameters.

Therefore:

\[
\text{Indiscernibility in }\mathcal L
\not\Rightarrow
\text{Identity}
\]

in general.

We should retain identity as unresolved rather than quietly redefining it through observational equivalence.

---

## 2.2 Result R2 — Residual state quotient

**Verdict: ACCEPTED AS A STATIC REPRESENTATION THEOREM.**

**NOT ACCEPTED AS A GENERAL SEQUENTIAL REALIZATION THEOREM.**

Gemini establishes:

\[
h\equiv_{\mathcal D}h'
\iff
\forall d\in\mathcal D,\ \forall c\in C,
\quad d(hc)=d(h'c).
\]

The quotient:

\[
Q=H/{\equiv_{\mathcal D}}
\]

is sufficient for the supplied evaluator:

\[
F(d,[h],c)=d(hc).
\]

This is correct under the supplied assumptions. 

However, a sequential system requires more than an adequate static representation. It requires a well-defined update operation.

For an update:

\[
U([h],a)=[ha]
\]

to exist, we require:

\[
h\equiv_{\mathcal D}h'
\Longrightarrow
ha\equiv_{\mathcal D}h'a.
\]

Gemini has not established this property for arbitrary supplied continuation collections.

### Exact counterexample

Let:

\[
H=\{0,1\}^{*},
\qquad
C=\{\epsilon\}.
\]

Define:

\[
d(h)=
\begin{cases}
1 & h=01,\\
0 & \text{otherwise}.
\end{cases}
\]

Then:

\[
d(\epsilon)=d(0)=0,
\]

so:

\[
\epsilon\equiv_d 0.
\]

Append the same symbol \(1\):

\[
d(\epsilon1)=d(1)=0,
\]

but:

\[
d(01)=1.
\]

Therefore:

\[
\epsilon1\not\equiv_d 01.
\]

The quotient is adequate for the original static demand but does not support a well-defined sequential update.

### Consequence

We must distinguish at least three notions:

| Structure | Requirement |
|---|---|
| Static adequacy | Preserves currently specified answers. |
| Operational adequacy | Supports the permitted operations. |
| Continuation adequacy | Preserves answers after permitted future operations. |

This distinction is particularly important for our eventual intermediate representation.

A minimal representation of the current problem is not necessarily a sufficient representation of the continuing investigation.

---

## 2.3 Result R3 — Correspondence independence

**Verdict: REQUIRES REPAIR.**

Gemini defines four properties:

- Existence.
- Uniqueness.
- Adequacy.
- Operational availability.

It claims that only uniqueness implies existence and operational availability implies adequacy. 

The difficulty is that adequacy is defined ambiguously as existence of an adequate *answer or correspondence*.

These are different propositions.

Define:

\[
E:\Phi\neq\varnothing,
\]

\[
U:|\Phi|=1,
\]

\[
B:\exists\phi\in\Phi,\ Q(\phi),
\]

and:

\[
R:\exists y\in Y,\ \forall\phi\in\Phi,\ y\in A(\phi).
\]

Here \(B\) is existence of an adequate bridge, whereas \(R\) is existence of a robust answer.

Immediately:

\[
B\Rightarrow E.
\]

But \(R\) can hold vacuously when \(\Phi=\varnothing\), unless non-emptiness is separately required.

Gemini also references an access-limited parity-bridge example in its proof of operational unavailability, but the cited countermodel ledger does not actually contain that construction.

**Required repair:** define the propositions independently, specify an actor and its admitted operations, and provide an explicit countermodel for every claimed non-implication.

---

## 2.4 Result R4 — Answering without reconstruction

**Verdict: ACCEPTED WITH A MAJOR EXTENSION REQUIRED.**

Gemini correctly distinguishes extensional enumeration from intensional certification:

\[
\exists\phi_0,\ \Pi(\phi_0)
\]

together with:

\[
\forall\phi,\quad
\Pi(\phi)\Rightarrow y\in A_d(\phi).
\]

This establishes a common acceptable answer without enumerating all admissible correspondences. 

But it does not establish that \(\Pi\) adequately describes the investigated phenomenon.

We now have three different problems:

| Problem | Question |
|---|---|
| Internal validity | Does the conclusion follow from \(\Pi\)? |
| Specification adequacy | Does \(\Pi\) include the alternatives relevant to the demand? |
| Operational verification | Can the available actor establish the preceding claims? |

The second problem is not solved by proving the first more rigorously.

A formally correct proof about an inadequate specification remains a formally correct proof about an inadequate specification.

---

## 2.5 Result R5 — Arbitrarily high-arity obstruction

**Verdict: ACCEPTED, WITH ONE UNSUPPORTED COMPLEXITY CLAIM REMOVED.**

Gemini's construction is exact:

\[
Y_n=\{0,\ldots,n-1\},
\]

\[
A_i=Y_n\setminus\{i\}.
\]

For every proper subfamily \(S\):

\[
\bigcap_{i\in S}A_i\neq\varnothing,
\]

but:

\[
\bigcap_{i=0}^{n-1}A_i=\varnothing.
\]

The lower bound:

\[
|Y|\geq n
\]

for such a minimally inconsistent family is also correct. 

This gives us an exact obstruction tower.

| Number of constraints | Smallest possible answer universe | Obstruction invisible to |
|---:|---:|---|
| 2 | 2 | Individual checks |
| 3 | 3 | Pairwise checks |
| 4 | 4 | Triple checks |
| \(n\) | \(n\) | Every proper-subfamily check |

However, Gemini's claim that reducing higher-arity constraints to binary constraints requires:

\[
\Omega(2^n)
\]

auxiliary composite states is unsupported. 

A chain of auxiliary variables representing successive conjunctions can use only \(O(n)\) auxiliary variables. With bounded-domain tuple variables, one can also encode Boolean gate constraints using binary relations.

This does not prove that every higher-arity problem admits a cheap binary encoding. It proves that the asserted universal exponential lower bound cannot stand without specifying the encoding model and cost measure.

### Important distinction

The arity of an obstruction is not necessarily the arity of the language used to represent it.

A binary language may represent a higher-arity obstruction by introducing additional structure. The cost and commitments of that structure must be accounted for.

---

## 2.6 Result R6 — Retention and persistent identity

**Verdict: ACCEPTED AS SEPARATION EXAMPLES; REJECTED AS AN EXHAUSTIVE HIERARCHY.**

Gemini separates idempotent demands, multiset demands and trajectory demands. 

This is useful, but its exact memory requirements depend on the observation interface.

For example, the sum of \(m\) binary arrivals has \(m+1\) possible terminal values. Under an interface requiring those values to be represented internally, the lower bound is:

\[
\left\lceil\log_2(m+1)\right\rceil.
\]

However, this is not a universal memory bound for every interface computing the sum. External output streams, supplied accumulators, rereading and other permitted operations can change the bound.

Likewise, persistent source identifiers are not necessarily required to resolve a trajectory demand. A sufficient relational invariant or direct change report may establish the demand without identifying individual trajectories.

The correct conclusion is:

**A trajectory-sensitive demand requires access to enough cross-occurrence information to distinguish the relevant alternatives.**

Persistent identity is one possible implementation of that requirement.

---

## 2.7 Result R7 — Signature independence

**Verdict: PLAUSIBLE AND REPAIRABLE.**

Gemini has appropriately withdrawn its universal minimality claim and replaced it with restricted model-theoretic independence.

That is the right approach.

However, the signature:

\[
\mathcal S=\{\#,A,\rightharpoonup,\rho\}
\]

requires explicit sorts, typing and admissibility axioms.

For instance, the claim that two distinct non-injective maps establish independence of \(\rho\) requires that both maps be valid expansions of exactly the same reduct.

The proposed countermodels are sketches rather than completely specified structures. 

We should request four fully typed expansion countermodels before accepting R7 as proved.

---

# 3. The most important correction — Adequacy and obstruction are asymmetric

Gemini writes that every positive invariance judgment and every obstruction judgment breaks if the boundary of \(\Phi\) is unjustified. Pasted text(20261228-073500).txt

That statement is too strong.

Let:

\[
S\subseteq T
\]

be two collections of admissible alternatives.

Define:

\[
W(S)=\bigcap_{\phi\in S}A(\phi).
\]

Then necessarily:

\[
\boxed{S\subseteq T\Longrightarrow W(T)\subseteq W(S).}
\]

### Proof

Suppose:

\[
y\in W(T).
\]

Then:

\[
\forall\phi\in T,\quad y\in A(\phi).
\]

Since \(S\subseteq T\):

\[
\forall\phi\in S,\quad y\in A(\phi).
\]

Therefore:

\[
y\in W(S).
\]

Hence:

\[
W(T)\subseteq W(S).
\qquad\square
\]

Two different consequences follow.

### Positive adequacy is downward-monotone

If:

\[
W(T)\neq\varnothing,
\]

then:

\[
W(S)\neq\varnothing.
\]

But establishing adequacy on a smaller collection does not establish adequacy on a larger collection.

### Negative obstruction is upward-monotone

If:

\[
W(S)=\varnothing,
\]

then:

\[
W(T)=\varnothing.
\]

**An obstruction established on a genuine subfamily cannot be removed merely by adding further alternatives.**

This is a critical correction.

Incomplete enumeration can invalidate a positive adequacy claim. It cannot invalidate an existing negative obstruction certificate merely by revealing additional alternatives.

Of course, if the original alternatives were incorrectly admitted, or their acceptable-answer sets were incorrect, the certificate may fail. That is a different operation: revision or retraction rather than expansion.

## 3.1 Exact example

Let:

\[
A_1=\{0\},
\qquad
A_2=\{1\}.
\]

Then:

\[
A_1\cap A_2=\varnothing.
\]

We do not need to know whether there are two alternatives, ten alternatives or infinitely many alternatives.

Provided these two alternatives are genuinely admissible, the robust common-answer obstruction is already established.

For every additional family \(\mathcal B\):

\[
A_1\cap A_2\cap
\bigcap_{B\in\mathcal B}B
=\varnothing.
\]

This suggests that the investigation may not require a complete universe of alternatives to establish meaningful negative results.

---

# 4. A potentially stronger construction — Lower and upper warrants

Rather than requiring an exactly known alternative collection \(\Phi\), consider two supplied approximations:

\[
L\subseteq\Phi\subseteq U.
\]

Here:

- \(L\) contains alternatives whose admissibility has been established.
- \(U\) contains all alternatives not excluded by a justified upper-bound specification.
- \(\Phi\) is the target collection, which need not be known extensionally.

By the previous theorem:

\[
\boxed{
W(U)\subseteq W(\Phi)\subseteq W(L).
}
\]

This gives us two distinct certification routes.

| Available certificate | Legitimate conclusion |
|---|---|
| \(W(L)=\varnothing\) | Obstruction established. |
| \(y\in W(U)\) | \(y\) is a common acceptable answer, conditional on target non-emptiness. |
| \(W(L)\neq\varnothing\) | No obstruction established by \(L\); adequacy remains unresolved. |
| \(W(U)=\varnothing\) | No answer certified by \(U\); actual obstruction remains unresolved. |

This is not yet a complete theory of investigation. We still require justification for the inclusions:

\[
L\subseteq\Phi
\quad\text{and}\quad
\Phi\subseteq U.
\]

Nevertheless, the construction separates the resources needed to certify adequacy from those needed to certify obstruction.

It also offers a way to proceed without demanding complete knowledge of every admissible alternative.

**Status: PROVED as an inclusion theorem; OPEN as a general account of evidentiary warrant.**

---

# 5. Another major issue — Quantifier order

Gemini correctly separates epistemic alternatives from constructive choices, but it does not go far enough.

Consider:

\[
\exists a\ \forall w,\quad \operatorname{ok}(a,w)
\]

and:

\[
\forall w\ \exists a,\quad \operatorname{ok}(a,w).
\]

These are not equivalent.

Take:

\[
W=A=\{0,1\},
\]

with:

\[
\operatorname{ok}(a,w)\iff a=w.
\]

Then:

\[
\forall w\ \exists a,\quad a=w
\]

is true.

But:

\[
\exists a\ \forall w,\quad a=w
\]

is false.

Now introduce an observation:

\[
r:W\to R.
\]

An observation-dependent choice becomes:

\[
\exists f:R\to A,\ \forall w,
\quad \operatorname{ok}(f(r(w)),w).
\]

Whether such a choice exists depends on what the observation preserves.

For the example above:

- A constant observation cannot support a successful choice.
- An observation separating the two alternatives can.

This connects correspondence, representation, obstruction, information acquisition and computation within one exact finite construction.

But it still presupposes alternatives, actions, observations and a criterion.

We must not confuse the resulting mathematical construction with a derivation of those primitives.

---

# 6. Updated cumulative ledger

| ID | Result | Status |
|---|---|---|
| F001 | Equivalence does not establish identity. | **PROVED** |
| F002 | Local indistinguishability need not compose. | **PROVED** |
| F003 | Retention requirements are demand- and interface-relative. | **PROVED — RESTRICTED** |
| F004 | Correspondence ambiguity can coexist with a determined answer. | **PROVED** |
| F005 | Pairwise compatibility does not establish joint adequacy. | **PROVED** |
| F006 | A least adequate representation need not exist. | **PROVED** |
| F007 | Arbitrarily high-arity minimal obstructions exist. | **PROVED** |
| F008 | Obstruction is fundamentally demand-relative. | **CONJECTURED — GENERAL FORM** |
| F009 | Case-binding requirements can be demand-relative. | **PROVED — FINITE MODELS** |
| F010 | New demands can invalidate previously adequate equivalences. | **PROVED** |
| F011 | Cotransitivity cannot constructively be recovered from transitive negated apartness alone. | **PROVED** |
| F012 | Static adequacy does not imply operational adequacy. | **PROVED** |
| F013 | Minimal \(n\)-ary intersection obstructions require at least \(n\) answer values. | **PROVED** |
| F014 | Positive adequacy and negative obstruction have opposite monotonicity. | **PROVED** |
| F015 | A genuine subfamily can certify obstruction without exhaustive enumeration. | **PROVED** |
| F016 | Lower and upper alternative bounds support different certification rules. | **PROVED** |
| F017 | Quantifier order changes operational solvability. | **PROVED** |
| F018 | Complete anonymous records need not preserve trajectory-sensitive distinctions. | **PROVED** |
| F019 | The scope of admissible alternatives can itself be established without an unjustified ambient universe. | **OPEN** |

---

# 7. Prompt 003

The next prompt should pursue Gemini's proposed boundary question, but with the asymmetry between adequacy and obstruction at its center.

# FOUNDATIONAL INVESTIGATION 003

## The boundary of investigation: partial warrant, obstruction, and revision

### SYSTEM INSTRUCTIONS

You are an independent mathematical interlocutor participating in a sustained foundational investigation into mathematics, representation, computation and knowledge.

Your responsibility is to discover and expose mathematical structure, not to defend previous conclusions or agree with the investigator.

Treat every previous claim as revisable.

Do not assume a unique foundation exists.

Do not assume that all investigated phenomena share a common ontology.

Distinguish the structure of the investigative language from structure established within the investigated phenomenon.

Use the following evidentiary classifications:

- SUPPLIED
- ASSUMED
- DEFINED
- DERIVED
- PROVED
- CHECKED
- CONJECTURED
- OPEN
- WITHDRAWN

Every mathematical theorem must expose its premises.

Every impossibility claim must identify its scope.

Every minimality claim must identify its comparison relation.

Every resource lower bound must identify its computational and observational model.

Every empirical interpretation must distinguish internal mathematical consistency from external warrant.

A definition is not an existence theorem.

An existence theorem is not an acquisition procedure.

An acquisition procedure is not evidence that its required resources are available.

A representation of alternatives is not evidence that those alternatives are admissible.

A complete enumeration of a supplied model is not evidence that the model is complete relative to a phenomenon.

Do not introduce a common carrier, global state, persistent identity, privileged observer, exhaustive alternative universe or universal comparison language without accounting for that commitment.

Do not produce a literature survey.

Do not produce an implementation architecture.

Prefer small exact finite constructions and explicit countermodels.

Do not manufacture closure.

---

# PART I — REVIEW OF YOUR PREVIOUS RESPONSE

Your previous investigation established several useful mathematical results.

The following are provisionally accepted:

1. The Kripke countermodel separating transitivity of negated apartness from constructive cotransitivity.
2. The residual quotient theorem for a supplied static evaluator.
3. Demand-relative invariance under unresolved correspondence.
4. Arbitrarily high-arity minimal intersection obstructions.
5. The sharp answer-universe lower bound for those obstructions.
6. Finite separation examples distinguishing retention from persistent source identity.

However, the following corrections are required.

## Correction 1 — Identity remains unresolved

Indiscernibility across the available predicates of a language does not necessarily establish identity.

A language may be unable to distinguish two distinct elements.

Distinguish:

- Equality in the investigative model.
- Identity attributed to the phenomenon.
- Indiscernibility under a specified language.
- Equivalence under a specified demand.
- Absence of a separating witness.

Do not identify these without additional premises.

## Correction 2 — Static adequacy does not establish operational adequacy

Your residual quotient theorem establishes:

\[
h\equiv_{\mathcal D}h'
\iff
\forall d\in\mathcal D,\forall c\in C,
\quad d(hc)=d(h'c).
\]

This gives an adequate static evaluator.

It does not automatically give a well-defined sequential update:

\[
U([h],a)=[ha].
\]

Consider:

\[
H=\{0,1\}^{*},
\qquad C=\{\epsilon\},
\]

and:

\[
d(h)=[h=01].
\]

Then:

\[
\epsilon\equiv_d 0,
\]

but:

\[
\epsilon1\not\equiv_d 01.
\]

Repair your theorem.

Identify sufficient conditions on histories, operations and continuation collections under which the quotient admits well-defined updates.

Distinguish the least static representation from the least operationally closed representation.

## Correction 3 — Correspondence properties require precise propositions

Your previous adequacy property conflated adequate answers and adequate correspondences.

Define separately:

\[
E:\Phi\neq\varnothing,
\]

\[
U:|\Phi|=1,
\]

\[
B:\exists\phi\in\Phi,\ Q(\phi),
\]

\[
R:\exists y\in Y,\forall\phi\in\Phi,\ y\in A(\phi).
\]

Distinguish operational availability of a bridge from operational availability of an answer.

Reconstruct the implication ledger using precise definitions.

Provide explicit finite countermodels for claimed non-implications.

Do not reference an access-limited construction without specifying it.

## Correction 4 — Unsupported exponential encoding bound

Your claim that binary encoding of higher-arity constraints requires exponentially many auxiliary composite states is unsupported.

Investigate linear-size chains of auxiliary conjunction variables and bounded-domain binary encodings of Boolean gates.

Withdraw any universal exponential lower bound unless you can specify and prove it under an explicit encoding model.

Distinguish:

- Constraint arity.
- Representation arity.
- Number of auxiliary variables.
- Auxiliary domain size.
- Description length.
- Evaluation cost.

## Correction 5 — Retention bounds depend on the interface

Your retention examples are useful, but they do not establish an exhaustive hierarchy.

Memory requirements depend on what can be reread, retained externally, streamed, recomputed or directly observed.

A trajectory-sensitive demand may be resolved by a sufficient cross-occurrence invariant without persistent source identifiers.

Replace unconditional identity requirements with exact information-separation requirements.

## Correction 6 — Signature independence

Supply fully typed finite structures establishing your restricted signature-independence claims.

For each component, exhibit two admissible expansions of the same reduct that disagree on that component.

State the axioms imposed on each component.

Do not claim independence if changing one component violates a supplied dependency between components.

## Correction 7 — Adequacy and obstruction are not symmetric

Your previous response asserted that both positive invariance and negative obstruction judgments break when the collection of alternatives is incomplete.

This is false for expansion of genuinely admissible alternatives.

Let:

\[
S\subseteq T
\]

and:

\[
W(S)=\bigcap_{\phi\in S}A(\phi).
\]

Then:

\[
W(T)\subseteq W(S).
\]

Consequently:

\[
W(T)\neq\varnothing
\Rightarrow
W(S)\neq\varnothing,
\]

whereas:

\[
W(S)=\varnothing
\Rightarrow
W(T)=\varnothing.
\]

A positive adequacy certificate on a small collection may fail when additional alternatives are admitted.

A negative obstruction certificate on a genuine subcollection remains valid under expansion.

Retraction of an incorrectly admitted alternative is a different operation from expansion.

Revision of acceptable-answer sets is also a different operation.

Investigate these operations separately.

This correction is central to the present investigation.

---

# PART II — CENTRAL FOUNDATIONAL QUESTION

Your previous investigation ended with the question of what warrants delimiting, certifying or revising the collection of admissible alternatives.

We will investigate that question without assuming that a complete collection is necessary.

The central question is:

**What can legitimately be established about an investigation when the collection of relevant alternatives is only partially warranted, and what additional commitments are required to extend, preserve or revise those conclusions?**

In particular, investigate whether positive adequacy and negative obstruction require fundamentally different kinds of warrant.

Do not assume that every investigation must begin by constructing an exhaustive space of possibilities.

---

# PART III — REQUIRED INVESTIGATIONS

## Investigation A — The asymmetry theorem

Let \(Y\) be a supplied answer space.

Let \(A(\phi)\subseteq Y\) be the acceptable answers associated with an alternative \(\phi\).

For a supplied family \(S\), define:

\[
W(S)=\bigcap_{\phi\in S}A(\phi).
\]

Prove the exact monotonicity properties of \(W\) under inclusion of alternative families.

Then investigate the corresponding behavior under:

1. Addition of alternatives.
2. Removal of alternatives.
3. Expansion of individual acceptable-answer sets.
4. Contraction of individual acceptable-answer sets.
5. Introduction of new answer values.
6. Replacement of the comparison language.

For each operation, determine which positive and negative certificates remain valid.

Construct the smallest counterexample for each invalid preservation claim.

Do not conflate monotone extension with arbitrary revision.

---

## Investigation B — Lower and upper alternative warrants

Consider the supplied relationship:

\[
L\subseteq\Phi\subseteq U.
\]

Interpret \(L\) as a collection of positively warranted alternatives and \(U\) as a warranted upper approximation.

Do not assume that either approximation is operationally available merely because it is mathematically defined.

Prove:

\[
W(U)\subseteq W(\Phi)\subseteq W(L).
\]

Investigate the following certification rules:

\[
W(L)=\varnothing
\Rightarrow
W(\Phi)=\varnothing,
\]

and:

\[
y\in W(U)
\Rightarrow
y\in W(\Phi).
\]

Account separately for non-emptiness of \(\Phi\).

Construct finite examples demonstrating:

1. A certified obstruction despite incomplete knowledge of \(\Phi\).
2. A certified answer despite incomplete knowledge of \(\Phi\).
3. A false positive caused by treating \(L\) as complete.
4. A false obstruction caused by treating \(U\) as exact.
5. A case in which neither positive nor negative certification is possible.

Determine whether the exact collection \(\Phi\) can be eliminated from the actor's representation while preserving the validity of these certificates.

Distinguish eliminating a representation of \(\Phi\) from eliminating the mathematical assumption that a target collection exists.

---

## Investigation C — Obstruction without a completed alternative universe

Investigate whether an obstruction certificate can be represented using only finitely many locally warranted constraints.

Do not initially supply a completed collection of all alternatives.

Consider a finite certificate:

\[
A_1,\ldots,A_n
\]

with:

\[
\bigcap_{i=1}^{n}A_i=\varnothing.
\]

Determine exactly what must be established about each \(A_i\) for this certificate to remain valid under future extensions.

Investigate whether the certificate requires:

- A common answer universe.
- A common comparison language.
- Persistent constraint identity.
- A completed collection of alternatives.
- A rule governing future admissibility.
- A guarantee that existing warrants cannot be revoked.

For every commitment, attempt elimination.

Distinguish:

1. A locally certified obstruction.
2. An obstruction stable under monotone extension.
3. An obstruction stable under arbitrary revision.
4. An obstruction that is merely an artifact of a supplied representation.

Construct countermodels showing why these notions differ.

Investigate whether a finite obstruction certificate can be meaningful even when no exhaustive alternative universe has been supplied.

---

## Investigation D — The boundary of warrant

Your previous response introduced K12, the delimitation of admissible alternatives.

Do not define admissibility by simply asserting that an alternative is admissible.

Investigate competing sources of warrant:

1. Explicit stipulation.
2. Derivation from supplied axioms.
3. Positive observational evidence.
4. Failure of a proposed exclusion.
5. A reproducible comparison.
6. A successful intervention.
7. A trusted specification.
8. A certified completeness argument.

For each, distinguish what can establish:

- Membership in a lower approximation.
- Membership in an upper approximation.
- Exclusion from an upper approximation.
- Non-emptiness.
- Completeness.
- Revision of a previous warrant.

In particular, distinguish:

\[
\text{Not excluded}
\]

from:

\[
\text{Positively admitted}.
\]

Distinguish:

\[
\text{Not witnessed}
\]

from:

\[
\text{Witnessed absent}.
\]

Construct finite countermodels for conflating these states.

Investigate whether warrants can themselves be represented as local records without introducing a privileged global certifier.

Do not assume that a mathematical consistency proof establishes empirical admissibility.

---

## Investigation E — Revision and loss of warrant

Suppose an investigation evolves through successive collections of records.

At each stage, some alternatives are admitted, excluded or unresolved.

Construct a minimal finite calculus distinguishing:

1. Addition of a new warranted alternative.
2. Addition of a new exclusion warrant.
3. Retraction of an admission warrant.
4. Retraction of an exclusion warrant.
5. Revision of an acceptable-answer criterion.
6. Revision of the comparison language.

For each operation, determine what happens to existing positive and negative certificates.

Investigate whether a certificate can retain explicit dependencies on the warrants that support it.

For example, consider a certificate with dependency record:

\[
\Gamma=\{\gamma_1,\ldots,\gamma_k\}.
\]

Determine what is required to establish:

\[
\Gamma\vdash C.
\]

Distinguish logical invalidation of \(C\) from loss of the currently available justification for \(C\).

If a warrant is retracted, do not automatically infer that the previously supported conclusion is false.

Investigate the difference between:

- Established.
- Refuted.
- Unresolved.
- Previously established but no longer warranted.

Determine whether these states can be reduced to fewer states without losing information needed for future revision.

Do not assume a particular logic of knowledge or belief.

---

## Investigation F — Quantifier order and observation-dependent construction

Your previous investigation separated epistemic alternatives from constructive choices.

Extend this separation.

Let:

\[
W=A=\{0,1\},
\]

and:

\[
\operatorname{ok}(a,w)\iff a=w.
\]

Establish:

\[
\forall w\exists a,\operatorname{ok}(a,w),
\]

but:

\[
\neg\exists a\forall w,\operatorname{ok}(a,w).
\]

Now supply an observation map:

\[
r:W\to R.
\]

Investigate the existence of a decision rule:

\[
f:R\to A
\]

satisfying:

\[
\forall w,\operatorname{ok}(f(r(w)),w).
\]

For arbitrary finite acceptable-answer sets \(A(w)\), investigate the condition:

\[
\forall z\in r(W),\quad
\bigcap_{w\in r^{-1}(z)}A(w)\neq\varnothing.
\]

Determine whether this condition is necessary and sufficient for an observation-dependent choice rule.

Prove the result or repair it.

Account for finite choice, empty fibers, computability and operational availability.

Then investigate:

1. Whether refining observations can destroy mathematical existence of a decision rule.
2. Whether refining observations can increase operational cost.
3. Whether coarsening observations can introduce an obstruction.
4. Whether new observations can remove an obstruction without resolving every alternative.
5. Whether an observation can be useful without establishing persistent identity.

Do not infer that a sufficient observation is physically obtainable.

---

## Investigation G — Demand-relative scope

An exhaustive alternative universe may be unnecessary even for positive certification if only certain distinctions affect the demand.

Investigate whether a collection of alternatives can be replaced by a smaller representative collection that preserves:

\[
W(\Phi).
\]

Distinguish this from preserving:

- Every alternative.
- Every individual acceptable-answer set.
- Every future demand.
- Every admissible continuation.
- Every possible revision.

For a finite answer universe \(Y\), investigate the following proposed theorem:

For every family of subsets \(A_i\subseteq Y\), there exists a subfamily containing at most \(|Y|\) members with the same total intersection.

Determine whether this is true.

If true, provide a complete proof and sharp examples.

If false, provide a counterexample and repair it.

Then investigate the difference between:

1. Existence of a small sufficient certificate.
2. Ability to discover such a certificate.
3. Ability to verify that it preserves the full intersection.
4. Ability to retain sufficiency under future demands.

Determine whether scope can be reduced relative to a demand without establishing the complete structure of the investigated phenomenon.

---

## Investigation H — Cross-domain tests

Test the surviving results in three deliberately different domains.

### Case 1 — Recipe adaptation

An incomplete recipe permits multiple plausible interpretations.

Construct a finite abstract model distinguishing:

- Positively warranted interpretations.
- Interpretations not yet excluded.
- A substitution acceptable under every warranted upper alternative.
- A pair of genuine alternatives establishing that no common substitution satisfies the specified criterion.

Distinguish a mathematical certificate from actual culinary verification.

### Case 2 — Mathematical proof

An incomplete proof has several possible completions.

Distinguish:

- Finding one valid completion.
- Establishing that every permitted completion has a property.
- Establishing that no permitted completion exists.
- Failing to find a completion within an available search budget.

Investigate which conclusions require completeness of the proof-search space and which can be established by a single witness.

### Case 3 — Experimental reports

Two reports have uncertain correspondence and incomplete calibration information.

Construct a finite model in which:

- A demand is resolved without unique correspondence.
- An obstruction is established using only two positively warranted alternatives.
- A positive answer is incorrectly certified because an alternative was omitted.
- Retraction of an association warrant invalidates a previous certificate without proving its conclusion false.

Do not assume the three domains share an identical verification mechanism.

Identify only the mathematical constructions that survive the comparison.

---

# PART IV — ADVERSARIAL REVIEW

Perform three independent passes.

## Reviewer

Identify the strongest exact mathematical results.

For each result, list:

- Supplied premises.
- Derived conclusion.
- Required investigative structures.
- Scope.
- Operational interpretation, if any.

## Adversary

Attempt to refute every substantial claim.

Search specifically for:

- Hidden completed universes.
- Hidden common answer spaces.
- Hidden equality.
- Hidden persistent identity.
- Hidden warrant authorities.
- Hidden assumptions of monotone learning.
- Hidden assumptions of irreversible evidence.
- Hidden completeness assumptions.
- Confusion between lower and upper approximations.
- Confusion between non-exclusion and admission.
- Confusion between retraction and falsification.
- Confusion between static and operational adequacy.
- Confusion between mathematical existence and acquisition.
- Illegitimate quantifier exchange.
- Unsupported resource bounds.

Construct explicit finite countermodels.

## Response

Repair, weaken or withdraw attacked claims.

Do not retain a stronger claim because it is aesthetically preferable.

Record every surviving dependency.

---

# PART V — REQUIRED OUTPUT

## A. Revised commitment ledger

Retain previous identifiers K1–K13 where appropriate.

Introduce new identifiers only for genuinely new commitments.

For every commitment, state:

- Precise meaning.
- Investigative or target level.
- Dependencies.
- Evidentiary status.
- Eliminability.
- Consequence of elimination.

## B. Corrections ledger

Respond individually to Corrections 1–7.

Mark each accepted, rejected or partially accepted.

Provide mathematical justification.

## C. Exact theorem ledger

For every theorem, provide:

- Identifier.
- Statement.
- Premises.
- Complete proof.
- Scope.
- Known limitations.

Do not mark a theorem PROVED if its proof is merely deferred to a countermodel that has not been supplied.

## D. Countermodel ledger

For each countermodel, provide:

- Identifier.
- Target claim.
- Explicit finite structure.
- Exact evaluation.
- Refuted implication.
- Scope of refutation.

## E. Operads or reusable constructions

Record only constructions that survived adversarial review.

For each, specify:

- Input structure.
- Required warrants.
- Transformation.
- Output structure.
- Preservation theorem.
- Failure conditions.
- Acquisition status.

Do not call a construction an operad in the formal mathematical sense unless the necessary composition, identity and coherence laws have been established.

## F. Antibody ledger

Record every invalid inference pattern exposed.

For each, provide:

- Invalid inference.
- Smallest known counterexample.
- Corrected inference.
- Required premises.
- Whether the antibody applies to mathematical reasoning, operational reasoning, empirical reasoning or several of these.

## G. Certificate preservation table

Construct a table showing which positive and negative certificates survive each permitted extension or revision operation.

Distinguish PROVED preservation from merely plausible preservation.

## H. Cross-domain findings

State exactly what survives all three domain tests.

Do not claim universality from shared notation.

## I. Earliest unresolved boundary

Identify the earliest commitment that remains unjustified.

In particular, determine whether the boundary lies in:

- The collection of alternatives.
- The warrant for individual alternatives.
- The comparison language.
- The demand.
- The preservation of warrants.
- Some earlier structure not yet identified.

Do not select one merely because it appears in this list.

## J. Next investigation

Return exactly one foundational question.

It must arise from the actual unresolved boundary of this investigation.

---

# FINAL INSTRUCTION

Do not assume that knowledge requires a complete description of what is possible.

Investigate whether a finite warranted obstruction can establish something meaningful before a complete universe of alternatives has been supplied.

Investigate whether positive construction and negative obstruction require different evidentiary resources.

Distinguish what is absent from what has been excluded.

Distinguish what has been excluded from what cannot exist.

Distinguish what cannot currently be established from what is false.

Do not count commitments as eliminated merely because they have been moved into the investigative language.

Expose the remaining obstruction.

Do not manufacture closure.

---

# 8. Significance for our larger research programme

There is a connection here to the two rules we have been working with:

1. Remove obstruction.
2. Otherwise, build structure.

But we are beginning to uncover a more precise mathematical distinction underneath those rules.

Suppose a system possesses only partial knowledge of a problem. It may nevertheless have enough evidence to establish that its current representation is insufficient.

It does not necessarily need to reconstruct the entire problem to establish that insufficiency.

The emerging relationship is:

\[
\boxed{
\text{A local obstruction certificate can have global consequences under warranted extension.}
}
\]

Compare this with:

\[
\boxed{
\text{Local adequacy does not generally establish global adequacy.}
}
\]

This is directly relevant to LGGR, but it is more specific than simply repeating that local green does not globalize. It begins to identify **which negative conclusions can globalize, under which extension operations, and why**.

For the eventual learning system, the implication is that a complete representation may not be required before a justified structural refinement can begin.

That is worth investigating independently before we introduce any of our existing machinery.

**Verification and limitations:** I reviewed Gemini's mathematical arguments and constructed additional counterexamples and inclusion proofs. These have not yet been compiled in Lean or independently machine-checked. I have deliberately prioritized partial warrant, certificate preservation and quantifier order over constructing a universal admissibility space. That is a research decision, not a proved claim about the ultimate foundation. No repository changes have been made.

---

## Response 

# FOUNDATIONAL INVESTIGATION 003 — RESPONSE

### Preliminary Discipline

Every correction in Part I is accepted, and several previous claims — including the universal $\Omega(2^n)$ binary-encoding bound, the characterization of identity as $\mathcal{L}$-indiscernibility, the exhaustiveness of the retention hierarchy, and the symmetry of positive vs. negative vulnerability under incomplete alternative sets — are explicitly **WITHDRAWN** or **REPAIRED**. Following the required structure, the three-role adversarial review (Part IV) is presented first so its repairs govern the final ledgers in Part V (**A–J**).

---

## PART IV — THREE-ROLE ADVERSARIAL REVIEW

### 1. Reviewer (Strongest Exact Mathematical Results)

The strongest surviving exact theorems (proved in full in Section C) are:
- **`T1` (Operational Closure & Least Closed Quotient):** Within supplied $(H, \Sigma, \cdot, C, \mathcal{D}, \text{eval})$ with shift-associativity $(ha)c = h(ac)$, left-shift closure $\Sigma \cdot C \subseteq C$ is sufficient for $H/{\equiv_{\mathcal{D}, C}}$ to admit a well-defined update $U([h], a) = [ha]$; when $\Sigma \cdot C \not\subseteq C$, the coarsest equivalence that is both statically adequate and operationally closed is precisely $H/{\equiv_{\mathcal{D}, \overline{C}}}$ where $\overline{C} = \Sigma^* \cdot C$. *Scope:* single-valued deterministic sequential demands.
- **`T2` (Exact Correspondence-Property Implication Lattice):** Over $\{E, U, B, R, R^+, O_B, O_R\}$ defined cleanly without conflation, the ONLY general implications are $U \Rightarrow E$, $B \Rightarrow E$, $R^+ \Leftrightarrow (E \land R)$, $O_B \Rightarrow B \Rightarrow E$, and $O_R \Rightarrow R^+ \Rightarrow E \land R$; every other implication is refuted by explicit finite countermodels (including an explicit 2-bit, 1-probe access-limited countermodel `CM_acc`). *Scope:* finite presentations with explicit actor query budgets.
- **`T3` (Asymmetry & Lower/Upper Sandwich Theorem):** Over a fixed answer universe $Y$ and fixed map $A : \text{Alt} \to \mathcal{P}(Y)$, $S \subseteq T \Rightarrow W(T) \subseteq W(S)$. Consequently, for $L \subseteq \Phi \subseteq U$, $W(U) \subseteq W(\Phi) \subseteq W(L)$: negative obstruction ($W(L) = \emptyset$) is upward-monotone (and when $Y \neq \emptyset$, automatically implies $L \neq \emptyset \Rightarrow \Phi \neq \emptyset$!), whereas positive adequacy ($y \in W(U)$) is downward-monotone and requires a separate non-emptiness witness $\Phi \neq \emptyset$. *Scope:* monotone inclusion over fixed $Y$ and unrevoked $A$.
- **`T4` (Observation-Dependent Choice Theorem):** For finite $W, R$ and $r : W \to R$, a decision rule $f : r(W) \to A$ satisfying $\forall w \in W,\ f(r(w)) \in A(w)$ exists **iff** $\forall z \in r(W),\ \bigcap_{w \in r^{-1}(z)} A(w) \neq \emptyset$ (total $f : R \to A$ additionally requires $A \neq \emptyset$ if $R \setminus r(W) \neq \emptyset$). Refining observations never destroys mathematical existence, though it can increase operational cost; coarsening can create obstructions. *Scope:* finite $r(W)$ (constructive without AC); arbitrary $r(W)$ requires Choice.
- **`T5` (Sharp Finite Subfamily Intersection Bound):** For any finite $Y$ and any family $\{A_i \subseteq Y\}_{i \in I}$ with total intersection $W = \bigcap_{i \in I} A_i$, there exists a subfamily $J \subseteq I$ of size $|J| \le |Y| - |W| \le |Y|$ with $\bigcap_{j \in J} A_j = W$ (tight for every $|Y| \ge 1$ and every $0 \le |W| \le |Y|$; requires non-empty-subfamily caveat at $|Y| = 0$ if $I \neq \emptyset$). *Scope:* classical ZF (finite choice only); constructive over finite $I$ with decidable membership.
- **`T6` (Typed First-Order Signature Independence):** Inside the explicitly typed 2-sorted signature $\mathcal{S} = (X, O; \#, A, \rightharpoonup, \rho)$ with no cross-coupling axioms, none of the four symbols is first-order definable from the other three (proved by four complete automorphism-witnessed finite expansion models `CM12a`–`CM12d`). *Scope:* strictly within $\mathcal{S}$ and its declared axioms.
- **`T7` (Linear-Size Binary Encoding of $n$-Arity Constraints):** Any $n$-ary intersection $\bigcap_{i=0}^{n-1} A_i \neq \emptyset$ on finite $Y$ encodes into strictly binary constraints using $2n$ variables ($y \in Y$, $n$ indicator bits, $n-1$ chain-conjunction pair states of domain size 4) and $O(n|Y|)$ description size — refuting the withdrawn $\Omega(2^n)$ bound while exposing the required auxiliary variables and shared $Y$.

### 2. Adversary (Attacks & Countermodels)

1. **Attack 1 (Hidden Irrevocability & Fixed-$Y$ Assumption in the Asymmetry Theorem `T3`):** Claiming "negative obstruction globalizes" fails immediately if (a) a new candidate answer $y_{\text{new}}$ is invented and admitted into $A(\phi)$ (Operation 5b: $A_1 = \{0\}, A_2 = \{1\}$ ceases to be obstructed once $y_{\text{new}} = 2$ enters both!), (b) an individual $A(\phi)$ is widened (Operation 3), or (c) an admission warrant $\gamma \in L$ is retracted (Operation 2). Upward monotonicity holds **only** under strict monotone alternative addition over fixed $Y$ and fixed/contracting $A$!
2. **Attack 2 (Eliminating Representation of $\Phi$ Still Smuggles Semantic $L \subseteq \Phi \subseteq U$):** An actor storing only $(L, U)$ never escapes the evidentiary burden of warranting *each individual* membership $\phi \in L \Rightarrow \phi \in \Phi$ and *each individual* exclusion $\phi \notin U \Rightarrow \phi \notin \Phi$. Worse: when $W(L) = \emptyset$ occurs in practice, the mathematical theorem cannot tell whether (i) $\Phi$ genuinely admits no common answer, (ii) a faulty admission warrant placed a non-member $\phi \notin \Phi$ into $L$, or (iii) the answer universe $Y$ or comparison language omitted a valid common answer!
3. **Attack 3 (Hidden Constructive Witnessing in `T5` for Infinite $I$):** In `T5`, if $Y$ is finite and $I$ is *infinite*, knowing $y \notin \bigcap_{i \in I} A_i$ gives $\neg(\forall i \in I,\ y \in A_i)$, which constructively does **not** supply an index $i_y \in I$ with $y \notin A_{i_y}$ without a classical/Markov step! Moreover, *existence* of a small subfamily $J$ (`|J| ≤ |Y|`) does NOT establish *verification* that $W(J) = W(\Phi)$ when $W(J) \neq \emptyset$ (checking $W(J) = W(\Phi)$ still needs $\Phi \subseteq U$!).
4. **Attack 4 (Hidden Non-Emptiness & Empty-Fiber Trap in `T4`):** In `T4`, if $r(W) \subsetneq R$ and $A = \emptyset$, then for $W = \emptyset$ the condition $\forall z \in r(\emptyset),\ \dots$ holds vacuously, yet NO total function $f : R \to \emptyset$ exists when $R \neq \emptyset$!
5. **Attack 5 (Do Not Smuggle Formal Operad Claims into Section E):** None of the surviving constructions has proved colored-operad composition, unit, and equivariance coherence laws; calling them "operads" would overclaim.

### 3. Response (Repairs & Survivals)

- **Attack 1 accepted:** `T3` and Section G explicitly separate *monotone alternative addition* (where negative obstruction is proved stable) from *retraction, answer-space expansion, criterion widening, and language coarsening* (where negative obstruction is **not** preserved — witnessed by explicit countermodels).
- **Attack 2 accepted:** Distinguishing *eliminating the representation of $\Phi$* from *eliminating the semantic inclusion warrant $L \subseteq \Phi \subseteq U$* is recorded in `T3` and `K15`; the **three-way diagnostic ambiguity of $W(L) = \emptyset$** becomes the earliest unresolved boundary in Section I!
- **Attack 3 accepted:** `T5` explicitly distinguishes its classical ZF scope (finite choice on finite $Y$, arbitrary $I$) from its constructive scope (finite decidable $I$ or explicit witnessing function), and explicitly separates existence, discovery, verification (asymmetric between $W(J)=\emptyset$ vs. $W(J)\neq\emptyset$!), and future-demand retention.
- **Attack 4 accepted:** `T4` explicitly restricts $f$ to $r(W) \to A$ (or adds $A \neq \emptyset$ when extending $f$ totally to $R \setminus r(W)$).
- **Attack 5 accepted:** Section E is explicitly labeled **Reusable Constructions (Not Claimed to Be Formal Operads)**.

---

## PART V — REQUIRED OUTPUT

### A. Revised Commitment Ledger

*(Retaining `K1`–`K13` from Investigation 002; revising where corrected; introducing `K14`–`K16` only for genuinely new commitments exposed in Investigation 003.)*

| ID | Precise Meaning | Level | Dependencies | Status | Eliminable? | Consequence of Elimination |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **K1** | Investigative language $\mathcal{L}$ (finite syntax, slot re-identification, explicitly toggled IPC vs. classical logic) | Instrument | Logic, syntax | **SUPPLIED** | No (in symbolic inquiry) | Cannot state theorems, warrants, or countermodels. |
| **K2** | Finite meta-collections, cardinality, finite Kripke frames | Instrument | Collections, arithmetic | **SUPPLIED** | No (for finite proofs) | Loses finite countermodels and `T5` bound. |
| **K3** | Binary symmetric irreflexive incompatibility `#` | Target | `K1` | **DEFINED / OPEN** | Yes | Loses binary apartness; insufficient alone for $n \ge 3$ obstructions. |
| **K4** | Co-transitivity of `#` | Target (optional) | `K3`, disjunction | **DEFINED / OPTIONAL** | Yes | Loses transitivity of $\neg\#$ (`CM1`). |
| **K4b** | Classical DNE on `#`-disjunctions | Instrument toggle | `K1`, `K3` | **ASSUMED** (classical only) | Yes (in IPC) | Loses converse `Trans(¬#) → Cotrans(#)` (`CM2`). |
| **K5** | Derived indistinguishability $x \approx y :\!\iff \neg(x\#y)$ | Target | `K3`, negation | **DEFINED** | Yes | Must remain separated from model equality, phenomenon identity, $\mathcal{L}$-indiscernibility, and absence of witness. |
| **K6** | Demand- and interface-relative information separation (generalizing sequential retention) | Target (conditional) | Demand + observation interface | **CONDITIONALLY REQUIRED** | Yes, when demand is prefix-independent | Loses computation of prefix-dependent or cross-step demands (`CM11`). |
| **K6b** | Cross-occurrence separation mechanism (memory, rereading, direct relational invariant, or persistent ID) | Target (conditional) | `K6` | **CONDITIONALLY REQUIRED** | Specific mechanism (e.g. persistent ID) is eliminable if another invariant separates alternatives | Trajectory-sensitive demands become unsolvable if *no* cross-occurrence separator is available. |
| **K7** | Adequacy / acceptable-answer criterion $A(\phi) \subseteq Y$ (and separate bridge criterion $Q(\phi)$) | Target | `K11` | **DEFINED / CONDITIONALLY REQUIRED** | Yes (in pure structural description) | Loses definitions of $B$, $R$, $W(S)$, and criterion failure. |
| **K8** | Partial directed transitions / sequential update $U([h], a) = [ha]$ | Target | Operational closure (`K14`) | **DEFINED** | Yes (in static problems) | Loses sequential updates, interventions, and procedural blockage. |
| **K9** | Mediated presentation / observation map $r : W \to R$ (or $\rho_k : I_k \rightharpoonup O$) | Target | Reading interface | **DEFINED / OPEN** | Yes (under direct total access) | Loses observation-dependent decision rules (`T4`) and alignment ambiguity. |
| **K10** | Case-binding / association rule $\alpha$ linking new records to existing alternatives | Target (conditional) | `K9`, `K15` | **CONDITIONALLY REQUIRED** | Yes, when demand is invariant across associations | Loses source-sensitive disambiguation (`CM9`). |
| **K11** | Common answer space $Y$ (with shared equality/membership or explicit translation $\tau_\phi$) | Instrument / Target boundary | `K1` | **SUPPLIED** | No, for `W(S)` or `T5` | Intersection $\bigcap A(\phi)$ becomes ill-typed (`CM_unit`). |
| **K12** | Complete extensional alternative universe $\Phi$ | Target (formerly open) | — | **ELIMINATED FROM ACTOR REPRESENTATION** (semantic target still bounded by `K15`) | **Yes** from actor representation (`T3`, `T5`) | Actor loses exhaustive enumeration, but retains sound partial certification via $(L, U)$. |
| **K13** | Quantifier order & polarity (`∀w ∃a` vs `∃a ∀w` vs `∃f ∀w`; epistemic $\Phi_\forall$ vs constructive $\Phi_\exists$) | Instrument / Target boundary | `K7`, `K9` | **PROVED** (`T4`) | No | Conflates pointwise solvability with uniform or observation-mediated solvability (`CM_q`). |
| **K14** | Left-shift continuation closure ($\Sigma \cdot C \subseteq C$ and $(ha)c = h(ac)$) | Target (operational) | Supplied $(H, \Sigma, C, \mathcal{D})$ | **DERIVED** (`T1`) | Yes, for static evaluation only | Static quotient $H/{\equiv_{\mathcal{D}, C}}$ fails to admit well-defined sequential updates (`CM_op`). |
| **K15** | Individual lower/upper warrant soundness ($L \subseteq \Phi \subseteq U$, plus explicit dependency set $\Gamma$) | Epistemic / Target boundary | Warrant records, non-revocation scope | **OPEN** | No, for connecting formal certificates to a target phenomenon | Certificates remain internally valid only for $(L, U)$, ungrounded in $\Phi$ (`CM_NE`, `CM_NW`). |
| **K16** | Conflict-diagnosis & warrant-revision policy (separating genuine obstruction vs. faulty admission vs. $Y$-expansion) | Meta-investigative frontier | `K11`, `K15` | **OPEN** (earliest boundary, §I) | No, once $W(L) = \emptyset$ occurs under fallible warrants | Investigation cannot decide whether to refine $r$, retract $\gamma \in L$, or expand $Y$. |

---

### B. Corrections Ledger (Responses to Corrections 1–7)

| # | Correction | Verdict | Mathematical Justification & Action Taken |
| :--- | :--- | :--- | :--- |
| **1** | Identity remains unresolved | **ACCEPTED** | Withdrew characterization of identity as $\mathcal{L}$-indiscernibility (`CM_auto`: 2-element empty-signature structure has non-trivial automorphism, so distinct elements share all parameter-free $\mathcal{L}$-predicates). Five notions strictly separated in `K5`. |
| **2** | Static adequacy $\neq$ operational adequacy | **ACCEPTED** | Accepted counterexample $H=\{0,1\}^*, C=\{\varepsilon\}, d(h)=[h=01]$ (`CM_op`). Proved **`T1`**: $\Sigma \cdot C \subseteq C$ (plus associativity) guarantees update closure, and $H/{\equiv_{\mathcal{D}, \overline{C}}}$ (4 states vs. 2 static states) is the unique coarsest operationally closed refinement. |
| **3** | Correspondence properties require precise propositions | **ACCEPTED** | Separated $E, U, B, R, R^+, O_B, O_R$ cleanly in **`T2`**, corrected $B \Rightarrow E$ and vacuous $R$ at $\Phi = \emptyset$, and supplied explicit 2-bit 1-probe access-limited countermodel `CM_acc`. |
| **4** | Unsupported $\Omega(2^n)$ exponential encoding bound | **ACCEPTED & WITHDRAWN** | Withdrew universal $\Omega(2^n)$ claim. Proved **`T7`**: $n$-ary intersection encodes in binary constraints with $2n$ variables (constant auxiliary domain size `4` plus $Y$) and $O(n|Y|)$ description length; separated all 6 dimensions (constraint arity, representation arity, auxiliary variables, domain size, description length, evaluation cost). |
| **5** | Retention bounds depend on the interface | **ACCEPTED** | Withdrew exhaustiveness of the 3-rung hierarchy and unconditional persistent-ID claim. Added `CM_inv` (anonymous direct change-count sensor resolving $d_{\text{chg}}$ without persistent IDs) and replaced persistent-ID necessity with interface-relative cross-occurrence information separation (`K6`, `K6b`). |
| **6** | Signature independence needs fully typed models | **ACCEPTED** | Supplied explicit 2-sorted signature $\mathcal{S} = (X, O; \#, A, \rightharpoonup, \rho)$ with exact axioms and four complete automorphism-witnessed finite expansion countermodels (`CM12a`–`CM12d`) in **`T6`**. |
| **7** | Adequacy and obstruction are asymmetric | **ACCEPTED** | Withdrew symmetric incompleteness claim. Proved **`T3`** (Asymmetry & $L \subseteq \Phi \subseteq U$ sandwich) and built the full 6-operation preservation table (Section G), exposing the strict boundary between monotone extension and revision. |

---

### C. Exact Theorem Ledger

#### `T1` — Operational Closure & Least Operationally Closed Quotient [**PROVED**]
- **Statement:** Let $(H, \Sigma, C, \mathcal{D})$ be supplied with update $(h, a) \mapsto ha \in H$, continuation $(h, c) \mapsto hc$, associativity $(ha)c = h(ac)$, and single-valued demands $d \in \mathcal{D}$. Define $h \equiv_{\mathcal{D}, C} h' \iff \forall d \in \mathcal{D},\ \forall c \in C,\ d(hc) = d(h'c)$, and set $\overline{C} := \{wc : w \in \Sigma^*,\ c \in C\}$ (assuming all $d(h(wc))$ are defined).
  1. *(Sufficiency)* If $\Sigma \cdot C \subseteq C$, then $U([h], a) := [ha]$ is well-defined on $H/{\equiv_{\mathcal{D}, C}}$.
  2. *(Least operationally closed refinement)* On $H$, an equivalence relation $\sim$ is simultaneously **statically adequate** ($\sim \subseteq {\equiv_{\mathcal{D}, C}}$) and **operationally closed** ($\forall h, h' \in H,\ \forall a \in \Sigma,\ h \sim h' \Rightarrow ha \sim h'a$) **if and only if** $\sim$ refines $\equiv_{\mathcal{D}, \overline{C}}$ ($\sim \subseteq {\equiv_{\mathcal{D}, \overline{C}}}$) and is operationally closed; in particular, $\equiv_{\mathcal{D}, \overline{C}}$ is the unique coarsest (minimum-state) statically adequate, operationally closed equivalence relation on $H$.
- **Proof:**
  1. Suppose $\Sigma \cdot C \subseteq C$ and $h \equiv_{\mathcal{D}, C} h'$. For any $a \in \Sigma, d \in \mathcal{D}, c \in C$, we have $ac \in C$, so $d((ha)c) = d(h(ac)) = d(h'(ac)) = d((h'a)c)$. Thus $ha \equiv_{\mathcal{D}, C} h'a$, making $U([h], a) = [ha]$ well-defined.
  2. First, $\Sigma \cdot \overline{C} \subseteq \overline{C}$ by construction, so by (1), $\equiv_{\mathcal{D}, \overline{C}}$ is operationally closed; since $C = \{\varepsilon\} \cdot C \subseteq \overline{C}$, it is also statically adequate. Conversely, let $\sim$ be any statically adequate, operationally closed equivalence on $H$, and suppose $h \sim h'$. By induction on word length $|w|$ for $w \in \Sigma^*$: base $w = \varepsilon$ gives $h \sim h'$; step $w = w'a$ gives $hw' \sim h'w' \Rightarrow hw'a \sim h'w'a$ by operational closure. Static adequacy then yields $d((hw)c) = d((h'w)c)$ for every $d \in \mathcal{D}, c \in C$. By associativity, $d(h(wc)) = d(h'(wc))$ for all $wc \in \overline{C}$, hence $h \equiv_{\mathcal{D}, \overline{C}} h'$. Thus $\sim \subseteq {\equiv_{\mathcal{D}, \overline{C}}}$. $\blacksquare$
- **Scope & Limitations:** Single-valued deterministic demands; requires associativity $(ha)c = h(ac)$ and total evaluation on $H \cdot \overline{C}$. Fails to yield a unique coarsest quotient for set-valued demands (`D4`).

#### `T2` — Exact Implication Lattice of Correspondence Properties [**PROVED**]
- **Statement:** For supplied $\Phi$, bridge predicate $Q(\phi)$, answer space $Y$, acceptable sets $A(\phi) \subseteq Y$, and declared bounded actor:
  $E: \Phi \neq \emptyset$, $U: |\Phi| = 1$, $B: \exists \phi \in \Phi,\ Q(\phi)$, $R: \exists y \in Y,\ \forall \phi \in \Phi,\ y \in A(\phi)$, $R^+: E \land R$, $O_B$: actor constructs & certifies $\phi \in \Phi$ with $Q(\phi)$, $O_R$: actor constructs & certifies $y \in Y$ establishing $R^+$.
  Then the valid general implications are precisely the transitive closure of:
  $$U \Rightarrow E,\qquad B \Rightarrow E,\qquad R^+ \Leftrightarrow (E \land R),\qquad O_B \Rightarrow B,\qquad O_R \Rightarrow R^+.$$
  No other implication holds in general (in particular: $E \not\Rightarrow U$, $E \not\Rightarrow B$, $E \not\Rightarrow R$, $U \not\Rightarrow B$, $U \not\Rightarrow R$, $B \not\Rightarrow U$, $B \not\Rightarrow R$, $R \not\Rightarrow E$, $R^+ \not\Rightarrow B$, $R^+ \not\Rightarrow U$, $O_R \not\Rightarrow O_B$, $O_B \not\Rightarrow O_R$, and $(E \land U \land B \land R^+) \not\Rightarrow (O_B \lor O_R)$).
- **Proof:** Forward implications follow directly from the definitions ($|\Phi|=1 \Rightarrow \Phi\neq\emptyset$; $\exists \phi \in \Phi, Q(\phi) \Rightarrow \Phi \neq \emptyset$; constructing a certified witness entails existence of that witness). Every listed non-implication is directly refuted by the explicit finite models `CM4`, `CM5`, `CM6`, `CM_rb`, `CM_acc` in Section D. $\blacksquare$
- **Scope & Limitations:** Requires supplied $Y$ (`K11`) and an explicitly declared actor query/budget model.

#### `T3` — Asymmetry and Lower/Upper Warrant Sandwich Theorem [**PROVED**]
- **Statement:** Let $Y$ be a fixed answer space and $A : \text{Alt} \to \mathcal{P}(Y)$ fixed. Define $W(S) := \bigcap_{\phi \in S} A(\phi) \subseteq Y$ (with $W(\emptyset) := Y$).
  1. *(Antitonicity)* $S \subseteq T \implies W(T) \subseteq W(S)$.
  2. *(Asymmetry)* $W(T) \neq \emptyset \implies W(S) \neq \emptyset$ (positive adequacy is downward-monotone), whereas $W(S) = \emptyset \implies W(T) = \emptyset$ (negative obstruction is upward-monotone).
  3. *(Sandwich)* If $L \subseteq \Phi \subseteq U$, then $W(U) \subseteq W(\Phi) \subseteq W(L)$. Consequently:
     - *(Obstruction rule)* $W(L) = \emptyset \implies W(\Phi) = \emptyset$; moreover, if $Y \neq \emptyset$, then $W(L) = \emptyset$ **automatically implies** $L \neq \emptyset$ and hence $\Phi \neq \emptyset$!
     - *(Positive rule)* $y \in W(U) \implies y \in W(\Phi)$; non-vacuity ($\Phi \neq \emptyset$) is **not** implied by $y \in W(U)$ and requires a separate witness (e.g. $L \neq \emptyset$).
- **Proof:** (1) If $y \in W(T)$, then $\forall \phi \in T,\ y \in A(\phi)$; since $S \subseteq T$, $\forall \phi \in S,\ y \in A(\phi)$, so $y \in W(S)$. (2) Immediate from $W(T) \subseteq W(S)$: a superset of a non-empty set is non-empty, and a subset of $\emptyset$ is $\emptyset$. (3) Apply (1) to $L \subseteq \Phi$ and $\Phi \subseteq U$. For the automatic non-emptiness corollary: if $Y \neq \emptyset$ and $L = \emptyset$, then $W(L) = Y \neq \emptyset$; contrapositively, $W(L) = \emptyset \land Y \neq \emptyset \implies L \neq \emptyset \implies \Phi \neq \emptyset$. For positive non-vacuity, see `CM5` ($\Phi = \emptyset, U = \emptyset, Y = \{0\} \implies 0 \in W(U)$ vacuously). $\blacksquare$
- **Scope & Limitations:** Holds strictly for fixed $Y$, fixed $A$, and sound inclusions $L \subseteq \Phi \subseteq U$. Does **not** hold under retraction of $L$, widening of $A(\phi)$, admission of new answers into $Y$, or coarsening of $Y$ (Section G table).

#### `T4` — Observation-Dependent Choice & Refinement Asymmetry [**PROVED**]
- **Statement:** Let $W, R, A$ be supplied sets, $A(w) \subseteq A$ acceptable answers for $w \in W$, and $r : W \to R$ an observation map.
  1. *(Characterization on realized observations)* Assuming finite $r(W)$ (or Axiom of Choice for arbitrary $r(W)$), there exists $f : r(W) \to A$ with $\forall w \in W,\ f(r(w)) \in A(w)$ **if and only if**:
     $$\forall z \in r(W),\qquad \bigcap_{w \in r^{-1}(z)} A(w) \neq \emptyset.$$
     A **total** rule $f : R \to A$ exists iff the same condition holds **and** either $r(W) = R$ or $A \neq \emptyset$.
  2. *(Refinement preserves mathematical existence)* If $r' : W \to R'$ refines $r$ (i.e., $\exists g : r'(W) \to r(W)$ with $r = g \circ r'$), then existence of $f : r(W) \to A$ implies existence of $f' : r'(W) \to A$ (namely $f' := f \circ g$).
  3. *(Operational cost, coarsening, partial resolution, non-identity)* Refining can strictly increase operational cost (`CM_cost`); coarsening can introduce an obstruction (`CM_q`); a new observation can remove an obstruction without separating every pair in $W$ (`CM_part`); and an observation can resolve a trajectory demand without persistent object ID (`CM_inv`).
- **Proof:**
  1. `(\Rightarrow)` Fix $z \in r(W)$. For every $w \in r^{-1}(z)$, $r(w) = z$, hence $f(z) = f(r(w)) \in A(w)$; thus $f(z) \in \bigcap_{w \in r^{-1}(z)} A(w) \neq \emptyset$. For total $f : R \to A$, if $z_0 \in R \setminus r(W)$, then $f(z_0) \in A$, forcing $A \neq \emptyset$.
     `(\Leftarrow)` For finite $r(W)$, by finite induction choose one $y_z \in \bigcap_{w \in r^{-1}(z)} A(w)$ for each $z \in r(W)$ and set $f(z) := y_z$ (and if $R \setminus r(W) \neq \emptyset$ and $a_0 \in A$, set $f(z) := a_0$ on empty fibers). For any $w \in W$, $w \in r^{-1}(r(w))$, so $f(r(w)) = y_{r(w)} \in A(w)$.
  2. Set $f' := f \circ g$; then $f'(r'(w)) = f(g(r'(w))) = f(r(w)) \in A(w)$ for every $w \in W$.
  3. Witnessed explicitly by `CM_cost`, `CM_q`, `CM_part`, `CM_inv` in Section D. $\blacksquare$
- **Scope & Limitations:** Establishes mathematical existence of $f$, NOT computability or physical availability of $r$.

#### `T5` — Sharp Finite Subfamily Intersection Theorem [**PROVED**]
- **Statement:** Let $Y$ be a finite set (`|Y| = m ≥ 0`) and let $\{A_i \subseteq Y\}_{i \in I}$ be any family of subsets with total intersection $W := \bigcap_{i \in I} A_i$.
  1. *(Upper bound)* There exists a finite subfamily $J \subseteq I$ with $|J| \le |Y| - |W| \le |Y|$ such that $\bigcap_{j \in J} A_j = W$ (taking $\bigcap_{\emptyset} = Y$). If $J$ is required to be **non-empty** when $I \neq \emptyset$, the exact bound is $\max(1, |Y| - |W|)$, which is $\le |Y|$ for every $|Y| \ge 1$ and fails ONLY when $|Y| = 0$ and $I \neq \emptyset$ (where $|Y| = 0 < 1$).
  2. *(Sharpness)* For every $m \ge 1$ and every $0 \le w \le m$, there exists a family of $m - w$ subsets of $Y_m = \{0, \dots, m-1\}$ with $|W| = w$ for which NO strictly smaller subfamily has intersection $W$.
- **Proof:**
  1. Let $D := Y \setminus W$ (`|D| = |Y| - |W|`). For each $y \in D$, since $y \notin \bigcap_{i \in I} A_i$, there exists (classically in ZF; constructively when $I$ is finite with decidable membership or explicit witness map) an index $i_y \in I$ such that $y \notin A_{i_y}$. Set $J := \{i_y : y \in D\} \subseteq I$ (using only finite choice over finite $D$). Clearly $|J| \le |D| = |Y| - |W| \le |Y|$. Since $J \subseteq I$, $W \subseteq \bigcap_{j \in J} A_j$. Conversely, for every $y \in Y \setminus W$, we have $i_y \in J$ and $y \notin A_{i_y}$, so $y \notin \bigcap_{j \in J} A_j$. Hence $\bigcap_{j \in J} A_j = W$. If $W = Y$ and a non-empty $J$ is required when $I \neq \emptyset$, pick any single $i_0 \in I$ ($A_{i_0} = Y$, size $1$).
  2. Fix $W = \{0, \dots, w-1\} \subseteq Y_m$ and define $A_y := Y_m \setminus \{y\}$ for each $y \in \{w, \dots, m-1\}$ ($m - w$ sets). Their intersection is $W$; omitting any $A_{y^*}$ leaves $y^* \in \bigcap_{y \neq y^*} A_y \neq W$. $\blacksquare$
- **Scope & Limitations:** Proves *existence* of $J$, NOT discovery cost (finding $J$ in opaque $I$ can require scanning $I$) nor verification that $W(J) = W(\Phi)$ when $W(J) \neq \emptyset$ (which still requires upper warrant $\Phi \subseteq U$); when $W(J) = \emptyset$, verification of $W(\Phi) = \emptyset$ needs ZERO upper warrant (`T3`)!

#### `T6` — Typed First-Order Signature Independence Inside $\mathcal{S}$ [**PROVED WITHIN $\mathcal{S}$**]
- **Statement:** Consider the 2-sorted signature $\mathcal{S} = (X, O; \#, A, \rightharpoonup, \rho)$ with axioms: (i) $X, O \neq \emptyset$; (ii) `# ⊆ X×X` irreflexive, symmetric; (iii) `A ⊆ X` non-empty proper when $|X|\ge 2$; (iv) `⇀ ⊆ X×X` partial functional; (v) `ρ : X → O` total function; and **no cross-component axioms**. Then no symbol in $\{\#, A, \rightharpoonup, \rho\}$ is first-order definable (without parameters) from the other three.
- **Proof:** For each symbol $S \in \{\#, A, \rightharpoonup, \rho\}$, Section D (`CM12a`–`CM12d`) exhibits an admissible $\mathcal{S}$-model and an automorphism of the 3-symbol reduct $(\mathcal{S} \setminus \{S\})$ that fails to preserve $S$. By automorphism invariance of first-order definability (Beth/Padoa principle), $S$ is not FO-definable from $\mathcal{S} \setminus \{S\}$. $\blacksquare$
- **Scope & Limitations:** Strictly scoped to $\mathcal{S}$ with no cross-coupling axioms; does NOT establish universal foundational minimality.

#### `T7` — Linear-Variable Binary Encoding of $n$-Arity Intersection [**PROVED**]
- **Statement:** For any finite $Y$ and $A_0, \dots, A_{n-1} \subseteq Y$, satisfiability of $\exists y \in Y,\ \bigwedge_{i=0}^{n-1} (y \in A_i)$ is equivalent to satisfiability of a strictly **binary** constraint network using $2n$ variables: $y \in Y$, $b_0, \dots, b_{n-1} \in \{0, 1\}$, and $c_1, \dots, c_{n-1} \in \{0, 1\}^2$ (encoding `(running_and, current_bit)` pairs, domain size 4), with $O(n)$ binary constraints and $O(n|Y|)$ total bit description length.
- **Proof:** Impose binary membership constraints $R_i(y, b_i) :\!\iff (b_i = 1 \leftrightarrow y \in A_i)$ for $0 \le i < n$; binary coupling constraints $c_1 = (b_0, b_1)$, $c_k = (\pi_1(c_{k-1}) \land \pi_2(c_{k-1}),\, b_k)$ for $2 \le k < n$ (each relates only TWO variables: $(b_0, c_1), (b_1, c_1), (c_{k-1}, c_k), (b_k, c_k)$); and final unary/binary check $\pi_1(c_{n-1}) \land \pi_2(c_{n-1}) = 1$. By induction on $k$, $\pi_1(c_k) \land \pi_2(c_k) = \bigwedge_{i=0}^k b_i$, so a solution exists iff $\exists y \in Y,\ y \in \bigcap_{i=0}^{n-1} A_i$. $\blacksquare$
- **Scope & Limitations:** Refutes the withdrawn $\Omega(2^n)$ claim; requires introducing $Y$ as a variable domain plus $2n - 1$ auxiliary variables.

#### `T8` — Irreducibility of the 4-State Revision Register Under Incremental Re-Warranting [**PROVED**]
- **Statement:** Distinguishing static truth status requires at most 3 states (`Established`, `Refuted`, `Unresolved`). However, for an incremental revision engine supporting retraction and re-admission of individual warrants $\gamma_j$ without full re-search, collapsing `Previously-Established-Now-Unwarranted` (retaining suspended dependency certificate $\Gamma \vdash C$) into bare `Unresolved` strictly loses $O(1)$ re-verification capability upon re-admission of the missing warrant.
- **Proof:** Let $s_1 = (\text{Unresolved}, \emptyset)$ and $s_2 = (\text{Suspended}, \Gamma \vdash C \text{ missing } \gamma_2)$ over the same current active warrant set $\Gamma \setminus \{\gamma_2\}$. Neither currently authorizes $C$ (identical static state). Upon admitting $\gamma_2$, $s_2$ verifies $\Gamma \subseteq \text{Active}$ in $O(|\Gamma|)$ steps and immediately restores $C$, whereas $s_1$ holds no derivation and must search an arbitrarily large candidate space from scratch. $\blacksquare$

---

### D. Countermodel Ledger

*(Carrying forward `CM1`–`CM11` concisely where needed and supplying all newly required explicit models.)*

| ID | Target Claim Refuted | Explicit Finite Structure | Exact Evaluation | Refuted Implication | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **CM_auto** | $\mathcal{L}$-indiscernibility $\Rightarrow$ model equality | $E = \{a, b\}$, empty signature (no predicates/constants) | Swap $a \leftrightarrow b$ is an automorphism; $a, b$ satisfy identical parameter-free formulas yet $a \neq b$ | $\equiv_{\mathcal{L}} \not\Rightarrow =_{\mathcal{M}}$ | Parameter-free first-order languages |
| **CM_op** | Static quotient $H/{\equiv_{\mathcal{D}, C}}$ admits sequential update | $H=\{0,1\}^*, \Sigma=\{0,1\}, C=\{\varepsilon\}, d(h)=[h=01]$ | $\varepsilon \equiv_d 0$ (both `0`), yet $d(\varepsilon 1)=0 \neq 1=d(01)$; static size = `2`, closed size = `4` (`ε, 0, 01, dead`) | Static adequacy $\not\Rightarrow$ operational closure | Single-valued sequential demands |
| **CM_rb** | $R \Rightarrow E$, $U \Rightarrow R$, $R^+ \Rightarrow B$, $B \Rightarrow R$, $O_R \Rightarrow O_B$, $O_B \Rightarrow O_R$ | (a) $\Phi=\emptyset, Y=\{0\}$; (b) $\Phi=\{\phi^*\}, Q(\phi^*)=\text{T}, A(\phi^*)=\emptyset$; (c) $\Phi=\{\phi^*\}, Q(\phi^*)=\text{F}, A(\phi^*)=\{0\}$; (d) $\Phi=\{\phi_1,\phi_2\}, Q(\phi_1)=\text{T}, Q(\phi_2)=\text{F}, A(\phi_1)=A(\phi_2)=\{0\}$ with no bridge-probe | (a) $R$ true, $E$ false; (b) $E,U,B,O_B$ true, $R,O_R$ false; (c) $E,U,R^+$ true, $B$ false; (d) $O_R$ true (`y=0`), $O_B$ false (cannot distinguish $\phi_1, \phi_2$) | Separates all distinct nodes of `T2` | Finite correspondence models |
| **CM_acc** | $(E \land U \land B \land R^+) \Rightarrow (O_B \lor O_R)$ | Hidden $x \in \{0,1\}^2$; unique $\phi_x$ maps $a_0 \mapsto b_{x_1\oplus x_2}$; $Q(\phi_x)=\text{T}$, $A(\phi_x)=\{x_1\oplus x_2\}$; actor limited to **1** bit probe `read(i)` | In every world $x$, $E,U,B,R^+$ hold. After 1 probe, unprobed bit $3-i \in \{0,1\}$ flips $x_1\oplus x_2$ and $\phi_x$, defeating every 1-probe deterministic actor | Mathematical existence + uniqueness + adequacy $\not\Rightarrow$ operational availability | 1-probe deterministic actors |
| **CM_unit** | $W(S) = \bigcap_{\phi\in S} A(\phi)$ needs no shared answer space $Y$ | $\phi_1$ reports Celsius $A(\phi_1)=\{0\}$, $\phi_2$ reports Kelvin $A(\phi_2)=\{273.15\}$ | Raw intersection $\{0\} \cap \{273.15\} = \emptyset$ despite identical physical freezing point | Unmediated intersection without `K11` | Multi-encoding demands |
| **CM_NE** | Not excluded ($\phi \in U$) $\Rightarrow$ positively admitted ($\phi \in L$) | $L=\{\phi_1\}, \Phi=\{\phi_1\}, U=\{\phi_1,\phi_2\}$; $A(\phi_1)=\{0\}, A(\phi_2)=\{1\}$ | Treating $U$ as $L$ gives $W(U)=\emptyset$ (false obstruction), while $W(\Phi)=\{0\}$ | $\phi \in U \not\Rightarrow \phi \in L$ | Partial-warrant inference |
| **CM_NW** | Not witnessed ($\phi \notin L$) $\Rightarrow$ witnessed absent ($\phi \notin U$) | $L=\{\phi_1\}, \Phi=\{\phi_1,\phi_2\}, U=\{\phi_1,\phi_2\}$; $A(\phi_1)=\{0\}, A(\phi_2)=\{1\}$ | Treating $L$ as $U$ gives $W(L)=\{0\}$ (false positive), while $W(\Phi)=\emptyset$ | $\phi \notin L \not\Rightarrow \phi \notin U$ | Partial-warrant inference |
| **CM_expY** | Obstruction $W(L)=\emptyset$ survives answer-space expansion | $L=\{\phi_1,\phi_2\}$, $Y=\{0,1\}$, $A(\phi_1)=\{0\}, A(\phi_2)=\{1\}$; expand $Y'=\{0,1,2\}$ with $2 \in A'(\phi_1) \cap A'(\phi_2)$ | $W_Y(L)=\emptyset$ flips to $W_{Y'}(L)=\{2\} \neq \emptyset$ | Obstruction is NOT invariant under substantive expansion of $Y$ | Revision / concept invention |
| **CM_ret** | Retracting a warrant supporting $C$ proves $\neg C$ | $\Phi=\{\phi_1,\phi_2,\phi_3\}$, $A(\phi_1)=\{0\}, A(\phi_2)=A(\phi_3)=\{1\}$; active $L=\{\phi_1,\phi_2\}$ proves `OBS`; retract $\gamma(\phi_2)$ | After retraction, $L'=\{\phi_1\}$ has $W(L')=\{0\}$ (justification lost), yet true $W(\Phi)=\emptyset$ (`OBS` still true!) | Retraction of $\Gamma$ $\not\Rightarrow$ falsification of $C$ | Non-monotone revision |
| **CM_q** | $\forall w \exists a,\ \text{ok}(a,w) \Rightarrow \exists a \forall w,\ \text{ok}(a,w)$ AND coarsening preserves solvability | $W=A=\{0,1\}$, $\text{ok}(a,w) \Leftrightarrow a=w$; $r_{\text{id}}(w)=w$ vs $r_{\text{const}}(w)=\star$ | $\forall w \exists a$ true (`a=w`), $\exists a \forall w$ false; $r_{\text{id}}$ solvable, $r_{\text{const}}$ obstructed | Quantifier exchange invalid; coarsening creates obstruction | Decision-rule existence |
| **CM_cost** | Refining observations never increases operational cost | $W=\{0,1,2,3\}, A(0)=A(1)=\{0\}, A(2)=A(3)=\{1\}$; $r(w)=\lfloor w/2\rfloor$ (1 bit, cost 1) vs $r'(w)=w$ (2 bits, cost 2) | Both achieve exact accuracy, yet $r'$ doubles probe/table cost (`2` vs `1`) | Refinement preserves existence, NOT cost optimality | Costed observation models |
| **CM_part** | Removing obstruction requires resolving all alternatives | $W=\{w_1,w_2,w_3\}, A(w_1)=A(w_2)=\{0\}, A(w_3)=\{1\}$; $r(w_1)=r(w_2)=0, r(w_3)=1$ | $r$ leaves $w_1, w_2$ unresolved yet $f(0)=0, f(1)=1$ removes obstruction completely | Partial observation suffices | Demand-relative observation |
| **CM_inv** | Trajectory demand $d_{\text{chg}}$ requires persistent source IDs | Same 2-sensor worlds as `CM11`, plus anonymous direct change-count probe $r(\text{world}) = \#\{\text{changed sensors}\} \in \{0,1,2\}$ | World 1 gives $r=0 \Rightarrow d_{\text{chg}}=0$; World 2 gives $r=2 \Rightarrow d_{\text{chg}}=1$, with ZERO sensor IDs! | Trajectory demand $\not\Rightarrow$ persistent object ID | Direct relational observation interfaces |
| **CM12a–d** | Any symbol in $\mathcal{S}=(X,O;\#,A,\rightharpoonup,\rho)$ is FO-definable from the other three | Fix $X=\{0,1,2\}, O=\{u,v\}$: **(a `#`)** $A=\{2\}, \rightharpoonup=\emptyset, \rho\equiv u$, $\#_1=\{(0,2),(2,0)\}$ vs $\#_2=\{(1,2),(2,1)\}$; **(b `A`)** $X=\{0,1\}, \#=\text{complete}, \rightharpoonup=\emptyset, \rho\equiv u$, $A_1=\{0\}$ vs $A_2=\{1\}$; **(c `⇀`)** $X=\{0,1,2\}, \#=\text{complete}, A=\{2\}, \rho\equiv u$, $\rightharpoonup_1=\{(0,1)\}$ vs $\rightharpoonup_2=\{(1,0)\}$; **(d `ρ`)** $X=\{0,1\}, \#=\text{complete}, A=\{1\}, \rightharpoonup=\{(0,1)\}$, $\rho_1=(u,v)$ vs $\rho_2=(v,u)$ | In (a,b,c) swap $0 \leftrightarrow 1$ is a reduct automorphism flipping the 4th symbol; in (d) swap $u \leftrightarrow v$ on sort $O$ is a reduct automorphism flipping $\rho_1 \leftrightarrow \rho_2$. All axioms hold in every model. | Mutual FO undefinability inside $\mathcal{S}$ | Strictly within $\mathcal{S}$ with no cross-coupling axioms |

---

### E. Reusable Constructions *(Explicitly Not Claimed to Be Formal Operads)*

*(No formal operad composition/coherence axioms have been proved here; these are verified reusable mathematical constructions.)*

| Construction | Input Structure | Required Warrants | Transformation | Output Structure | Preservation Theorem | Failure Conditions | Acquisition Status |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **C-1. Shift-Closed Residual Quotient** | $(H, \Sigma, C, \mathcal{D})$ | Shift-associativity + evaluation on $H\cdot\overline{C}$ | Compute $\overline{C} = \Sigma^* C$ and quotient $H/{\equiv_{\mathcal{D}, \overline{C}}}$ | Minimal state machine $(Q, U, F)$ | **`T1`**: preserves all $d(h(wc))$ and exact update $U([h], a) = [ha]$ | Fails on set-valued demands or undefined continuations | **Existence proved**; active discovery unestablished here |
| **C-2. Lower/Upper Warrant Sandwich** | $(L, U, A, Y)$ | $L \subseteq \Phi \subseteq U$ (`K15`), shared $Y$ (`K11`) | Evaluate $W(L)$ and $W(U)$ (or intensional $\Pi_U$) | `OBS` if $W(L)=\emptyset$; `ADQ(y)` if $L\neq\emptyset \land y\in W(U)$; else `UNRES` | **`T3`**: exact soundness without extensional $\Phi$ | Breaks if $L \not\subseteq \Phi$, $\Phi \not\subseteq U$, or $Y/A$ revised | **Executable on finite $(L,U)$**; warrant acquisition for $L, U$ is **OPEN** |
| **C-3. Minimal Finite Obstruction Witness** | Finite $Y$, family $\{A_i\}_{i \in I}$ with $\bigcap_I A_i = \emptyset$ | Membership $i \in L \subseteq \Phi$ for each chosen $i \in J$ | Pick $i_y \in I$ with $y \notin A_{i_y}$ for each $y \in Y$ | Subfamily $J$ of size $\le |Y|$ with $\bigcap_J A_j = \emptyset$ | **`T5` + `T3`**: survives all monotone additions to $\Phi$ | Breaks under retraction of $J$, expansion of $Y$ (`CM_expY`), or coarsening of $Y$ | **Executable on finite $I$**; discovery cost unbounded on opaque large $I$ |
| **C-4. Observation-Fiber Decision Builder** | $(W, R, A, r)$ | Computable fibers $r^{-1}(z)$ and valid $A(w)$ | Intersect $\bigcap_{w \in r^{-1}(z)} A(w)$ per $z \in r(W)$ | Decision rule $f : r(W) \to A$ or failing fiber witness $z^*$ | **`T4`**: sound & complete; refinement never breaks existence | Fails if $r$ coarsens incompatible fibers or $r$ is physically unobtainable | **Executable on finite explicit $(W, r, A)$** |
| **C-5. Dependency-Tagged Certificate (`Γ ⊢ C`)** | Derivation of $C$ + explicit warrant set $\Gamma$ | Faithful tracking of base warrants (`L`-inclusions, `U`-exclusions, $Y$, $A$) | On retraction of $\gamma \in \Gamma$, transition $C$ to `Suspended(Γ \ {γ})` | 4-state revision register (`T8`) | Preserves exact re-derivation witness without conflating retraction with refutation (`CM_ret`) | Breaks if hidden dependency was omitted from $\Gamma$ | **Structurally specified**; automatic hidden-dependency discovery **OPEN** |

---

### F. Antibody Ledger

| ID | Invalid Inference | Smallest Counterexample | Corrected Inference | Required Premises | Domains |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **AB1** | $\mathcal{L}$-indiscernibility $\Rightarrow$ identity | `CM_auto` ($E=\{a,b\}$, empty signature) | $\equiv_{\mathcal{L}}$ implies identity only up to automorphisms of $\mathcal{L}$ | Expressive/named-parameter language | Math, Emp |
| **AB2** | $\operatorname{Trans}(\neg\#) \Rightarrow \operatorname{Cotrans}(\#)$ constructively | `CM2` (3-world Kripke model) | Requires classical DNE on `#`-disjunctions (`K4b`) or decidable `#` | Classical logic / decidability | Math |
| **AB3** | Static adequacy $\Rightarrow$ operational update closure | `CM_op` ($d(h)=[h=01], C=\{\varepsilon\}$) | Operational closure requires $\Sigma \cdot C \subseteq C$ (or refining to $\overline{C}=\Sigma^* C$) | Shift-associativity + closure (`T1`) | Math, Op |
| **AB4** | $E \land U \land B \land R^+ \Rightarrow O_B \lor O_R$ | `CM_acc` (2-bit parity, 1-probe actor) | Existence/uniqueness/adequacy never imply operational availability | Explicit actor query/budget analysis | Math, Op, Emp |
| **AB5** | $y \in W(U) \Rightarrow$ non-vacuous valid answer | `CM5` / `CM_rb(a)` ($\Phi = U = \emptyset, Y = \{0\}$) | Require **both** $y \in W(U)$ **and** non-emptiness witness $\phi_0 \in L \subseteq \Phi$ | $L \neq \emptyset$ + $L \subseteq \Phi \subseteq U$ | Math, Op, Emp |
| **AB6** | Not excluded ($\phi \in U$) $\Rightarrow$ positively admitted ($\phi \in L$) | `CM_NE` ($L=\{\phi_1\}, U=\{\phi_1,\phi_2\}$) | Only positively warranted $L$ can certify obstruction $W(L)=\emptyset$ | Separate $L$ and $U$ trackers | Op, Emp |
| **AB7** | Not witnessed ($\phi \notin L$) $\Rightarrow$ excluded ($\phi \notin U$) | `CM_NW` ($L=\{\phi_1\}, \Phi=U=\{\phi_1,\phi_2\}$) | Only upper-bound $U$ can certify positive adequacy $y \in W(U)$ | Separate $L$ and $U$ trackers | Op, Emp |
| **AB8** | Retraction of warrant $\gamma \in \Gamma$ $\Rightarrow$ conclusion $C$ is false | `CM_ret` (3 worlds; retract $\phi_2$, $\phi_3$ still enforces `OBS`) | Retraction moves $C$ to `Previously-Established-Now-Unwarranted`, NOT `Refuted` | 4-state revision register (`T8`) | Math, Op, Emp |
| **AB9** | Obstruction $W(L)=\emptyset$ survives all revisions | `CM_expY` (new answer `2` resolves `{0} ∩ {1}`) | Survives monotone additions to $L$ and contractions of $A$; NOT retraction, widening, or $Y$-expansion | Fixed $Y$, fixed/contracting $A$, unrevoked $L$ | Math, Op, Emp |
| **AB10** | Higher-arity obstruction requires $\Omega(2^n)$ binary encoding | `T7` ($2n$ variables, domain size `4` + $Y$) | Impossible only in the *unaugmented* constraint graph; linear binary encoding exists with auxiliary variables + $Y$ | Specify encoding model explicitly | Math, Op |
| **AB11** | $\forall w \exists a,\ \text{ok}(a,w) \Rightarrow \exists a \forall w,\ \text{ok}(a,w)$ | `CM_q` ($W=A=\{0,1\}, a=w$) | Uniform/mediated choice requires $\forall z \in r(W),\ \bigcap_{r^{-1}(z)} A(w) \neq \emptyset$ (`T4`) | Explicit quantifier order + observation $r$ | Math, Op, Emp |
| **AB12** | Trajectory demand $\Rightarrow$ persistent source ID required | `CM_inv` (anonymous direct change-count probe) | Trajectory demands require sufficient cross-occurrence separation (ID is one mechanism, not the only one) | Specify full observation interface | Op, Emp |
| **AB13** | Mathematical consistency of $\Pi$ $\Rightarrow$ empirical adequacy of $\Pi$ | `CM7` (biased $\Pi$ excludes $\phi_{\text{true}}$) & §H.1 (recipe text misses humidity) | Internal proof `Π ⊢ C` never certifies specification adequacy $\Phi \subseteq U_\Pi$ | Separate internal validity from external warrant | Math, Emp |

---

### G. Certificate Preservation Table (Investigation A & Investigation E)

*(All statuses below are **PROVED** via `T3` or explicitly **REFUTED** by finite countermodel; zero "plausible" guesses.)*

| Operation on State `(L, U, A, Y, L_lang)` | Positive Certificate `y ∈ W(U)` | Non-Vacuity Witness `L ≠ ∅` | Negative Certificate `W(L) = ∅` | Justification / Countermodel |
| :--- | :--- | :--- | :--- | :--- |
| **1. Add warranted alternative to $L$ (and $U$)** ($L \to L' \supseteq L, U \to U' \supseteq U$) | **NOT PRESERVED** (`CM_NW`) | **PROVED PRESERVED** | **PROVED PRESERVED** (`T3`) | Adding $\phi_{\text{new}}$ can shrink $W(U)$, cannot break $L \neq \emptyset$ or $W(L) = \emptyset$. |
| **2. Add exclusion warrant (shrink $U$)** ($U \to U' \subseteq U$, $L$ fixed) | **PROVED PRESERVED** (`T3`) | **PROVED PRESERVED** | **PROVED PRESERVED** | Shrinking $U$ enlarges $W(U') \supseteq W(U)$; $L$ untouched. |
| **3. Retract admission warrant (shrink $L$)** ($L \to L' \subseteq L$) | **PROVED PRESERVED** (if $L' \neq \emptyset$; else vacuity risk!) | **NOT PRESERVED** (if last element removed) | **NOT PRESERVED** (`CM_ret`) | Removing a witness from $L$ enlarges $W(L') \supseteq W(L)$; justification lost (not refuted!). |
| **4. Retract exclusion warrant (enlarge $U$)** ($U \to U' \supseteq U$) | **NOT PRESERVED** (`CM_NW`) | **PROVED PRESERVED** | **PROVED PRESERVED** | Re-admitting excluded alternative into $U'$ can break $y \in W(U')$; $L$ untouched. |
| **5a. Expand acceptable-answer sets** ($A(\phi) \subseteq A'(\phi)$) | **PROVED PRESERVED** | **PROVED PRESERVED** | **NOT PRESERVED** ($A'_2=\{0,1\}$ breaks $\{0\}\cap\{1\}$) | $W_A \subseteq W_{A'}$ preserves membership, can destroy emptiness. |
| **5b. Contract acceptable-answer sets** ($A'(\phi) \subseteq A(\phi)$) | **NOT PRESERVED** ($A'_1=\{1\}$ breaks $0 \in \{0,1\}$) | **PROVED PRESERVED** | **PROVED PRESERVED** | $W_{A'} \subseteq W_A$ preserves emptiness, can destroy membership. |
| **6a. Pad ambient $Y$ with unused values** ($Y' = Y \cup \{y_{\text{new}}\}$, $A(\phi)$ unchanged) | **PROVED PRESERVED** | **PROVED PRESERVED** | **PROVED PRESERVED** (for $L \neq \emptyset$) | Unreferenced values change no intersection over non-empty $S$. |
| **6b. Expand $Y$ & admit $y_{\text{new}}$ into criteria $A'(\phi)$** | **PROVED PRESERVED** | **PROVED PRESERVED** | **NOT PRESERVED** (`CM_expY`) | New solution $y_{\text{new}} \in \bigcap A'(\phi)$ eliminates old obstruction. |
| **7a. Coarsen comparison language on $Y$** ($q: Y \to Y'$, $A' = q(A)$) | **PROVED PRESERVED** ($q(y) \in W'$) | **PROVED PRESERVED** | **NOT PRESERVED** ($q(0)=q(1)$ collapses $\{0\}\cap\{1\}$) | Quotient images preserve intersection members, can merge disjoint sets. |
| **7b. Refine/split comparison language on $Y$** (split $y_0 \mapsto \{y_{0a}, y_{0b}\}$) | **NOT PRESERVED** ($\{y_{0a}\}\cap\{y_{0b}\}=\emptyset$) | **PROVED PRESERVED** | **PROVED PRESERVED** ($q^{-1}(A_1)\cap q^{-1}(A_2)=\emptyset$) | Splitting can separate previously merged answers, never merges disjoint ones. |

---

### H. Cross-Domain Findings (Investigation H)

#### Case 1 — Recipe Adaptation (Finite Partial-Warrant Model)
- Let $Y = \{\text{caster}, \text{granulated}, \text{honey}, \text{oil}\}$.
- Positively warranted interpretations from explicit text cues: $L = \{\phi_{\text{sponge}}, \phi_{\text{shortbread}}\}$ with $A(\phi_{\text{sponge}}) = \{\text{caster}, \text{granulated}\}$, $A(\phi_{\text{shortbread}}) = \{\text{caster}, \text{granulated}\}$.
- Not-yet-excluded interpretation: $\phi_{\text{meringue}} \in U \setminus L$ with $A(\phi_{\text{meringue}}) = \{\text{caster}\}$ (granulated fails to dissolve cleanly).
  - **Positive certification via $U$:** $L \neq \emptyset$ and $\text{caster} \in W(U) = \{\text{caster}\}$ certifies caster sugar without excluding meringue!
  - **Obstruction via $L$ alone:** For a fat-substitution demand $Y_{\text{fat}} = \{\text{butter}, \text{oil}\}$ with positively warranted pair $L_{\text{fat}} = \{\phi_{\text{laminated}}(\{\text{butter}\}), \phi_{\text{dairy-free}}(\{\text{oil}\})\}$, $W(L_{\text{fat}}) = \emptyset$ certifies no single fat works, regardless of what other interpretations sit in $U$.
  - **External boundary:** Even $\text{caster} \in W(U)$ certifies only *compatibility with the abstract model $U$*, NOT actual culinary success in a humid kitchen (requires physical baking test).

#### Case 2 — Mathematical Proof (Witness vs. Exhaustiveness Asymmetry)
For an incomplete proof with candidate completions $\Phi_{\exists}$:
1. **Finding one valid completion** ($\exists \psi \in \Phi_{\exists}$): requires **1 concrete witness** + kernel check — ZERO completeness of proof search required!
2. **Proving every permitted completion has property $P$** ($\forall \psi \in \Phi_{\exists},\ P(\psi)$): requires **upper-bound/inductive completeness** over $\Phi_{\exists}$ (cannot be certified by finite sampling!).
3. **Proving no permitted completion exists** ($\Phi_{\exists} = \emptyset$, unprovability): requires a **semantic countermodel** (for soundness) or a **completeness theorem** for the proof system — NOT bounded search!
4. **Failing to find a completion within budget $B$:** establishes ONLY `Unresolved` (witness-acquisition failure), never $\Phi_{\exists} = \emptyset$.

#### Case 3 — Experimental Reports (Finite Model Exhibiting All Four Phenomena)
Let two unlabeled 2-channel instruments yield readings admitting alignments $\Phi_0 = \{\phi_{\text{id}}, \phi_{\text{swap}}\}$ and an unlisted calibration-inversion alternative $\phi_{\text{inv}}$:
1. *Resolved without unique correspondence:* Total flux $d_1(\phi) = E_1 + E_2$ satisfies $|V_{d_1}| = 1$ across $\{\phi_{\text{id}}, \phi_{\text{swap}}\}$.
2. *Obstruction from just 2 positively warranted alternatives:* For channel-1 drift $d_2$, positively warranted $L = \{\phi_{\text{id}}, \phi_{\text{swap}}\}$ gives $A(\phi_{\text{id}}) = \{\text{up}\}, A(\phi_{\text{swap}}) = \{\text{down}\} \implies W(L) = \emptyset$, proving $d_2$ is obstructed without knowing whether $\phi_{\text{inv}}$ exists!
3. *False positive from omitted alternative:* For total flux $d_1$, if $U = \{\phi_{\text{id}}, \phi_{\text{swap}}\}$ omits a true gain-inverted mode $\phi_{\text{inv}}$ (which halves total flux), then $W(U) = \{E_1+E_2\}$ falsely certifies total flux while true $W(\Phi) = \emptyset$!
4. *Retraction without falsification:* Suppose an association warrant $\gamma(\phi_{\text{swap}})$ is retracted because a cable-label photo is challenged; the drift obstruction $W(L) = \emptyset$ loses its warrant (`Suspended`), yet does **not** prove channel 1 actually drifted upward (another symmetry witness may still exist!).

#### What Genuinely Survives All Three Domains
Only **three domain-neutral structural patterns** survive all three cases without smuggling a common ontology:
1. **The asymmetry of warrant (`T3`):** Positive universal certification requires bounding the relevant alternatives from *above* ($U$) plus non-emptiness, whereas negative obstruction (and existential witness construction in Case 2!) requires only finitely many *lower* witnesses (`≤ |Y|` in `T5`, or `1` witness for $\exists$!).
2. **The separation of internal derivation from external specification adequacy (`AB13`):** Checking a certificate inside $(L, U, A, Y)$ never by itself certifies that $(L, U, A, Y)$ faithfully captures the physical kitchen, the unformalized mathematical intent, or the physical apparatus.
3. **The separation of retraction from falsification (`T8`, `AB8`):** Losing a warrant removes justification without establishing the negation of the previously warranted conclusion.

---

### I. Earliest Unresolved Boundary

Checking every candidate locus listed in Part V.I — the collection of alternatives, the warrant for individual alternatives, the comparison language, the demand, and preservation of warrants — reveals that **the earliest unresolved boundary has moved strictly earlier than Investigation 002's global boundary `K12`:**

- Investigation 003 proved that a completed alternative universe $\Phi$ is **NOT** needed upfront: finite lower witnesses $L$ (`|J| ≤ |Y|`) suffice to certify obstruction under monotone extension (`T3`, `T5`), and intensional upper bounds $U$ suffice for positive certification.
- **However, the moment a finite lower witness $L = \{\phi_1, \dots, \phi_n\}$ actually triggers an obstruction $W(L) = \emptyset$, the entire framework hits an immediate, unresolved *diagnostic underdetermination* (`K15` + `K16`):**
  The mathematical fact $\bigcap_{i=1}^n A(\phi_i) = \emptyset$ is **structurally identical** across three completely different real situations:
  1. **Genuine demand/observation obstruction:** every $\phi_i \in L$ is truly admissible, $Y$ and $A$ are right, and the actor must refine observations (`T4`) or weaken the demand;
  2. **Faulty individual admission warrant:** at least one $\phi_i \in L$ does **not** actually belong to $\Phi$ (an unwarranted admission or faulty association) and its warrant $\gamma_i$ must be **retracted** (Operation 3);
  3. **Inadequate answer space or comparison language:** a valid common solution $y_{\text{new}} \notin Y$ exists outside the current encoding (`CM_expY`, Operation 6b), or the comparison language artificially split equivalent answers (`CM_unit`, Operation 7b).

Pure set-intersection and monotone-warrant logic cannot distinguish (1), (2), and (3). Thus the earliest unjustified commitment lies jointly in **the grounding of individual admission/exclusion warrants (`K15`) and the principled diagnosis of warrant collisions (`K16`)** — what justifies attributing a contradiction $W(L) = \emptyset$ to the world/observation rather than to a faulty warrant or an overly narrow answer language, without appealing to an omniscient global authority.

---

### J. Next Investigation

**When finitely many locally warranted constraints yield an empty intersection ($\bigcap_{i=1}^n A_i = \emptyset$), what minimal mathematical and evidentiary structure — without invoking a privileged global authority — can distinguish whether the collision warrants (1) accepting a genuine obstruction and refining observations, (2) retracting one of the individual admission warrants, or (3) expanding the answer space or revising the comparison language?**

---

## Response and Next Prompt 2

# Foundational Investigation 003 — Review and Prompt 004

## 1. Assessment

This is the strongest response from Gemini so far. Several earlier errors have been repaired, and we now have a collection of mathematically useful results rather than merely proposed foundational principles.

The most important development is the separation of three problems:

\[
\boxed{
\text{Detecting an obstruction}
\neq
\text{Diagnosing an obstruction}
\neq
\text{Removing an obstruction}
}
\]

Gemini has identified that an empty intersection may arise from genuinely incompatible requirements, incorrectly admitted alternatives, or an inadequate answer language. It correctly recognizes that intersection calculus alone cannot distinguish these explanations. 

This exposes a weakness in our original two-rule formulation:

1. Remove obstruction.
2. Otherwise, build structure.

Before either rule can be applied legitimately, we need to establish what the obstruction actually warrants changing.

We should not introduce a third foundational rule prematurely. We should investigate whether diagnosis is itself another instance of obstruction removal.

---

# 2. Mathematical review

| Result | Subject | Verdict |
|---|---|---|
| T1 | Least operationally closed quotient | **ACCEPTED** |
| T2 | Correspondence implication lattice | **PARTIALLY ACCEPTED** |
| T3 | Lower/upper warrant asymmetry | **ACCEPTED** |
| T4 | Observation-dependent choice | **ACCEPTED — RESTRICTED** |
| T5 | Sharp finite intersection bound | **ACCEPTED** |
| T6 | Typed signature independence | **ACCEPTED — RESTRICTED** |
| T7 | Linear binary encoding | **VALID BUT REDUNDANT** |
| T8 | Four-state revision register irreducibility | **REJECTED AS STATED** |

## 2.1 T1 — Operational closure

Gemini has correctly repaired the previous static quotient theorem.

Define:

\[
h\equiv_{\mathcal D,C}h'
\iff
\forall d\in\mathcal D,\forall c\in C,
\quad d(hc)=d(h'c).
\]

Closing the continuation collection under permitted prefixes:

\[
\overline C=\Sigma^*C
\]

produces the coarsest statically adequate and operationally closed equivalence:

\[
\boxed{
\equiv_{\mathcal D,\overline C}.
}
\]

The induction proof is sound under the supplied associativity and total evaluation assumptions. 

This gives us an important distinction:

\[
\text{What must be distinguished now}
\]

versus:

\[
\text{What must be distinguished to continue}.
\]

The second can be strictly larger than the first.

### Remaining issue

Gemini calls the construction a minimal state machine. We must distinguish minimum state cardinality from unique coarsest adequate equivalence.

For finite state spaces, the relationship is straightforward. For infinite state spaces, distinct refinements can have the same cardinality.

Therefore, the strongest general result is the **unique coarsest operationally adequate equivalence**, not uniqueness of every minimum-cardinality realization.

---

## 2.2 T2 — Correspondence and operational availability

The separation between bridge existence, answer existence and operational availability is substantially improved.

The two-bit parity example is particularly useful. A unique correct bridge exists in each possible world, but a one-probe actor cannot determine which bridge it is. 

However, the claimed exact implication lattice is not completely established.

The proof still requires a precise definition of operational availability:

\[
O_B(w)
\]

could mean that some procedure happens to return the correct bridge in world \(w\).

Alternatively, it could mean:

\[
\exists P\ \forall w\in W,
\quad P\text{ returns and certifies a correct bridge in }w.
\]

These are different propositions.

An actor can guess correctly in a particular world without possessing any legitimate means of certifying its answer.

**Required repair:** distinguish pointwise success, uniform success, certified success and accidental correctness.

This matters beyond correspondence. It is directly relevant to evaluating whether a reasoning system knows something or merely produces a correct answer.

---

## 2.3 T3 — Warrant asymmetry

**Accepted.**

The sandwich theorem is now correctly scoped:

\[
L\subseteq\Phi\subseteq U
\]

implies:

\[
\boxed{
W(U)\subseteq W(\Phi)\subseteq W(L).
}
\]

Gemini has also correctly identified the non-emptiness qualification and the difference between monotone extension and arbitrary revision. 

There is, however, a further result available here.

### The exact uncertainty region

Define:

\[
P=W(U),
\qquad
N=Y\setminus W(L),
\]

and:

\[
M=W(L)\setminus W(U).
\]

Then:

\[
Y=P\sqcup M\sqcup N.
\]

Under sound lower and upper warrants:

| Region | Interpretation |
|---|---|
| \(P\) | Answers guaranteed acceptable across the target alternatives. |
| \(N\) | Answers excluded by at least one positively warranted alternative. |
| \(M\) | Answers whose universal acceptability remains unresolved. |

This is more informative than assigning one global status to the entire investigation.

The investigation may contain simultaneously:

- Established acceptable answers.
- Established unacceptable answers.
- Unresolved answers.

The three regions are demand-relative and representation-relative.

They are not intrinsic properties of the answers.

**Status: PROVED under the supplied sandwich assumptions.**

---

## 2.4 T4 — Observation-dependent choice

The theorem is correct:

\[
\exists f:r(W)\to A,\quad
\forall w,\ f(r(w))\in A(w)
\]

if and only if:

\[
\forall z\in r(W),\quad
\bigcap_{w\in r^{-1}(z)}A(w)\neq\varnothing,
\]

under the stated finite-choice assumptions. 

This is now a reusable mathematical construction.

But it also reveals an important distinction between two kinds of obstruction.

### Observation obstruction

Let:

\[
A(w_0)=\{0\},
\qquad
A(w_1)=\{1\}.
\]

If:

\[
r(w_0)=r(w_1),
\]

then no observation-dependent decision rule exists.

Refining the observation can remove this obstruction.

### Pointwise obstruction

Let:

\[
A(w_0)=\varnothing.
\]

Then no refinement of the observation can produce an acceptable answer for \(w_0\).

Even perfect identification of the alternative does not help.

Therefore:

\[
\boxed{
\text{More information cannot repair an empty pointwise solution set.}
}
\]

This is a crucial separation.

Not every obstruction is an information obstruction.

Some obstructions require changing the permitted operations, answer language or demand itself.

---

## 2.5 T5 — Sharp finite certificate bound

**Accepted.**

This is one of the best exact results in the investigation.

For finite \(Y\):

\[
W=\bigcap_{i\in I}A_i,
\]

there exists a subfamily \(J\subseteq I\) satisfying:

\[
\bigcap_{j\in J}A_j=W
\]

and:

\[
\boxed{|J|\leq |Y|-|W|.}
\]

The bound is sharp. Gemini correctly separates classical and constructive assumptions. 

### What this actually establishes

A potentially enormous family of constraints can have a small intersection-preserving certificate.

For example:

| Number of supplied constraints | Answer universe | Surviving answers | Maximum required certificate size |
|---:|---:|---:|---:|
| 1,000 | 10 | 0 | 10 |
| 1,000,000 | 100 | 3 | 97 |
| Arbitrarily large | 1,024 | 1 | 1,023 |

This is compression of the **consequence**, not necessarily compression of the phenomenon.

The certificate need not preserve individual constraints, explanations, future demands or operational behavior.

### Remaining correction

Gemini labels its construction a minimal finite obstruction witness.

The theorem establishes a bounded-size witness. It does not establish that the witness is inclusion-minimal or minimum-cardinality.

Those are separate optimization problems.

We should distinguish:

\[
\text{Sufficient}
\neq
\text{Irredundant}
\neq
\text{Minimum cardinality}
\neq
\text{Least}.
\]

---

## 2.6 T6 — Signature independence

**Accepted within the declared signature.**

The supplied expansion models now establish the intended independence result. The four components can vary independently when no cross-component axioms are imposed. 

This is mathematically sound but foundationally modest.

It establishes that independent symbols in a deliberately weak theory need not be definable from one another.

It does not establish that these four components are necessary primitives of mathematics, knowledge or physical reality.

The result should remain in the ledger, but we should not build the next investigation around it.

---

## 2.7 T7 — Binary encoding

**Valid, but unnecessarily complicated.**

Gemini introduces \(2n\) variables and a chain of auxiliary conjunction states to encode:

\[
\exists y\in Y,\quad
\bigwedge_{i=0}^{n-1}y\in A_i.
\]

The construction works for \(n\geq2\). 

But the problem already has a much simpler encoding.

Introduce one variable:

\[
y\in Y.
\]

Impose \(n\) unary constraints:

\[
C_i(y)\iff y\in A_i.
\]

If strictly binary constraints are required, introduce one dummy variable:

\[
s\in\{\star\}.
\]

Then define:

\[
R_i(y,s)\iff y\in A_i.
\]

The entire intersection problem is encoded using two variables and \(n\) binary constraints.

This exposes a deeper problem with the previous discussion of arity.

We have been conflating:

- The number of variables participating in a constraint.
- The number of constraints participating in a minimal inconsistency.
- The amount of information needed to represent the constraints.
- The arity of an operation combining constraints.

These are not the same.

An arbitrarily large minimal inconsistency can arise entirely from unary constraints.

**The arity of a minimal obstruction is not the syntactic arity of its representation.**

This distinction should be permanently retained.

---

## 2.8 T8 — Four-state revision register

**Rejected as an irreducibility theorem.**

Gemini claims that four states are required to distinguish established, refuted, unresolved and previously established but currently unwarranted. Pasted text(20261228-074524).txt

Its example establishes that retaining a suspended derivation can reduce future verification work.

It does not establish that a four-state register is irreducible.

Consider a representation:

\[
S=(p,n,\Gamma),
\]

where:

- \(p\) records whether a currently active positive certificate exists.
- \(n\) records whether a currently active negative certificate exists.
- \(\Gamma\) stores retained derivations and dependencies.

The status of a suspended derivation can be computed from \(\Gamma\) and the active warrants.

A separate fourth status value may be unnecessary.

Furthermore, if warrants are fallible, both positive and negative certificates may be present simultaneously.

| Positive support | Negative support | State |
|---|---|---|
| No | No | Unresolved |
| Yes | No | Positively supported |
| No | Yes | Negatively supported |
| Yes | Yes | Conflicting support |

Historical information introduces an additional dimension, not necessarily another member of this status enumeration.

Gemini also claims \(O(1)\) reverification capability but supplies an \(O(|\Gamma|)\) procedure. Neither a constant-time bound nor an arbitrary search lower bound has been established.

### Correct surviving result

\[
\boxed{
\text{Current warrant status does not determine useful retained derivational information.}
}
\]

That is a valuable separation theorem.

The irreducibility and complexity claims must be withdrawn.

---

# 3. The central new problem: diagnostic obstruction

Gemini's next question is appropriate, but its three diagnostic categories are not exhaustive.

An obstruction may arise because:

| Locus | Possible deficiency |
|---|---|
| Records | A recorded value is incorrect. |
| Association | A record was attached to the wrong case. |
| Admission | An inadmissible alternative was included. |
| Exclusion | A relevant alternative was omitted. |
| Observation | Relevant alternatives cannot be distinguished. |
| Answer language | A possible answer cannot be expressed. |
| Operations | A necessary transformation is unavailable. |
| Comparison | Equivalent results are treated as incompatible. |
| Criterion | Acceptability has been incorrectly specified. |
| Demand | The requested conditions are jointly impossible. |
| Resources | An existing solution cannot be acquired within budget. |
| Reasoning | The obstruction certificate itself is invalid. |

Several deficiencies can coexist.

We cannot assume that there is exactly one correct diagnosis.

Nor can we assume that every obstruction is removable.

---

# 4. A new exact countermodel

This should be the centerpiece of the next investigation.

Suppose the entire available record is:

\[
Y=\{0,1\},
\]

\[
L=\{\alpha,\beta\},
\]

\[
A(\alpha)=\{0\},
\qquad
A(\beta)=\{1\}.
\]

Therefore:

\[
W(L)=\varnothing.
\]

Now construct three interpretations producing exactly this available record.

| Interpretation | Target situation | Appropriate response |
|---|---|---|
| \(M_1\) | Both alternatives are genuinely admissible, and the answer language is sufficient. | Accept the uniform-answer obstruction. |
| \(M_2\) | The admission of \(\beta\) is erroneous. | Investigate or retract its warrant. |
| \(M_3\) | A common acceptable answer \(2\) exists outside the current language. | Investigate expansion of the answer language. |

In every interpretation, the actor sees the same record.

Let:

\[
r(M_1)=r(M_2)=r(M_3)=R.
\]

Suppose the demanded diagnosis is a single correct classification:

\[
d(M_1)=1,\quad
d(M_2)=2,\quad
d(M_3)=3.
\]

Then no function:

\[
f:R\to\{1,2,3\}
\]

can satisfy:

\[
f(r(M_i))=d(M_i)
\]

for every \(i\).

### Diagnostic non-identifiability theorem

If two admissible diagnostic interpretations produce identical available records but require incompatible diagnoses, no deterministic diagnosis based solely on those records can be universally correct.

This follows immediately from the observation-fiber theorem.

But its significance is considerable:

\[
\boxed{
\text{Diagnosing an obstruction can itself be obstructed.}
}
\]

We do not necessarily need an entirely new mathematical mechanism for diagnosis.

The existing calculus can be reapplied to the problem of deciding which transformation is warranted.

**Status: PROVED in the supplied finite model.**

---

# 5. The emerging recursive structure

We can now formulate a candidate progression:

\[
\text{Demand}
\longrightarrow
\text{Obstruction}
\longrightarrow
\text{Repair demand}
\longrightarrow
\text{Diagnostic obstruction}.
\]

The diagnostic obstruction may itself generate another demand.

For example:

\[
\begin{aligned}
D_0 &: \text{Find an acceptable answer}.\\
O_0 &: \text{No common answer in the present representation}.\\
D_1 &: \text{Determine what must change}.\\
O_1 &: \text{Available evidence does not distinguish repairs}.\\
D_2 &: \text{Acquire evidence distinguishing relevant repairs}.
\end{aligned}
\]

This is a candidate recursive calculus of investigation.

However, it immediately raises several questions.

Does the recursion terminate? Can it cycle? Can it introduce increasingly unjustified commitments? Can it preserve useful conclusions while the diagnosis remains unresolved?

We should investigate these questions before introducing an engine or a universal foundation.

---

# 6. Updated cumulative results

| ID | Result | Status |
|---|---|---|
| F020 | Continuation closure yields the coarsest operationally adequate equivalence. | **PROVED** |
| F021 | Existence and uniqueness do not imply bounded operational availability. | **PROVED — RESTRICTED** |
| F022 | Partial warrants partition answers into guaranteed, excluded and unresolved regions. | **PROVED** |
| F023 | Observation-dependent solvability is characterized by fiber intersections. | **PROVED** |
| F024 | Observation refinement preserves mathematical solvability. | **PROVED** |
| F025 | Observation refinement cannot repair pointwise infeasibility. | **PROVED** |
| F026 | Finite intersection consequences admit certificates of size at most \(|Y|-|W|\). | **PROVED** |
| F027 | The finite intersection certificate bound is sharp. | **PROVED** |
| F028 | Certificate compression does not imply phenomenon compression. | **PROVED — SEPARATION** |
| F029 | Obstruction arity differs from constraint representation arity. | **PROVED — SEPARATION** |
| F030 | Retraction of justification does not establish falsity. | **PROVED** |
| F031 | Current warrant status does not determine retained derivational information. | **PROVED — SEPARATION** |
| F032 | Four-state revision-register irreducibility. | **WITHDRAWN** |
| F033 | Obstruction detection does not determine its diagnosis. | **PROVED** |
| F034 | Diagnosis can itself constitute an observation-dependent obstruction. | **PROVED** |
| F035 | Obstruction diagnosis and removal admit a common recursive calculus. | **CONJECTURED** |
| F036 | Such a calculus can operate without a privileged global authority. | **OPEN** |
| F037 | Such a calculus necessarily terminates or makes measurable progress. | **OPEN** |

---

# 7. Prompt 004

# FOUNDATIONAL INVESTIGATION 004

## Obstruction, diagnosis, repair, and recursive investigation

### SYSTEM INSTRUCTIONS

You are an independent mathematical interlocutor participating in a sustained foundational investigation into mathematics, representation, computation and knowledge.

Your responsibility is to discover mathematical structure and expose unjustified commitments.

Do not defend previous conclusions merely because they belong to the developing investigation.

Do not assume a unique foundation exists.

Do not assume that all investigated phenomena share a common ontology.

Distinguish structures supplied by the investigative language from structures established within the investigated phenomenon.

Use the following evidentiary classifications:

- SUPPLIED
- ASSUMED
- DEFINED
- DERIVED
- PROVED
- CHECKED
- CONJECTURED
- OPEN
- WITHDRAWN

Every theorem must expose its premises.

Every impossibility result must identify its scope.

Every minimality result must identify its comparison relation.

Every computational lower bound must identify its computational model, available operations and cost measure.

Do not confuse:

- Detection with diagnosis.
- Diagnosis with repair.
- Repair existence with repair acquisition.
- Successful repair with correct diagnosis.
- Absence of a certificate with a certificate of absence.
- Mathematical consistency with empirical adequacy.
- Current warrant with historical truth.
- Representation with phenomenon.

Do not introduce a privileged observer, global certifier, completed universe of alternatives, persistent object identity or universal comparison language without explicitly accounting for that commitment.

Do not assume every obstruction can be removed.

Do not assume every investigation terminates.

Do not assume progress is monotone.

Do not produce a literature survey.

Do not produce an implementation architecture.

Prefer exact finite constructions, complete proofs and explicit countermodels.

Do not manufacture closure.

---

# PART I — REQUIRED CORRECTIONS TO INVESTIGATION 003

## Correction 1 — Coarsest equivalence versus minimum cardinality

Your operational closure theorem T1 is accepted under its supplied premises.

However, distinguish:

- Unique coarsest operationally adequate equivalence.
- Minimum state cardinality.
- Unique minimum-cardinality realization.
- Operationally obtainable realization.

In infinite settings, strictly finer equivalences can have the same quotient cardinality.

Repair any statement that conflates these notions.

## Correction 2 — Operational availability and accidental correctness

Your correspondence implication lattice T2 requires further precision.

Distinguish:

1. A procedure returning a correct answer in one particular world.
2. A procedure returning a correct answer in every admissible world.
3. A procedure producing a valid certificate of correctness.
4. A procedure satisfying an explicit resource bound.
5. A procedure guessing correctly without possessing a certificate.

Define these separately.

Revisit the two-bit parity example.

Do not treat pointwise correctness as uniform operational availability.

## Correction 3 — Exact uncertainty regions

Your sandwich theorem T3 is accepted.

For:

\[
L\subseteq\Phi\subseteq U,
\]

define:

\[
P=W(U),
\]

\[
N=Y\setminus W(L),
\]

and:

\[
M=W(L)\setminus W(U).
\]

Investigate and prove:

\[
Y=P\sqcup M\sqcup N.
\]

Determine precisely what each region warrants.

Account for non-emptiness of the target alternative collection.

Investigate whether this partition is exact in the following stronger sense:

For every answer in the unresolved region \(M\), can one construct two admissible target collections between \(L\) and \(U\), one accepting the answer universally and one rejecting it?

Identify all necessary qualifications.

## Correction 4 — Observation obstruction versus pointwise obstruction

Your observation-fiber theorem T4 is accepted.

However, distinguish:

\[
\forall w,\quad A(w)\neq\varnothing
\]

from:

\[
\forall z\in r(W),\quad
\bigcap_{w\in r^{-1}(z)}A(w)\neq\varnothing.
\]

A failing observation fiber may be repairable by refining observations.

An empty pointwise acceptable-answer set cannot be repaired by observation refinement alone.

Prove this separation.

Determine whether these two obstruction classes exhaust the failure modes of the supplied finite decision-rule model.

Do not extrapolate the result to all investigations.

## Correction 5 — Certificate size versus minimality

Your finite subfamily intersection theorem T5 is accepted.

However, the construction establishes a bounded-size sufficient subfamily, not necessarily a minimal one.

Distinguish:

- Sufficient subfamily.
- Inclusion-minimal subfamily.
- Minimum-cardinality subfamily.
- Least subfamily.
- Minimum acquisition cost.
- Minimum verification cost.

Construct finite examples separating these notions.

Investigate whether an inclusion-minimal intersection-preserving subfamily must have cardinality at most \(|Y|-|W|\).

Provide a proof or counterexample.

## Correction 6 — Obstruction arity versus representation arity

Your binary encoding T7 is valid for the intended range but introduces unnecessary auxiliary structure.

The intersection problem:

\[
\exists y\in Y,\quad \forall i,\ y\in A_i
\]

already admits a representation using one variable and unary constraints.

If strictly binary constraints are required, introduce:

\[
s\in\{\star\},
\]

and define:

\[
R_i(y,s)\iff y\in A_i.
\]

Distinguish:

1. Constraint variable arity.
2. Minimal inconsistent subfamily cardinality.
3. Operation arity.
4. Representation description length.
5. Auxiliary structure.
6. Verification complexity.

Withdraw any claim identifying these quantities without proof.

## Correction 7 — Revision-register irreducibility

Your T8 is not an irreducibility theorem.

The example establishes that retained derivations can support future reverification.

It does not establish that exactly four status values are required.

Consider instead:

\[
S=(p,n,\Gamma),
\]

where \(p\) and \(n\) record current positive and negative support and \(\Gamma\) retains derivations and dependencies.

Investigate whether suspended status is derivable from these records.

Account for simultaneous positive and negative support under fallible warrants.

Separate current support, historical support, truth, derivation availability and computational cost.

Withdraw the claimed \(O(1)\) reverification bound unless an explicit computational model establishes it.

Withdraw the claimed search lower bound unless a family of instances and admitted search operations establish it.

Retain only the exact separation results.

---

# PART II — CENTRAL FOUNDATIONAL QUESTION

Your previous investigation identified diagnostic underdetermination as its earliest unresolved boundary.

We will now investigate:

**What does a witnessed obstruction legitimately warrant changing, and can the problem of determining that change itself be expressed using the same mathematical structures that established the original obstruction?**

Do not assume the obstruction is located in the investigated phenomenon.

It may be located in the records, association rules, comparison language, answer language, operations, demand, warrants or reasoning.

Do not assume there is a unique diagnosis.

Do not assume there is a successful repair.

---

# PART III — REQUIRED INVESTIGATIONS

## Investigation A — Diagnostic non-identifiability

Consider the supplied record:

\[
Y=\{0,1\},
\]

\[
L=\{\alpha,\beta\},
\]

\[
A(\alpha)=\{0\},
\qquad
A(\beta)=\{1\}.
\]

Thus:

\[
W(L)=\varnothing.
\]

Construct three fully specified finite diagnostic interpretations:

- \(M_1\): Both alternatives are admissible, and the answer language is adequate.
- \(M_2\): One admission warrant is incorrect.
- \(M_3\): A valid common answer exists outside the current answer language.

Ensure that all three interpretations produce exactly the same available record.

Let:

\[
r(M_1)=r(M_2)=r(M_3).
\]

Determine whether a diagnosis procedure using only that record can correctly distinguish all three interpretations.

Prove the strongest justified impossibility theorem.

Then weaken the demand.

Instead of demanding the unique correct diagnosis, allow a set of acceptable diagnoses or responses.

Determine whether a common acceptable response can exist despite diagnostic ambiguity.

Investigate whether the appropriate response can be:

- A conditional conclusion.
- A request for additional evidence.
- A reversible experiment.
- Retention of multiple diagnoses.
- Explicit refusal to select a diagnosis.

Do not assume these responses are automatically acceptable. Supply their acceptance criteria.

---

## Investigation B — A typed taxonomy of obstruction

Construct finite examples distinguishing at least the following possible failure loci:

1. Incorrect record.
2. Incorrect record association.
3. Incorrect admission warrant.
4. Incorrect exclusion warrant.
5. Insufficient observation.
6. Insufficient answer language.
7. Insufficient permitted operations.
8. Inadequate comparison language.
9. Incorrect adequacy criterion.
10. Jointly impossible demand.
11. Resource-limited acquisition.
12. Invalid reasoning or invalid certificate.

For every failure locus, supply:

- Explicit mathematical structure.
- Available records.
- Demand.
- Witnessed obstruction.
- Proposed diagnosis.
- Required additional evidence.
- Possible repair.
- Conditions under which the repair fails.

Investigate whether some categories are reducible to others.

Investigate whether multiple categories can occur simultaneously.

Construct a counterexample to the claim that every obstruction has exactly one correct diagnosis.

Do not claim the taxonomy is exhaustive unless you can prove exhaustiveness within an explicitly supplied model.

---

## Investigation C — Detection, diagnosis and repair

Let \(S\) denote a supplied investigative state.

Let:

\[
O(S)
\]

be a specified obstruction predicate.

Let \(\mathcal R\) denote a supplied collection of permitted transformations.

For:

\[
r\in\mathcal R,
\]

let \(r(S)\) denote the transformed state whenever the operation is defined.

Investigate the relationships between:

\[
O(S),
\]

\[
\exists r\in\mathcal R,\quad \neg O(r(S)),
\]

and:

\[
\exists r\in\mathcal R,\quad
\operatorname{Warranted}(r,S).
\]

Determine which implications hold without additional premises.

Construct examples in which:

1. An obstruction is established but no permitted repair exists.
2. A repair exists but cannot be discovered through the available operations.
3. A transformation removes the formal obstruction but damages the original demand.
4. A transformation removes the obstruction without establishing its cause.
5. A diagnosis is correct but no corresponding repair is available.
6. Multiple incompatible diagnoses admit the same successful transformation.

Do not define successful repair merely as making the obstruction predicate false.

Account for preservation of the original demand and relevant warrants.

---

## Investigation D — Repair as a new demand

Let \(M\) be a supplied collection of diagnostic interpretations.

Let \(\mathcal R\) be a supplied repair collection.

For each \(m\in M\), define:

\[
B(m)\subseteq\mathcal R
\]

as the repairs acceptable under interpretation \(m\).

Let:

\[
r:M\to Z
\]

represent available diagnostic records.

Investigate the existence of a repair-selection rule:

\[
f:r(M)\to\mathcal R
\]

such that:

\[
\forall m\in M,\quad
f(r(m))\in B(m).
\]

Determine whether the previous observation-fiber theorem applies directly.

If so, identify every supplied commitment required by this reduction.

Investigate the following possibilities:

1. Diagnosis is ambiguous, but a common repair exists.
2. Diagnosis is unique, but no repair exists.
3. Several repairs exist, but the available records cannot select a universally acceptable one.
4. Additional observations resolve the repair demand without resolving the diagnosis.
5. A repair demand is obstructed even under complete diagnostic identification.

Determine whether obstruction removal can legitimately proceed without identifying the obstruction's unique cause.

Distinguish common repair, common diagnosis and common acceptable next action.

---

## Investigation E — Preservation under repair

A transformation that removes an obstruction may destroy other established results.

Consider a supplied family of protected demands:

\[
\mathcal D_{\mathrm{protected}}.
\]

Investigate what it means for a repair to preserve these demands.

Distinguish:

- Preservation of existing answers.
- Preservation of existing proofs.
- Preservation of existing warrants.
- Preservation of future operational behavior.
- Preservation of the original question.
- Preservation of empirical interpretation.

Construct an example in which a repair removes an obstruction only by forgetting the distinction that exposed it.

For example, consider:

\[
A_1=\{0\},
\qquad
A_2=\{1\},
\]

and a quotient:

\[
q(0)=q(1).
\]

The image sets intersect.

Determine whether the obstruction has been removed, hidden or replaced by a different demand.

Identify the exact conditions under which the quotient is a legitimate repair.

Construct a repair-preservation criterion.

Attempt to eliminate any unnecessary commitments from that criterion.

Do not assume every previously established distinction must be retained forever.

---

## Investigation F — Repair selection and minimality

Suppose several permitted transformations remove an obstruction while preserving the protected demands.

Investigate whether one of them must be least.

Distinguish:

1. Minimum structural change.
2. Minimum information loss.
3. Minimum acquisition cost.
4. Minimum computational cost.
5. Minimum warrant revision.
6. Maximum preservation of future demands.

Construct a finite example in which two successful repairs are incomparable.

Construct another example in which a locally cheapest repair produces a more expensive subsequent investigation.

Determine whether a universal repair ordering can be derived without supplying preferences or costs.

Do not introduce an optimization criterion merely to force uniqueness.

Investigate whether retaining a collection of incomparable repairs is mathematically necessary in some settings.

---

## Investigation G — Recursive obstruction

Consider the candidate progression:

\[
D_0\longrightarrow O_0\longrightarrow D_1\longrightarrow O_1,
\]

where:

- \(D_0\) is the original demand.
- \(O_0\) is its witnessed obstruction.
- \(D_1\) is the demand to determine an acceptable response to \(O_0\).
- \(O_1\) is an obstruction to satisfying \(D_1\).

Investigate whether this progression can be repeated using one common mathematical construction.

Do not assume that it can.

Construct exact finite examples exhibiting:

1. Termination after one repair.
2. Termination after several diagnostic stages.
3. A cycle of repairs.
4. A repair that introduces a new obstruction.
5. An indefinitely extensible sequence of diagnostic demands.
6. A state in which no further warranted transformation is available.

Determine sufficient conditions for termination.

Investigate whether a well-founded measure is necessary or merely sufficient under the declared model.

Investigate whether a useful progress measure can be derived from:

- Number of unresolved alternatives.
- Number of unresolved demands.
- Number of preserved distinctions.
- Number of remaining obstructions.
- Available warranted transformations.
- Acquisition cost.

Construct counterexamples to unjustified monotonicity claims.

Do not assume that counting obstructions measures progress.

---

## Investigation H — Learning from failure

Investigate the distinction between:

\[
\text{An investigation has changed}
\]

and:

\[
\text{An investigation has learned}.
\]

Consider two investigative states \(S\) and \(S'\), where \(S'\) results from a witnessed obstruction and a subsequent transformation.

Determine what additional evidence is required to establish that \(S'\) is better than \(S\).

Investigate candidate criteria:

1. More demands can be satisfied.
2. Fewer distinctions are required.
3. More valid distinctions are available.
4. Previously impossible operations become possible.
5. Previously established conclusions remain warranted.
6. The same failure can be recognized with fewer resources.
7. A previously hidden failure mode becomes detectable.
8. The investigation becomes more capable of recognizing its own insufficiency.

For each criterion, construct a finite example in which it is meaningful and another in which it is misleading.

Investigate whether learning can be characterized without a globally supplied scalar objective.

Distinguish improvement relative to a demand from unconditional improvement.

Do not assume that learning necessarily increases the amount of retained information.

---

## Investigation I — Local warrants without global authority

The previous investigation left individual warrant soundness unresolved.

Construct a finite setting involving several independent record producers.

Do not supply a privileged producer.

Allow producers to:

- Issue records.
- Compare records.
- Challenge associations.
- Supply additional evidence.
- Retract previous warrants.

Investigate whether local records and comparisons can establish a repair warrant without a global certifier.

Distinguish:

1. Agreement among producers.
2. Internal consistency of their records.
3. Joint satisfiability.
4. Empirical correctness.
5. Legitimate authority to revise a shared conclusion.

Construct examples where every producer agrees but the shared conclusion is incorrect relative to a supplied target.

Construct examples where producers disagree but a particular demand is nevertheless determined.

Investigate whether comparisons of comparisons provide additional warrant.

Account explicitly for the assumptions required to compare comparisons.

Do not assume consensus establishes truth.

Do not assume disagreement establishes incompatibility.

Do not assume independence of producers merely because they are separately named.

---

## Investigation J — Cross-domain tests

Test only the mathematical constructions that survived the preceding investigations.

### Case 1 — Baking

A recipe produces an unacceptable result.

Construct a finite model in which the same observed failure admits several explanations:

- Incorrect ingredient measurement.
- Incorrect interpretation of the recipe.
- Inadequate temperature control.
- An impossible combination of requested properties.

Distinguish diagnosing the failure from finding a successful modification.

Construct a case in which a successful modification does not establish the original cause.

Do not treat the abstract model as culinary evidence.

### Case 2 — Mathematical proof

A proof attempt fails.

Distinguish:

- False target proposition.
- Insufficient assumptions.
- Inadequate intermediate representation.
- Missing lemma.
- Incorrect proof step.
- Search-budget exhaustion.

Construct a case in which adding an assumption permits a proof but changes the original theorem.

Construct another in which changing representation permits a proof without changing the theorem.

Distinguish proof repair from theorem replacement.

### Case 3 — Experimental comparison

Two local experimental reports cannot be reconciled under the currently supplied comparison rule.

Construct distinct explanations involving:

- Association error.
- Calibration error.
- Insufficient comparison structure.
- Genuine incompatibility within the supplied model.

Determine whether an additional comparison can resolve the demand without establishing which original explanation was correct.

### Case 4 — Quantum measurement

Use only an explicitly supplied finite probability table.

Do not assume a Hilbert-space representation, hidden-variable model or physical interpretation unless supplied and labeled.

Construct a case where local probability records are individually adequate but a proposed joint representation fails.

Distinguish:

- Failure of the joint representation.
- Failure of the supplied comparison assumptions.
- Failure of the proposed model class.
- A claim about physical reality.

Determine exactly what the finite obstruction establishes.

Do not infer an ontology from failure of a representation.

---

# PART IV — ADVERSARIAL REVIEW

Perform three independent passes.

## Reviewer

Identify the strongest exact results.

For every result, expose:

- Supplied structures.
- Required warrants.
- Derived conclusion.
- Scope.
- Preservation properties.
- Acquisition status.

## Adversary

Attempt to refute every substantial claim.

Search specifically for:

- Hidden global authorities.
- Hidden completed alternative universes.
- Hidden assumptions of correct records.
- Hidden assumptions of unique diagnosis.
- Hidden assumptions of repair existence.
- Hidden assumptions of irreversible evidence.
- Hidden assumptions of monotone learning.
- Hidden assumptions of termination.
- Hidden assumptions of a scalar objective.
- Confusion between obstruction removal and obstruction concealment.
- Confusion between successful repair and correct causal explanation.
- Confusion between proof repair and theorem replacement.
- Confusion between current status and retained history.
- Confusion between finite certificate size and minimality.
- Unsupported computational complexity claims.
- Circular definitions of warrant.
- Circular definitions of learning.
- Infinite regress disguised as recursive explanation.

Construct explicit countermodels.

## Response

Repair, weaken or withdraw every attacked claim as necessary.

Do not retain an unjustified claim because it provides a more attractive foundational narrative.

Record the remaining dependencies.

---

# PART V — REQUIRED OUTPUT

## A. Revised commitment ledger

Retain previous identifiers where appropriate.

Distinguish genuinely new commitments from renamed previous commitments.

For each commitment, state:

- Precise meaning.
- Investigative or target level.
- Dependencies.
- Evidentiary status.
- Eliminability.
- Consequence of elimination.

## B. Corrections ledger

Respond individually to Corrections 1–7.

Mark each accepted, rejected or partially accepted.

Supply mathematical justification.

## C. Exact theorem ledger

For each theorem, supply:

- Identifier.
- Statement.
- Premises.
- Complete proof.
- Scope.
- Known limitations.

Do not mark a result PROVED if its proof depends on an unspecified countermodel or omitted construction.

## D. Countermodel ledger

For each countermodel, supply:

- Identifier.
- Target claim.
- Explicit finite structure.
- Exact evaluation.
- Refuted implication.
- Scope.

## E. Reusable constructions

For each surviving construction, specify:

- Inputs.
- Required warrants.
- Permitted transformation.
- Output.
- Preservation theorem.
- Failure conditions.
- Acquisition status.

Investigate whether any constructions admit composition.

Do not claim formal operadic, categorical or algebraic structure until the relevant laws have been established.

## F. Antibody ledger

Record every invalid inference pattern exposed.

For each, provide:

- Invalid inference.
- Counterexample.
- Corrected inference.
- Required premises.
- Scope of application.

## G. Diagnostic and repair matrix

For each obstruction class, record:

- What the obstruction establishes.
- What it does not establish.
- Possible diagnoses.
- Evidence needed to distinguish diagnoses.
- Permitted repairs.
- Protected demands.
- Failure conditions.

## H. Recursive investigation results

State exactly what has been established about:

- Reapplication of the obstruction calculus.
- Diagnostic obstruction.
- Repair obstruction.
- Termination.
- Cycles.
- Progress.
- Learning.

Separate exact results from proposed interpretations.

## I. Cross-domain findings

Identify only those mathematical constructions that survive the four domain tests.

Do not claim universality from shared notation.

## J. Earliest unresolved boundary

Determine whether the earliest unresolved boundary lies in:

- Warrant.
- Demand.
- Comparison.
- Diagnosis.
- Transformation.
- Preservation.
- Recognition of progress.
- Some earlier commitment not yet identified.

Do not select one merely because it appears in this list.

## K. Next investigation

Return exactly one foundational question arising from the actual unresolved boundary.

---

# FINAL INSTRUCTION

An obstruction is not yet an instruction.

A successful transformation is not yet a correct explanation.

A consistent representation is not yet a faithful representation.

A changed investigation is not yet an investigation that has learned.

Determine what additional structure makes each transition legitimate.

Investigate whether the demand to remove an obstruction is itself subject to the same obstruction calculus.

Investigate whether this recursion produces genuine mathematical structure or merely relocates unjustified commitments.

Do not assume the answer.

Expose the remaining obstruction.

Do not manufacture closure.

---

# 8. Where this is leading

We are beginning to develop a mathematical account of investigation itself, rather than a collection of mathematical representations of particular phenomena.

The progression is:

| Round | Central distinction |
|---|---|
| 000 | Primitive commitment versus imported structure |
| 002 | Correspondence versus demand-relative invariance |
| 003 | Positive adequacy versus negative obstruction |
| 004 | Obstruction detection versus warranted transformation |
| Future | Learning versus mere structural change |

The potential connection to our broader programme is becoming clearer.

For LGGR, we now have exact conditions governing which conclusions survive extensions.

For LFI, we have a distinction between static sufficiency, continuation sufficiency and operational closure.

For the intermediate representation, we have certificate compression without requiring complete reconstruction.

For the Omega Engine, the unresolved question is becoming:

**How can a system legitimately determine what to change when its current representation fails?**

That question is substantially more precise than asking how a system should reason or learn in general.

I have introduced quantum measurement as a fourth cross-domain test in this round, deliberately restricting it to finite probability tables. This is a research-direction decision, not an assertion that the current calculus already explains quantum mechanics.

**Verification limitations:** The review and additional results are mathematically reasoned but have not been independently machine-checked in Lean. T2 remains incompletely formalized, T8's irreducibility claim is rejected, and the recursive learning calculus remains conjectural. No repository changes have been made.

---

## Response 2

# FOUNDATIONAL INVESTIGATION 004 — RESPONSE

### Preliminary Discipline

Every correction in Part I is accepted. In particular, the previous four-state revision-register irreducibility claim (`T8`), its `O(1)` reverification bound, and its arbitrary search lower bound are **WITHDRAWN**; `T1`, `T2`, `T3`, `T4`, `T5`, and `T7` are sharpened to their exact provable forms. Following Part IV, a three-role adversarial review precedes the required ledgers (**A–K**) so that every attacked claim is weakened or repaired before recording.

---

## PART IV — THREE-ROLE ADVERSARIAL REVIEW

### 1. Reviewer (Strongest Exact Results & Premises)

1. **`T1R` (Unique Coarsest Operationally Adequate Equivalence):** Within supplied $(H, \Sigma, C, \mathcal{D}, \text{eval})$ with shift-associativity, $\equiv_{\mathcal{D}, \overline{C}}$ ($\overline{C} = \Sigma^* C$) is the unique **coarsest** (`⊆`-maximum) statically adequate, operationally closed equivalence. It uniquely minimizes state cardinality iff $|H/{\equiv_{\mathcal{D}, \overline{C}}}| < \infty$ (`CM_inf` separates coarseness from minimum cardinality in infinite spaces). *Acquisition:* existence only.
2. **`T2R` (Five-Way Operational Availability Separation):** Over explicitly separated pointwise success, uniform success, certified success, resource-bounded success, and accidental correctness, `CM_acc` and `CM_uncert` establish exact separations between mathematical existence/uniqueness, pointwise guessing, uncertified uniform success, and bounded certified availability. *Scope:* declared finite world/actor/checker models.
3. **`T3b` (Exact Three-Region Uncertainty Partition & Non-Empty Exactness Condition):** For $L \subseteq \Phi \subseteq U$ over fixed $Y$, $Y = P \sqcup M \sqcup N$ where $P = W(U)$, $N = Y \setminus W(L)$, $M = W(L) \setminus W(U)$. Every $y \in M$ is universally accepted by some $\Phi_1$ and rejected by some $\Phi_2$ with $L \subseteq \Phi_1, \Phi_2 \subseteq U$ **unconditionally** if $\Phi_1 = \emptyset$ is allowed; when **non-emptiness $\Phi_1 \neq \emptyset$** is required, exactness holds for all $y \in M$ iff either $L \neq \emptyset$ OR $M \subseteq \bigcup_{\phi \in U} A(\phi)$ (`CM_emptyL` refutes unqualified non-empty exactness when $L = \emptyset$!).
4. **`T4b` (Finite Decision-Rule Obstruction Dichotomy):** For realized-observation rules $f : r(W) \to A$ on finite $W$, failure is **exhaustively partitioned** into (i) **pointwise obstruction** ($\exists w_0,\ A(w_0) = \emptyset$, unrepairable by *any* observation refinement) and (ii) **pure observation obstruction** ($\forall w,\ A(w) \neq \emptyset$ yet some fiber intersects emptily, always mathematically repairable by refining to $r_{\text{id}}$). *Scope:* mathematical existence on finite $W$ only.
5. **`T5b` (Inclusion-Minimal Subfamily Cardinality Bound & 6-Way Minimality Separation):** **Every** inclusion-minimal subfamily $J \subseteq I$ with $\bigcap_{j \in J} A_j = W$ satisfies $|J| \le |Y| - |W|$ (allowing $J = \emptyset$ when $W = Y$). Moreover, on a single 3-element universe $Y = \{0, 1, 2\}$, sufficient, inclusion-minimal, minimum-cardinality, least, minimum-acquisition-cost, and minimum-verification-cost subfamilies are **all pairwise distinct** (`CM_min6`).
6. **`T9` (Diagnostic Non-Identifiability & Repair-as-Demand Reduction):** Applying `T4` to $(M, \mathcal{R}, B, r_{\text{diag}})$ proves both: (a) diagnostic non-identifiability when incompatible diagnostic models share identical records (`CM_M123`), and (b) exact characterization of repair-selection rules $f : r_{\text{diag}}(M) \to \mathcal{R}$ via $\forall z \in r_{\text{diag}}(M),\ \bigcap_{m \in r_{\text{diag}}^{-1}(z)} B(m) \neq \emptyset$, establishing that **a common repair can legitimately succeed without identifying a unique cause**. *Scope:* requires supplied $(M, \mathcal{R}, B, r_{\text{diag}})$.
7. **`T10` (Termination Equivalence vs. Non-Monotone Local Metrics):** A deterministic repair transition system $(S, \to)$ terminates on all paths iff the converse relation $\leftarrow$ is well-founded (admitting an ordinal ranking function); however, naive finite metrics (obstruction count, $|U|$, preserved distinctions) can fail to be monotone along valid investigations, and unconstrained repair recursion admits both finite cycles (`CM_cyc`) and infinite meta-warrant regress (`CM_reg`).
8. **`T11` (Exact-Rational Finite Probability-Table Obstruction):** On an explicit 4-context rational table (`17/40`, `3/40`; no-signalling marginals exact `1/2`; $S = 14/5 = 2.8 > 2$), every global distribution over $\{-1, +1\}^4$ satisfies $|S| \le 2$, proving exact joint-representation failure using pure finite rational arithmetic with zero Hilbert-space or ontological assumptions.

### 2. Adversary (Attacks & Hidden-Commitment Catches)

1. **Attack 1 (Recursive Calculus Relocates Rather Than Eliminates Commitments):** Calling `D_0 → O_0 → D_1 → O_1` "one recursive calculus" hides the fact that **every step $k \to k+1$ requires freshly supplying** $(M_{k+1}, \mathcal{R}_{k+1}, B_{k+1}, r_{k+1})$! Without an external stopping admission, the recursion is an infinite regress disguised as explanation (`CM_reg`).
2. **Attack 2 (Hidden Preservation Oracle in Repair Acceptability `B(m)`):** Defining a repair $r : S \to S'$ as valid iff it preserves $\mathcal{D}_{\text{protected}}$ (`RPC`) presupposes an **already-grounded transport/preservation relation** showing that a demand $D'$ in $S'$ is still the *same* demand as $D$ in $S$! Without that relation, the actor cannot distinguish legitimate representation change (Case 2 proof repair) from covert demand replacement (Case 2 theorem weakening or `q(0) = q(1)` concealment!).
3. **Attack 3 (Hidden Subset-Freedom in `T3b` Exactness):** Even when $L \neq \emptyset$, proving that every $y \in M$ is accepted by $\Phi_1 = L$ and rejected by $\Phi_2 = U$ assumes that *every* intermediate subset between $L$ and $U$ is an admissible target collection! Countermodel (`CM_corr`): if an external coupling law enforces $\phi_a \in \Phi \iff \phi_b \in \Phi$ (so only `L` and `L ∪ {φ_a, φ_b}` are legal targets), intermediate subsets are forbidden.
4. **Attack 4 (Circularity Risk in "Learning" and "Multi-Producer Warrant"):** Saying $S'$ "learned" iff it improves on an evaluation profile $\mathcal{E}$ makes learning strictly relative to a **supplied** $\mathcal{E}$ — without $\mathcal{E}$, change and learning are indistinguishable. Similarly, comparing comparisons across producers $P_1, P_2, P_3$ detects internal loop inconsistency without a global authority, yet **presupposes a shared meta-comparison language** and still fails against unanimous systematic bias (`CM_cons`).
5. **Attack 5 (Pointwise vs. Uniform Preservation Under Composition of Repairs):** Even if repair $r_1$ preserves $\mathcal{D}_{\text{protected}}$ on $S$ and $r_2$ preserves $\mathcal{D}'_{\text{protected}}$ on $r_1(S)$, sequential composition $r_2 \circ r_1$ is NOT automatically defined or preserving unless $r_1$ preserves the *preconditions and protected-demand image* required by $r_2$!

### 3. Response (Repairs, Weakenings & Withdrawals)

- **Attack 1 accepted:** Section H explicitly concludes that the recursion **both** yields genuine structure (same fiber theorem governs repair selection without unique diagnosis) **and** relocates the meta-specification $(M_{k+1}, \mathcal{R}_{k+1}, B_{k+1}, r_{k+1})$ unless bounded by explicit stopping admissions.
- **Attack 2 accepted:** Demand-preservation / faithful transport across state transformations $S \to S'$ (`K18`) is isolated as the **earliest unresolved boundary** (Section J) and the single next foundational question (Section K)!
- **Attack 3 accepted:** `T3b` explicitly lists **both** required qualifications: (i) non-emptiness ($L \neq \emptyset$ or $y \in \bigcup_U A(\phi)$) AND (ii) subset-freedom of admissible targets between $L$ and $U$.
- **Attack 4 accepted:** Learning is defined strictly **relative to a declared evaluation profile $\mathcal{E}$** (`K17`), never unconditionally; multi-producer meta-comparison explicitly lists its shared meta-language prerequisite and `CM_cons` failure mode.
- **Attack 5 accepted:** Section E records exact domain/preservation preconditions for composing constructions and makes **no** formal categorical or operadic claim.

---

## PART V — REQUIRED OUTPUT

### A. Revised Commitment Ledger

*(Previous identifiers `K1`–`K16` preserved; genuinely new commitments introduced as `K17`–`K18` only.)*

| ID | Precise Meaning | Level | Dependencies | Status | Eliminable? | Consequence of Elimination |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **K1** | Investigative language $\mathcal{L}$ (finite syntax, slot re-identification, explicitly toggled IPC/classical logic) | Instrument | Logic, syntax | **SUPPLIED** | No (in symbolic inquiry) | Cannot state theorems, countermodels, or warrants. |
| **K2** | Finite meta-collections, cardinality, ordinal well-foundedness (for `T10`) | Instrument | Collections, order | **SUPPLIED** | No (for finite/termination proofs) | Loses finite countermodels, `T5b`, and `T10`. |
| **K3** | Binary symmetric irreflexive incompatibility `#` | Target | `K1` | **DEFINED / OPEN** | Yes | Loses binary apartness; insufficient alone for $n \ge 3$ obstructions. |
| **K4 / K4b** | Co-transitivity of `#` / classical DNE on `#`-disjunctions | Target / Instrument toggle | `K1`, `K3` | **OPTIONAL / ASSUMED (classical)** | Yes | Loses transitivity of $\neg\#$ (`CM1`) / constructive converse (`CM2`). |
| **K5** | Derived indistinguishability $x \approx y$ (separated from model equality, phenomenon identity, $\mathcal{L}$-indiscernibility, witness absence) | Target | `K3`, negation | **DEFINED** | Yes | Identity remains explicitly unresolved (`CM_auto`). |
| **K6 / K6b** | Demand- & interface-relative information separation (memory, rereading, direct invariant, or persistent ID) | Target (conditional) | Demand + interface | **CONDITIONALLY REQUIRED** | Mechanism-dependent | Prefix- or cross-step-dependent demands fail if no separator is accessible. |
| **K7** | Adequacy criteria: answer criterion $A(\phi) \subseteq Y$, bridge criterion $Q(\phi)$, repair criterion $B(m) \subseteq \mathcal{R}$ | Target | `K11` | **DEFINED / CONDITIONALLY REQUIRED** | Yes (in purely descriptive tasks) | Loses adequacy, obstruction, and warranted repair. |
| **K8** | Partial directed transitions / transformations $r \in \mathcal{R}$ and sequential updates $U([h], a) = [ha]$ | Target | `K14` (for sequential closure) | **DEFINED** | Yes (in static evaluation) | Loses updates, repairs, interventions, and `stuck` failure. |
| **K9** | Observation / record map $r : W \to R$ (and meta-level $r_{\text{diag}} : M \to Z$) | Target | Coupling interface | **DEFINED / OPEN** | Yes (under direct total access) | Loses observation-mediated choice (`T4`) and diagnostic ambiguity (`T9`). |
| **K10** | Case-binding / association rule $\alpha$ | Target (conditional) | `K9`, `K15` | **CONDITIONALLY REQUIRED** | Yes, when demand is association-invariant | Loses source-sensitive resolution (`CM9`). |
| **K11** | Common answer/repair space $Y$ (or $\mathcal{R}$) with shared equality or explicit translations $\tau_\phi$ | Instrument / Target boundary | `K1` | **SUPPLIED** | No, for `W(S)`, `T5b`, `T9` | Intersections across alternatives become ill-typed (`CM_unit`). |
| **K12** | Complete extensional alternative universe $\Phi$ | Target | — | **ELIMINATED FROM ACTOR REPRESENTATION** | Yes from actor (`T3`, `T5b`) | Semantic bounding `K15` still required. |
| **K13** | Quantifier order (`∀∃` vs `∃∀` vs `∃f∀`), polarity ($\Phi_\forall$ vs $\Phi_\exists$), and 5-way operational availability | Instrument / Target boundary | `K7`, `K9` | **PROVED** (`T2R`, `T4`) | No | Conflates pointwise guessing with bounded certified availability (`CM_acc`, `CM_q`). |
| **K14** | Left-shift continuation closure ($\Sigma \cdot C \subseteq C$ and $(ha)c = h(ac)$) | Target (operational) | Supplied $(H,\Sigma,C,\mathcal{D})$ | **PROVED** (`T1R`) | Yes (static only) | Quotient fails to support updates (`CM_op`). |
| **K15** | Individual admission/exclusion warrant soundness ($L \subseteq \Phi \subseteq U$) & retained derivations `S = (p, n, Γ)` | Epistemic / Target boundary | Warrant records | **OPEN** | No, for grounding certificates in $\Phi$ | Internal certificates ungrounded in target (`CM_NE`, `CM_NW`). |
| **K16** | Meta-level diagnostic model $(M, \mathcal{R}, B, r_{\text{diag}})$ & stopping admission | Meta-investigative | `K7`, `K8`, `K9`, `K11` | **OPEN** (relocated at each recursive step) | Yes, only if investigation halts at detection | Cannot diagnose or select repairs; without stopping rule, triggers regress (`CM_reg`). |
| **K17** | Explicit evaluation profile $\mathcal{E} = (\mathcal{D}_{\text{protected}}, \mathcal{D}_{\text{target}}, \text{Cost}, \text{WarrantIntegrity})$ | Meta-investigative (NEW) | `K7`, `K15`, `K18` | **DEFINED / SUPPLIED** | No, for defining "learning" | "Learning" collapses into arbitrary state change (Investigation H). |
| **K18** | **Faithful demand-preservation / back-transport relation** across transformations $S \to S'$ | Fundamental boundary (NEW) | `K7`, `K8`, `K11` | **OPEN** (earliest boundary, §J) | No, for distinguishing repair from concealment | Cannot distinguish legitimate repair from covert demand replacement (`CM_conc`, Case 2). |

---

### B. Corrections Ledger (Corrections 1–7)

| # | Correction | Verdict | Mathematical Justification & Revision |
| :--- | :--- | :--- | :--- |
| **1** | Coarsest equivalence vs. minimum cardinality | **ACCEPTED** | Repaired `T1` → `T1R`: proves **unique coarsest** operationally adequate equivalence (`⊆`-maximum). Added `CM_inf` proving strictly finer equivalences on infinite spaces can share cardinality `ℵ₀`; minimum-cardinality uniqueness holds iff the coarsest quotient is finite. |
| **2** | Operational availability & accidental correctness | **ACCEPTED** | Repaired `T2` → `T2R`: defined all 5 notions separately (pointwise, uniform, certified, resource-bounded, accidental correctness), audited `CM_acc` (2-bit parity, 1-probe guesser is accidentally correct on `00, 11` yet fails uniform & certified availability) and `CM_uncert`. |
| **3** | Exact uncertainty regions $Y = P \sqcup M \sqcup N$ | **ACCEPTED** | Proved **`T3b`**: exact disjoint partition plus exactness theorem for $y \in M$ exposing **two** mandatory qualifications — non-emptiness (`L ≠ ∅` or $y \in \bigcup_U A(\phi)$, `CM_emptyL`) and subset-freedom (`CM_corr`). |
| **4** | Observation obstruction vs. pointwise obstruction | **ACCEPTED** | Proved **`T4b`**: exact dichotomy on finite realized-observation models `(W, R, A, r)` proving pointwise obstruction ($\exists w_0, A(w_0)=\emptyset$) is unrepairable by *any* observation refinement, while pure observation obstruction is always mathematically repairable by $r_{\text{id}}$; explicitly scoped away from resource/computability failures. |
| **5** | Certificate size vs. minimality | **ACCEPTED** | Proved **`T5b`**: **every** inclusion-minimal subfamily satisfies $|J| \le |Y| - |W|$ (by constructing an injection $J \hookrightarrow Y \setminus W$!), AND separated all 6 notions (sufficient, inclusion-minimal, minimum-cardinality, least, min-acquisition-cost, min-verification-cost) on a single 3-element model `CM_min6`. |
| **6** | Obstruction arity vs. representation arity | **ACCEPTED** | Replaced 2n-variable chain with 1-variable unary encoding ($C_i(y) \iff y \in A_i$) and 2-variable binary encoding ($R_i(y, \star) \iff y \in A_i$); separated all 6 arity/cost quantities cleanly. |
| **7** | Revision-register irreducibility (`T8`) | **ACCEPTED & WITHDRAWN** | **WITHDRAWN** 4-state irreducibility, `O(1)` bound, and arbitrary search lower bound. Adopted `S = (p, n, Γ)` admitting simultaneous conflicting support `(1, 1)` under fallible warrants, with suspended status derived from `(p, n, Γ)`; retained only exact separation `T8R` (current support `(p, n)` does not determine retained `Γ`). |

---

### C. Exact Theorem Ledger

#### `T1R` — Unique Coarsest Operationally Adequate Equivalence [**PROVED**]
- **Statement:** Under supplied $(H, \Sigma, C, \mathcal{D}, \text{eval})$ with $(ha)c = h(ac)$ and total evaluation on $H \cdot \overline{C}$ ($\overline{C} = \Sigma^* C$), $\equiv_{\mathcal{D}, \overline{C}}$ is the unique coarsest (`⊆`-maximum) equivalence on $H$ that is both statically adequate ($\subseteq {\equiv_{\mathcal{D}, C}}$) and operationally closed ($\forall a \in \Sigma,\ h \sim h' \Rightarrow ha \sim h'a$). If $|H/{\equiv_{\mathcal{D}, \overline{C}}}| < \infty$, it is also the unique equivalence of minimum quotient cardinality; if infinite, strictly finer operationally closed equivalences can have equal cardinality (`CM_inf`).
- **Proof:** Coarseness proved in Investigation 003 (`T1`). For finite $|H/{\equiv_{\mathcal{D}, \overline{C}}}| = m < \infty$: any strictly finer equivalence $\sim \subsetneq {\equiv_{\mathcal{D}, \overline{C}}}$ splits at least one class into $\ge 2$ disjoint non-empty classes, so $|H/{\sim}| \ge m + 1 > m$. For infinite cardinality, see `CM_inf`. $\blacksquare$
- **Scope & Limitations:** Single-valued deterministic demands; does not yield an acquisition procedure.

#### `T2R` — Five-Way Operational Availability Separation [**PROVED**]
- **Statement:** For a world space $W$, observation map $r : W \to R$, validity predicate $\text{Valid}(w, \text{out})$, deterministic procedure $P$, checker $\text{Check}$, and budget $B$, define:
  - `(1)` Pointwise at $w_0$: $\text{Valid}(w_0, P(r(w_0)))$.
  - `(2)` Uniform on $W$: $\forall w \in W,\ \text{Valid}(w, P(r(w)))$.
  - `(3)` Certified uniform on $W$: $\forall w \in W,\ P(r(w)) = (\text{out}, \text{cert})$ with $\text{Check}(r(w), \text{out}, \text{cert}) = \text{PASS}$ and soundness $\text{Check}(z, \text{out}, \text{cert}) = \text{PASS} \Rightarrow \forall w \in r^{-1}(z),\ \text{Valid}(w, \text{out})$.
  - `(4)` Resource-bounded: $\forall w \in W,\ \text{cost}(P, w) \le B$.
  - `(5)` Accidental correctness at $w_0$: `(1)` holds at $w_0$, while `(2)` fails on $r^{-1}(r(w_0))$.
  Then `(3) ⟹ (2) ⟹ (1)`, while `(1) ⇏ (2)` (`CM_acc`: `P_guess = 0` at `w₀ = 00`), `(2) ⇏ (3)` (`CM_uncert`), `(2 ∧ 3) ⇏ (4)` (`CM_acc` at `B = 1` vs `B = 2`), and `(5)` is consistent with `(1 ∧ 4)` (`CM_acc`!).
- **Proof:** `(3) ⟹ (2)`: for any $w \in W$, $w \in r^{-1}(r(w))$, so soundness of $\text{Check}$ gives $\text{Valid}(w, \text{out})$. `(2) ⟹ (1)` is specialization to $w_0$. Non-implications are explicitly verified in `CM_acc` and `CM_uncert`. $\blacksquare$

#### `T3b` — Exact Uncertainty-Region Partition & Qualified Exactness [**PROVED**]
- **Statement:** Let $L \subseteq \Phi \subseteq U$ over fixed $Y$, with $P = W(U)$, $N = Y \setminus W(L)$, $M = W(L) \setminus W(U)$.
  1. $Y = P \sqcup M \sqcup N$ (pairwise disjoint union).
  2. *(Unqualified exactness allowing $\Phi = \emptyset$)* Under subset-freedom (every $S$ with $L \subseteq S \subseteq U$ is an admissible target), for every $y \in M$, $\Phi_1 := L$ satisfies $y \in W(\Phi_1)$ and $\Phi_2 := U$ satisfies $y \notin W(\Phi_2)$.
  3. *(Non-empty exactness requiring $\Phi \neq \emptyset$)* Under subset-freedom among **non-empty** targets $S \neq \emptyset$ with $L \subseteq S \subseteq U$, every $y \in M$ admits non-empty $\Phi_1, \Phi_2$ with $y \in W(\Phi_1)$ and $y \notin W(\Phi_2)$ **if and only if** either $L \neq \emptyset$ OR $M \subseteq \bigcup_{\phi \in U} A(\phi)$.
- **Proof:**
  1. Since $L \subseteq U$, $W(U) \subseteq W(L)$, so $P \subseteq W(L)$. Disjointness: $P \cap M = W(U) \cap (W(L)\setminus W(U)) = \emptyset$; $P \cap N \subseteq W(L) \cap (Y\setminus W(L)) = \emptyset$; $M \cap N = (W(L)\setminus W(U)) \cap (Y\setminus W(L)) = \emptyset$. Union: $P \cup M = W(L)$, so $P \cup M \cup N = W(L) \cup (Y \setminus W(L)) = Y$.
  2. For $y \in M = W(L) \setminus W(U)$, directly $y \in W(L)$ and $y \notin W(U)$.
  3. If $L \neq \emptyset$, then $\Phi_1 := L \neq \emptyset$ and $\Phi_2 := U \neq \emptyset$ satisfy (2). If $L = \emptyset$: for any $y \in M$, since $y \notin W(U)$ we have $U \neq \emptyset$ (else $W(\emptyset) = Y \ni y$), so $\Phi_2 := U \neq \emptyset$ rejects $y$. A non-empty $\Phi_1 \subseteq U$ has $y \in W(\Phi_1) = \bigcap_{\phi \in \Phi_1} A(\phi)$ iff every $\phi \in \Phi_1$ satisfies $y \in A(\phi)$; such a non-empty $\Phi_1 \subseteq U$ exists iff $\exists \phi_0 \in U,\ y \in A(\phi_0)$ (taking $\Phi_1 = \{\phi_0\}$), i.e., $y \in \bigcup_{\phi \in U} A(\phi)$. $\blacksquare$
- **Scope & Limitations:** Fails if external coupling forbids intermediate subsets between $L$ and $U$ (`CM_corr`).

#### `T4b` — Exact Dichotomy of Finite Observation-Mediated Obstructions [**PROVED**]
- **Statement:** For finite $W, R$ and $r : W \to R$, $A(w) \subseteq A$, suppose NO decision rule $f : r(W) \to A$ satisfies $\forall w \in W,\ f(r(w)) \in A(w)$. Then (classically) exactly one of the following holds:
  1. *(Pointwise Obstruction)* $\exists w_0 \in W,\ A(w_0) = \emptyset$. In this case, NO refinement $r'$ of $r$ admits a decision rule $f' : r'(W) \to A$.
  2. *(Pure Observation Obstruction)* $\forall w \in W,\ A(w) \neq \emptyset$, and $\exists z^* \in r(W),\ \bigcap_{w \in r^{-1}(z^*)} A(w) = \emptyset$. In this case, there exists a refinement $r'$ of $r$ (namely $r_{\text{id}}(w) = w$) admitting a decision rule $f' : r'(W) \to A$.
- **Proof:** By `T4`, non-existence of $f$ yields $z^* \in r(W)$ with $\bigcap_{w \in r^{-1}(z^*)} A(w) = \emptyset$. Either $\exists w_0 \in W,\ A(w_0) = \emptyset$ or $\forall w \in W,\ A(w) \neq \emptyset$ (mutually exclusive and exhaustive). In Case 1, for any refinement $r'$, $w_0 \in r'^{-1}(r'(w_0))$, so $\bigcap_{w \in r'^{-1}(r'(w_0))} A(w) \subseteq A(w_0) = \emptyset$; by `T4`, no $f'$ exists. In Case 2, for $r_{\text{id}}$, every fiber is $\{w\}$ with intersection $A(w) \neq \emptyset$; by `T4`, $f'$ exists. $\blacksquare$
- **Scope & Limitations:** Applies strictly to mathematical existence of realized-observation rules on finite $W$; does not cover unobtainable observations, cost budgets, or empty $W$ with total $f : R \to \emptyset$.

#### `T5b` — Universal Bound on Every Inclusion-Minimal Subfamily [**PROVED**]
- **Statement:** Let $Y$ be finite and $\{A_i \subseteq Y\}_{i \in I}$ any family with $W = \bigcap_{i \in I} A_i$. For **every** inclusion-minimal subfamily $J \subseteq I$ satisfying $\bigcap_{j \in J} A_j = W$ (allowing $J = \emptyset$ when $W = Y$), necessarily $|J| \le |Y| - |W|$.
- **Proof:** If $J = \emptyset$, $|J| = 0 \le |Y| - |W|$. Otherwise, for every $k \in J$, inclusion-minimality gives $\bigcap_{j \in J \setminus \{k\}} A_j \supsetneq W$, so pick an element $y_k \in \bigl(\bigcap_{j \in J \setminus \{k\}} A_j\bigr) \setminus W \subseteq Y \setminus W$. Clearly $y_k \notin A_k$ (otherwise $y_k \in \bigcap_{j \in J} A_j = W$, contradiction). For any distinct $k_1, k_2 \in J$, we have $y_{k_1} \in A_{k_2}$ (since $k_2 \in J \setminus \{k_1\}$) while $y_{k_2} \notin A_{k_2}$, hence $y_{k_1} \neq y_{k_2}$. Therefore $k \mapsto y_k$ is an injection $J \hookrightarrow Y \setminus W$, proving $|J| \le |Y \setminus W| = |Y| - |W|$. $\blacksquare$
- **Scope & Limitations:** If non-empty $J$ is forced when $W = Y$ and $I \neq \emptyset$, any singleton has size $1 > 0 = |Y| - |W|$. Uses finite choice on $J$ (constructive if $Y$ is finite with decidable membership).

#### `T8R` — Separation of Current Support From Retained Derivational History [**PROVED**]
- **Statement:** For a fallible-warrant state $S = (p, n, \Gamma)$ with $p, n \in \{0, 1\}$ (active positive/negative support) and $\Gamma$ (retained dependency derivations), the pair $(p, n)$ has 4 joint support states (including `(1, 1)` conflicting support), suspended status is derivable from $(p, n, \Gamma)$, and current support $(p, n)$ does **not** determine $\Gamma$ (two states with identical `(0, 0)` can differ in whether a suspended derivation $\Gamma_0 \vdash C$ is available to verify upon re-admission of a retracted warrant).
- **Proof:** Direct exhibition of $S_1 = (0, 0, \emptyset)$ vs. $S_2 = (0, 0, \{\Gamma_0 \vdash C\})$ where $\Gamma_0 = \{\gamma_1, \gamma_2\}$ and active set is $\{\gamma_1\}$. $\blacksquare$

#### `T9` — Diagnostic Non-Identifiability & Repair-as-Demand Reduction [**PROVED**]
- **Statement:** Let $M$ be a finite set of diagnostic interpretations, $\mathcal{R}$ a permitted repair set, $B(m) \subseteq \mathcal{R}$ acceptable repairs under $m \in M$, and $r_{\text{diag}} : M \to Z$ available diagnostic records.
  1. *(Diagnostic Non-Identifiability)* If $m_1, m_2 \in M$ satisfy $r_{\text{diag}}(m_1) = r_{\text{diag}}(m_2)$ and $d(m_1) \neq d(m_2)$, no deterministic function $f : r_{\text{diag}}(M) \to \text{Diag}$ satisfies $f(r_{\text{diag}}(m)) = d(m)$ for all $m \in M$.
  2. *(Repair Selection Criterion)* A deterministic repair-selection rule $f : r_{\text{diag}}(M) \to \mathcal{R}$ satisfying $\forall m \in M,\ f(r_{\text{diag}}(m)) \in B(m)$ exists **iff** $\forall z \in r_{\text{diag}}(M),\ \bigcap_{m \in r_{\text{diag}}^{-1}(z)} B(m) \neq \emptyset$. In particular, a universally acceptable repair can exist even when unique diagnosis is impossible (`CM_common_rep`).
- **Proof:** Both (1) and (2) are immediate instantiations of `T4` with world set $W := M$, observation map $r := r_{\text{diag}}$, and acceptable set $A(m) := \{d(m)\}$ for (1) and $A(m) := B(m)$ for (2). $\blacksquare$
- **Scope & Limitations:** Requires supplied $(M, \mathcal{R}, B, r_{\text{diag}})$ (`K16`) and a faithfulness guarantee linking $B(m)$ to preservation of original demands (`K18`).

#### `T10` — Termination Equivalence vs. Non-Termination of Unconstrained Repair Recursion [**PROVED**]
- **Statement:** Let $(S, \to)$ be a repair transition system ($s \to s'$ iff some permitted repair transforms $s$ to $s'$).
  1. Every repair sequence $s_0 \to s_1 \to \dots$ terminates in finitely many steps **if and only if** the converse relation $\leftarrow$ is well-founded (equivalently, there exists a strictly decreasing map $\mu : S \to \text{Ord}$ into an ordinal with $s \to s' \Rightarrow \mu(s') < \mu(s)$).
  2. Without an explicit well-founded ranking or budget cap, legal repair recursion can enter finite cycles (`CM_cyc`), generate new obstructions (`CM_newobs`), or trigger unbounded meta-warrant regress (`CM_reg`).
- **Proof:** (1) `(\Leftarrow)` If $\mu : S \to \text{Ord}$ strictly decreases along $\to$, any infinite sequence $s_0 \to s_1 \to \dots$ yields an infinite strictly descending chain of ordinals $\mu(s_0) > \mu(s_1) > \dots$, impossible. `(\Rightarrow)` If $\to$ has no infinite forward path, $\leftarrow$ has no infinite descending chain, i.e., $\leftarrow$ is well-founded; by transfinite recursion on the well-founded relation $\leftarrow$, define the rank $\mu(s) := \sup\{\mu(s') + 1 : s \to s'\}$, which strictly decreases along every step $s \to s'$! (2) Witnessed directly by `CM_cyc`, `CM_newobs`, `CM_reg` in Section D. $\blacksquare$

#### `T11` — Exact-Rational Finite Probability-Table Joint-Representation Obstruction [**PROVED**]
- **Statement:** Consider four local binary probability distributions $P(\cdot, \cdot \mid x, y)$ on $\{-1, +1\}^2$ for $(x, y) \in \{0, 1\}^2$:
  - For $(x, y) \in \{(0, 0), (0, 1), (1, 0)\}$: $P(+,+) = P(-,-) = \frac{17}{40}$, $P(+,-) = P(-,+) = \frac{3}{40}$.
  - For $(x, y) = (1, 1)$: $P(+,+) = P(-,-) = \frac{3}{40}$, $P(+,-) = P(-,+) = \frac{17}{40}$.
  Then: (1) every local table is a valid probability distribution summing to $1$; (2) all single-party marginals agree identically across settings ($P(a=+1 \mid x, y) = P(b=+1 \mid x, y) = \frac{20}{40} = \frac{1}{2}$ — zero pairwise marginal tears); yet (3) **no** non-negative joint probability distribution $\lambda$ on $\{-1, +1\}^4$ reproduces these four pairwise marginals.
- **Proof:** Compute exact correlators $E_{xy} := \sum_{a,b} ab\,P(a,b \mid x, y)$: $E_{00} = E_{01} = E_{10} = \frac{34 - 6}{40} = \frac{7}{10}$ and $E_{11} = \frac{6 - 34}{40} = -\frac{7}{10}$, giving $S := E_{00} + E_{01} + E_{10} - E_{11} = \frac{28}{10} = \frac{14}{5}$. For any assignment $\omega = (a_0, a_1, b_0, b_1) \in \{-1, +1\}^4$, let $f(\omega) := a_0(b_0 + b_1) + a_1(b_0 - b_1)$. If $b_0 = b_1$, then $b_0 + b_1 = \pm 2$ and $b_0 - b_1 = 0$, so $f(\omega) = \pm 2$; if $b_0 = -b_1$, then $b_0 + b_1 = 0$ and $b_0 - b_1 = \pm 2$, so $f(\omega) = \pm 2$. Hence $|f(\omega)| = 2$ for all 16 assignments $\omega$. If a joint distribution $\lambda \ge 0$ ($\sum_\omega \lambda(\omega) = 1$) reproduced the four marginals, linearity of expectation would yield $|S| = \left|\sum_\omega \lambda(\omega) f(\omega)\right| \le \sum_\omega \lambda(\omega)|f(\omega)| = 2$, contradicting $S = \frac{14}{5} > 2$. $\blacksquare$
- **Scope & Limitations:** Establishes mathematical failure of a single non-negative joint distribution on $\{-1, +1\}^4$ under the supplied marginal-binding rule; makes **zero** claim about Hilbert spaces, hidden variables in nature, or physical ontology without external empirical warrants.

---

### D. Countermodel Ledger

| ID | Target Claim Refuted | Explicit Finite Structure | Exact Evaluation | Refuted Implication | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **CM_inf** | Minimum quotient cardinality selects the unique coarsest quotient | $H = \mathbb{N}, \Sigma = \{+2\}, C = \{0\}, d(n) = \lfloor n/2 \rfloor$ | Coarsest $\equiv$ (pairs `{2k, 2k+1}`) has size $\aleph_0$; strictly finer `=` ALSO has size $\aleph_0$ | Min cardinality $\not\Rightarrow$ unique coarsest | Infinite quotients (`T1R`) |
| **CM_acc** | Pointwise success / existence+uniqueness $\Rightarrow$ uniform or bounded certified availability | $W = \{00, 01, 10, 11\}$, target $x_1 \oplus x_2$, 1-probe budget `B = 1`, guesser $P_{\text{guess}}() = 0$ | $P_{\text{guess}}$ succeeds at `00, 11` (accidental correctness!) yet fails at `01, 10`; no 1-probe rule wins uniformly | `(1) ⇏ (2)`; `(E∧U∧B∧R^+) ⇏ (O_B ∨ O_R)` | 1-probe actors (`T2R`) |
| **CM_uncert** | Uniform success $\Rightarrow$ certified success | $W=\{0,1\}, r=\text{id}, A(w)=\{w\}$; $P(w)=w$ with no certificate, checker requires proof witness costing $> B$ | $P$ is uniformly correct on all $w \in W$, yet produces no passing certificate within $B$ | `(2) ⇏ (3)` | Certificate-demanding protocols (`T2R`) |
| **CM_emptyL** | Every $y \in M = W(L)\setminus W(U)$ is accepted by some **non-empty** $\Phi_1$ between $L$ and $U$ | $Y=\{0,1\}, L=\emptyset, U=\{\phi_1\}, A(\phi_1)=\{0\}$ | $M = \{0,1\}\setminus\{0\} = \{1\}$; the ONLY non-empty subset of $U$ is $\{\phi_1\}$, which rejects `1`! | Unqualified non-empty exactness of $M$ when $L = \emptyset$ | Non-empty target bounds (`T3b`) |
| **CM_corr** | Subset-freedom always holds between $L$ and $U$ | $Y=\{0,1\}, L=\{\phi_0\}$ (`{0,1}`), $U=\{\phi_0,\phi_a,\phi_b\}$ with $A(\phi_a)=\{0\}, A(\phi_b)=\{1\}$ and coupling law $\phi_a\in\Phi \iff \phi_b\in\Phi$ | `0 ∈ M = {0,1}`, yet no legal $\Phi$ gives `W(Φ) = {0}` (only `{0,1}` or `∅` occur!) | Exactness without subset-freedom | Correlated admissibility spaces (`T3b`) |
| **CM_min6** | Sufficient, inclusion-minimal, min-card, least, min-acq, and min-ver subfamilies coincide | $Y=\{0,1,2\}, W=\emptyset$; $A_1=\{0\}$ (acq `100`), $A_2=\{1,2\}$ (acq `1`), $A_3=\{0,1\}$ (acq `1`), $A_4=\{0,2\}$ (acq `1`), $A_5=Y$ (acq `1`); ver cost $= \sum|A_j|$ | `{A_1,A_2,A_5}` sufficient only; `{A_2,A_3,A_4}` inclusion-minimal (size 3) & min-acq (`3`) but NOT min-card; `{A_1,A_2}` min-card (`2`) & min-ver (`3`) but high acq (`101`); NO least subfamily! | All 6 minimality notions are distinct! | Finite certificate optimization (`T5b`) |
| **CM_M123** | Obstruction record determines unique diagnosis | $Y=\{0,1\}, L=\{\alpha,\beta\}, A(\alpha)=\{0\}, A(\beta)=\{1\}$; $M_1$: true obs; $M_2$: $\beta$ invalid; $M_3$: $2 \in A(\alpha)\cap A(\beta)$ | $r(M_1)=r(M_2)=r(M_3)=R_0$, $d=(1,2,3)$ $\implies$ no $f(R_0)$ works! | Detection $\not\Rightarrow$ unique diagnosis | Diagnostic identification (`T9`) |
| **CM_multi** | Every obstruction has a unique single cause | True: $Y_{\text{true}}=\{0,1,2\}, \Phi_{\text{true}}=\{\alpha\}, A(\alpha)=\{0,2\}$. Actor has $Y=\{0,1\}$ (Locus 6) AND bogus $\beta \in L$ with $A(\beta)=\{1\}$ (Locus 3) | Both Locus 3 and Locus 6 hold simultaneously; fixing either alone removes `W(L)=∅` | Uniqueness of obstruction cause | Multi-defect states (Inv. B) |
| **CM_conc** | Making obstruction predicate false = valid repair | $A(\alpha)=\{0\}, A(\beta)=\{1\}$, protected $D_0$ separates `0 ≠ 1`; quotient $q(0)=q(1)=\star$ | $q(A(\alpha))\cap q(A(\beta))=\{\star\}\neq\emptyset$ removes formal `O`, yet destroys $D_0$ | `¬O(r(S)) ⇏ Warranted(r, S)` | Repair preservation (Inv. C & E) |
| **CM_common_rep** | Removing obstruction requires unique diagnosis | $M=\{m_1, m_2\}$, $r_{\text{diag}}(m_1)=r_{\text{diag}}(m_2)=z$, $B(m_1)=\{r_1, r_3\}, B(m_2)=\{r_2, r_3\}$ | Diagnosis unresolved (`|M|=2`), yet $r_3 \in B(m_1)\cap B(m_2)$ succeeds universally! | Repair requires unique diagnosis | Diagnostic vs. repair demands (`T9`) |
| **CM_incomp_rep** | Successful preserving repairs admit a universal least repair; greedy local cheapness is globally optimal | (a) $W=\{w_1,w_2,w_3\}, A=(\{0\},\{0,1\},\{1\})$; 1-bit probes $r_1$ (`{w_1}|{w_2,w_3}`) vs $r_2$ (`{w_1,w_2}|{w_3}`); (b) Stage 1 cost `1` (`1_{w_1}`) + Stage 2 cost `3` (`=4`) vs Stage 1 full ID cost `2` + Stage 2 `0` (`=2`) | (a) $r_1, r_2$ incomparable; (b) locally cheaper repair doubles 2-stage cost (`4` vs `2`) | Existence of universal repair ordering; local-to-global cost optimality | Multi-stage repair selection (Inv. F) |
| **CM_cyc** | Repair recursion always terminates | $S_1: L=\{\alpha,\beta\}$ (`W=∅`) $\xrightarrow{\text{retract }\beta} S_2: L=\{\alpha\}$ $\xrightarrow{\text{re-read noisy }\beta} S_1$ | Infinite cycle $S_1 \to S_2 \to S_1 \to \dots$ | Guaranteed termination without well-founded discipline | Recursive repair (`T10`) |
| **CM_newobs** | Removing one obstruction never creates another | Expand $Y=\{0,1\}\to\{0,1,2\}$ solving $D_0$ (`y=2`) when protected $D_{\text{bin}}$ requires $y \in \{0,1\}$ | $O(D_0)$ removed, new obstruction $O(D_{\text{bin}})$ created (`1 → 1`, or `1 → 2` when splitting) | Monotonicity of obstruction count | Recursive progress (Inv. G) |
| **CM_reg** | Meta-recursion eliminates unjustified commitments | Infinite tower: at every $k \in \mathbb{N}$, warrant $\gamma_k$ is challenged by $M_{k+1} = \{\gamma_k\text{ sound}, \gamma_k\text{ faulty}\}$ | Generates endless chain $D_0 \to O_0 \to D_1 \to O_1 \to \dots$ | Self-grounding recursion without stopping admission | Meta-warrant regress (`T10`) |
| **CM_cons** | Unanimous producer agreement + consistency = empirical correctness | Producers $P_1, P_2, P_3$ share $+1$ calibration offset; all report `"0"` while true target is `"1"` | 100% agreement, 100% internal consistency, 0% empirical correctness! | Consensus $\not\Rightarrow$ truth | Multi-producer systems (Inv. I) |
| **CM_dis** | Producer disagreement = demand obstruction | $P_1$ reports `(0,1)`, $P_2$ reports `(1,0)`; demand $d = s_0 + s_1$ | Producers disagree on every coordinate, yet both give $d = 1$ | Disagreement $\not\Rightarrow$ demand obstruction | Multi-producer systems (Inv. I) |

---

### E. Reusable Constructions & Compositionality *(Not Claimed to Be Formal Operads/Categories)*

*(No formal operadic, categorical, or algebraic coherence laws are claimed beyond the explicitly stated preservation conditions below.)*

| Construction | Inputs | Required Warrants | Transformation | Output | Preservation Theorem | Failure Conditions | Acquisition Status | Compositionality |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **C-1R. Shift-Closed Quotient** | $(H,\Sigma,C,\mathcal{D})$ | Shift-associativity + total eval on $H\cdot\overline{C}$ | Quotient $H/{\equiv_{\mathcal{D},\overline{C}}}$ | Coarsest closed $(Q, U, F)$ | **`T1R`**: preserves all $d(h(wc))$ & updates | Fails on set-valued demands | Existence only | Composes with demand expansion $\mathcal{D}_1 \subseteq \mathcal{D}_2$ via quotient refinement |
| **C-2R. Three-Region Sandwich** | $(L, U, A, Y)$ | $L \subseteq \Phi \subseteq U$ (`K15`), shared $Y$ (`K11`) | Partition $Y = P \sqcup M \sqcup N$ | Guaranteed `P`, excluded `N`, unresolved `M` | **`T3b`**: exact partition; non-empty exactness under $L\neq\emptyset$ + subset-freedom | Fails under retraction, $Y$-expansion, or correlation constraints (`CM_corr`) | Executable on finite $(L,U)$ | Composes monotonically under $L\uparrow, U\downarrow$ (nested shrinking of $M$!) |
| **C-3R. Inclusion-Minimal Subfamily Extractor** | Finite $Y$, finite $I$, $\{A_i\}$ with $W = \bigcap_I A_i$ | Membership $i \in L$ for kept indices | Iteratively drop any $k \in J$ whose removal keeps $\bigcap = W$ | Inclusion-minimal $J$ with $|J| \le |Y| - |W|$ | **`T5b`**: exact consequence preservation | Does not guarantee minimum cardinality or min acquisition cost (`CM_min6`) | **Executable** on explicit finite $I$ ($O(|I|\cdot |Y|)$ greedy pruning!) | Not functorial under demand change (dropped $i$ may be needed by $D'$) |
| **C-4R. Fiber Decision & Repair Selector** | $(W, R, A, r)$ or $(M, Z, B, r_{\text{diag}})$ | Valid fibers, finite $r(W)$ | Intersect $\bigcap_{r^{-1}(z)} A(w)$ per realized $z$ | Rule $f : r(W) \to A$ OR dichotomy tag (`Pointwise` vs `Obs`) | **`T4` + `T4b` + `T9`** | Fails if $B(m)$ mis-specifies preservation (`K18`) or $r$ unobtainable | Executable on finite explicit models | Composes with observation refinement ($r' = g^{-1}$ lifts $f$ via $f \circ g$!) |
| **C-5R. Fallible Support Register** | $(p, n, \Gamma)$ + active warrant set | Explicit dependency lists $\Gamma$ | Compute `(p, n)` + suspended derivations | 4 support statuses `(0,0),(1,0),(0,1),(1,1)` + history `Γ` | **`T8R`**: preserves history under retraction without falsification | Breaks if hidden dependency omitted from $\Gamma$ | Structurally executable | Composes under union of derivation logs |

---

### F. Antibody Ledger

| ID | Invalid Inference | Smallest Counterexample | Corrected Inference | Required Premises | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **AB1–AB13** | *(Retained from Investigation 003, with `AB10` sharpened to 1-variable unary / 2-variable dummy binary encoding and `AB8` updated to `S=(p,n,Γ)`)* | See Investigation 003 Ledger | See Investigation 003 Ledger | See Investigation 003 Ledger | Math / Op / Emp |
| **AB14** | Minimum quotient cardinality $\Rightarrow$ unique coarsest equivalence | `CM_inf` ($\mathbb{N}$, `⌊n/2⌋`, both $\aleph_0$) | Minimum cardinality selects unique coarsest iff coarsest quotient is **finite** | $|H/{\equiv}| < \infty$ | Math |
| **AB15** | Pointwise correctness in $w_0$ $\Rightarrow$ uniform or certified operational availability | `CM_acc` ($P_{\text{guess}}=0$ on 2-bit parity) | Separate pointwise, uniform, certified, resource-bounded, and accidental correctness (`T2R`) | Explicit $(W, r, \text{Check}, B)$ | Math, Op, Emp |
| **AB16** | $y \in W(L)\setminus W(U)$ $\Rightarrow$ $\exists$ non-empty $\Phi_1$ accepting $y$ | `CM_emptyL` ($L=\emptyset, U=\{\phi_1\}, A(\phi_1)=\{0\}, y=1$) | Requires $L \neq \emptyset$ OR $y \in \bigcup_U A(\phi)$, plus subset-freedom (`T3b`) | Non-emptiness + subset-freedom | Math, Op |
| **AB17** | More observations can repair any failing decision-rule problem | `T4b` Case 1 ($A(w_0) = \emptyset$) | Observation refinement repairs pure observation obstructions ONLY, never pointwise infeasibility | $\forall w,\ A(w) \neq \emptyset$ | Math, Op, Emp |
| **AB18** | Inclusion-minimal certificate $\Rightarrow$ minimum-cardinality / min-cost / least | `CM_min6` ($Y=\{0,1,2\}$, size 3 acq `3` vs size 2 acq `101`) | Inclusion-minimal guarantees $|J| \le |Y|-|W|$ (`T5b`), NOT min-card, min-cost, or uniqueness | Separate optimization objectives | Math, Op |
| **AB19** | Formal obstruction removed ($\neg O(r(S))$) $\Rightarrow$ valid repair of $D_0$ | `CM_conc` ($q(0)=q(1)$ hides $\{0\}\cap\{1\}=\emptyset$) & Case 2 theorem weakening | Valid repair requires explicit **demand-preservation / back-transport** (`K18`) | $\mathcal{D}_{\text{protected}}$ invariance under $r$ | Math, Op, Emp |
| **AB20** | Successful repair $\Rightarrow$ unique correct causal diagnosis | `CM_common_rep` & `CM_multi` & Case 1 baking water bath | Common repair $r \in \bigcap B(m)$ succeeds across incompatible causes without identifying which held | Diagnostic separation requires extra evidence | Op, Emp |
| **AB21** | Fewer obstructions / fewer alternatives $\Rightarrow$ monotone progress | `CM_newobs` & retracting wrong exclusion ($|U|$ grows toward truth!) | Progress is well-defined only via an explicit well-founded measure or declared evaluation profile $\mathcal{E}$ (`K17`) | Explicit $\mathcal{E}$ + well-foundedness | Math, Op, Emp |
| **AB22** | Unanimous producer agreement + consistency $\Rightarrow$ empirical truth | `CM_cons` (shared $+1$ offset across $P_1, P_2, P_3$) | Consensus establishes social/internal alignment, NOT empirical correctness without independent calibration | External falsifiable calibration | Emp |
| **AB23** | Joint probability-table obstruction $\Rightarrow$ unique physical ontology | `T11` (`17/40, 3/40` table, $S = 14/5 > 2$) | Proves failure of a single joint distribution on $\{-1,+1\}^4$ under supplied binding; does not uniquely select a physical ontology | Separate table obstruction, model class, and ontology | Math, Emp |

---

### G. Diagnostic and Repair Matrix (Investigation B — All 12 Obstruction Loci)

| # | Failure Locus | Explicit Finite Witness / Obstruction | What It Establishes / Does NOT Establish | Discriminating Evidence Needed | Permitted Repair | Protected Demands & Repair Failure Condition |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **1** | **Incorrect record** | Sensor logs `v=1` when actual `v=0`, causing $\{1\}\cap\{0\}=\emptyset$ | Establishes clash in recorded data; NOT whether other sensor is wrong | Independent re-read / sensor self-test | Replace corrupted record | Protects true target $D_0$; fails if new read is also corrupted |
| **2** | **Incorrect association** | Anonymous `"0"` attached to $s_0$ (`CM9`) creating spurious clash | Establishes conflict under $\alpha_0$; NOT that sources conflict | Channel ID tag / active ping test | Re-bind via $\Psi \subseteq \Phi_0 \times \mathcal{A}$ | Protects source-specific demand; fails if ping uncalibrated |
| **3** | **Incorrect admission warrant** | Bogus $\beta \notin \Phi$ in $L$ with $A(\beta)=\{1\}$ (`CM_M123` $M_2$) | Establishes $W(L)=\emptyset$; NOT $W(\Phi)=\emptyset$ | Audit warrant $\gamma(\beta)$ | Retract $\gamma(\beta)$ (`L → L \ {β}`) | Protects soundness of $L \subseteq \Phi$; fails if $\beta$ was actually valid! |
| **4** | **Incorrect exclusion warrant** | True $\phi_2 \in \Phi$ wrongly excluded from $U$ (`CM_NW`) | Causes **false positive** $0 \in W(U)$ (invisible to $W(L)$!) | Counter-observation witnessing $\phi_2$ | Retract exclusion (`U → U ∪ {φ_2}`) | Protects soundness of $\Phi \subseteq U$; fails if other $\phi_3$ still omitted |
| **5** | **Insufficient observation** | $A(w_0)=\{0\}, A(w_1)=\{1\}, r(w_0)=r(w_1)$ (`T4b` Case 2) | Establishes no $f(r(w))$ works; NOT that $w_0$ is unsolvable | New probe separating $w_0, w_1$ | Refine $r \to r'$ | Protects $D_0$; fails if probe exceeds budget (`CM_cost`) or unavailable |
| **6** | **Insufficient answer language** | $Y=\{0,1\}, A(\alpha)=\{0\}, A(\beta)=\{1\}$ while `2` solves both (`CM_expY`) | Establishes no solution *in $Y$*; NOT no solution anywhere | Construct/test candidate $y_{\text{new}} \notin Y$ | Expand $Y \to Y \cup \{y_{\text{new}}\}$ | Protects original demand semantics (`K18`); fails if $y_{\text{new}}$ violates $D_{\text{bin}}$ (`CM_newobs`) |
| **7** | **Insufficient permitted operations** | State $s_0$ with only action `a` (`s_0 ⇀ s_1` bad), target $s_2$ unreachable | Establishes unreachability under $\text{Act}$; NOT impossibility of $s_2$ | Test whether new action `b` is physically/logically legal | Expand $\text{Act} \to \text{Act} \cup \{b\}$ | Protects safety/admissibility rules; fails if `b` violates constraints |
| **8** | **Inadequate comparison language** | `0°C` vs `273.15 K` disjoint as raw strings (`CM_unit`) | Establishes mismatch under naive `=`; NOT physical conflict | Calibration/unit equivalence proof | Apply translation $\tau$ / lawful quotient $q$ | Protects all $d \in \mathcal{D}_{\text{protected}}$; fails if $q$ collapses a protected distinction (`CM_conc`) |
| **9** | **Incorrect adequacy criterion** | $A(\phi)$ over-constrained (`|v₁-v₂| ≤ 0` on noisy instrument) | Establishes failure under strict $A$; NOT under true tolerance | Tolerance calibration / specification review | Revise $A \to A'$ (explicitly logged!) | **Must flag demand revision** (`D_0 → D'_0`); fails if disguised as solving $D_0$ |
| **10** | **Jointly impossible demand** | Pointwise $A(w_0) = \emptyset$ (`T4b` Case 1) or $x=0 \land x=1$ | Establishes true impossibility for $D_0$; NOT that a weaker $D'$ fails | Proof of $A(w_0)=\emptyset$ | Emit typed `OBSTRUCTION` / negotiate weaker $D'$ | Protects honesty (no false accept); unremovable for original $D_0$ |
| **11** | **Resource-limited acquisition** | 2-bit parity under 1-probe budget (`CM_acc`) | Establishes $\neg O_R$ at budget `B=1`; NOT $\neg R^+$ | Budget audit / query lower bound | Increase budget (`B: 1 → 2`) or allow refusal | Protects certified soundness; fails if extra probes unobtainable |
| **12** | **Invalid reasoning / certificate** | Flawed proof claiming $W(L)=\emptyset$ when $0 \in A(\alpha)\cap A(\beta)$ | Establishes checker rejection; NOT truth or falsity of $W(L)=\emptyset$ | Independent deterministic re-check | Discard invalid certificate & re-derive | Protects verification integrity; fails if checker itself is buggy |

*(Note on exhaustiveness & overlap: This 12-locus taxonomy is **NOT** claimed universally exhaustive outside our modeled state `(L, U, A, Y, Act, r, Check, B)`; Loci 1–2 can manifest as 3 or 9 inside `(L, U, A)`, and multiple loci can occur simultaneously as proved by `CM_multi`!)*

---

### H. Recursive Investigation Results (Investigations G & H)

1. **Reapplication of the Obstruction Calculus (`PROVED` conditionally, `T9`):** The demand to choose a warranted repair (`D_1`) under diagnostic ambiguity (`M`) obeys the **exact same observation-fiber theorem (`T4`)** as the primary demand (`D_0`). Consequently, diagnostic obstruction (`O_1`) and common-repair solvability without unique diagnosis (`CM_common_rep`) emerge from the identical mathematical structure.
2. **Genuine Structure vs. Relocation (`PROVED`):** The recursion yields genuine structure (unifying observation obstruction, diagnostic obstruction, and repair obstruction under one fiber criterion), **but it does NOT eliminate meta-commitments**: every level $k \to k+1$ must supply a new model $(M_{k+1}, \mathcal{R}_{k+1}, B_{k+1}, r_{k+1})$. Without an explicit base stopping admission or budget cap, recursion relocates warrant upward indefinitely (`CM_reg`).
3. **Six Finite Dynamics Realized:** One-step termination (`r_0 → r_id`); multi-stage diagnostic termination (`CM_M123` + `check_warrant(β)` → retract $\beta$ → `y=0`); finite 2-cycle (`CM_cyc`: retract/re-read loop); new-obstruction creation (`CM_newobs`: `Y`-expansion breaks $D_{\text{bin}}$); infinite meta-regress (`CM_reg`); and terminal unrepairable refusal (`A(w_0) = \emptyset`, $\mathcal{R} = \emptyset$).
4. **Termination & Progress (`T10`):** Strong normalization is equivalent to well-foundedness of $\leftarrow$ (ordinal ranking function). Naive scalar counts (remaining obstructions, $|U|$, retained distinctions) are **non-monotone** and cannot serve as universal progress measures.
5. **Learning vs. Mere Change (Investigation H):** Every single naive criterion (1–8) admits both a meaningful instance and a misleading counterexample:
   - *More demands satisfied* (misleading if achieved by weakening demands / concealing obstructions);
   - *Fewer distinctions* (misleading if erasing a distinction needed by a protected/future demand);
   - *More distinctions* (misleading if memorizing irrelevant noise raising cost, `CM_cost`);
   - *New operations enabled* (misleading if introducing unsound/unwarranted shortcuts);
   - *Existing conclusions preserved* (misleading if preserving stale conclusions after world change!);
   - *Same failure caught cheaper* (misleading if overfit to one cached string that misses new failures);
   - *New failure mode detectable* (misleading if achieved via hair-trigger false alarms refusing valid answers);
   - *Better self-insufficiency recognition* (misleading if collapsing into universal refusal!).
   - **Surviving exact notion:** Learning is **strictly relative to an explicit evaluation profile $\mathcal{E}$ (`K17`)** — Pareto improvement (preserving protected demands and warrant integrity while strictly improving at least one target/cost/detection axis on unseen cases), requiring NO global scalar objective and NOT requiring monotonic growth of retained information.

---

### I. Cross-Domain Findings (Investigation J — Four Cases)

1. **Case 1 — Baking (Finite Model):** Observed outcome `fail = dense_burnt` is produced identically by $m_1$ (excess flour), $m_2$ (misread cup unit), $m_3$ (oven $+50^\circ$F), and $m_4$ (impossible target `crisp_and_molten`). Switching to a tested lower-temp water-bath protocol lies in $B(m_1) \cap B(m_3)$ (fixes the batch across two incompatible causes!) without ever diagnosing whether the oven or measurement was at fault (`CM_common_rep`). Abstract model compatibility $\neq$ culinary evidence.
2. **Case 2 — Mathematical Proof (Repair vs. Theorem Replacement):** Six distinct failure loci separated (`false target`, `insufficient assumptions`, `inadequate intermediate representation`, `missing lemma`, `invalid step`, `budget exhaustion`).
   - *Theorem replacement:* Facing unprovable `∀ n, op 0 n = n` (for arbitrary `op`) and adding `op = Nat.add` changes the proposition (`D_0 → D'_0`).
   - *Proof repair preserving $D_0$:* Replacing brute-force expansion of `(10)^N` with the `(first, last, count)` summary proves the **exact same theorem $D_0$** unchanged!
3. **Case 3 — Experimental Comparison:** Reconciling `(Lab1: 10, Lab2: 25)` under `|v_1 - v_2| ≤ 1` admits association swap, $+15$ offset, unit mismatch, or physical drift. Measuring a **within-lab difference** (`state_B - state_A = +5` in both labs) resolves the differential demand `Δ = +5` **without** resolving whether the raw discrepancy was an offset or a unit zero-point!
4. **Case 4 — Finite Quantum Probability Table (`T11`):** Using ONLY exact rationals $\frac{17}{40}$ and $\frac{3}{40}$, `T11` proves that locally valid, pairwise marginal-consistent (no-signalling) tables can have **zero** joint non-negative distribution on $\{-1, +1\}^4$ ($S = \frac{14}{5} > 2$). This cleanly separates: (i) proved failure of the joint representation, (ii) potential failure of binding/measurement-independence assumptions, (iii) refutation of the local factorizable model class, and (iv) physical ontology (strictly **undetermined** by the finite table alone!).

#### What Genuinely Survives All Four Domains
Only **three** formal structures survived all four domains without conflating their verification mechanisms or ontologies:
1. **Detection $\neq$ Diagnosis $\neq$ Repair (`T9`, `CM_M123`, `CM_common_rep`):** Across baking, proofs, lab comparisons, and finite probability tables, observing an obstruction never by itself uniquely identifies its cause, and a valid next step (common modification, differential invariant, model-class rejection) can sometimes proceed without unique diagnosis.
2. **Pointwise vs. Observation-Mediated Obstruction (`T4b`):** In all four domains, some failures vanish under finer observation/representation while others (impossible recipe demand, false theorem, genuine no-joint-distribution table under fixed binding) cannot be removed merely by reading more finely within the same model class.
3. **Preservation vs. Replacement Boundary (`K18`, `CM_conc`):** In all four domains, every transformation $S \to S'$ faces the identical test: did it actually solve the **original demand** $D_0$ (representation/proof repair), or did it silently alter $D_0$ into a different question (theorem replacement, demand concealment, ontology leap)?

---

### J. Earliest Unresolved Boundary

Auditing every candidate locus — warrant, demand, comparison, diagnosis, transformation, preservation, and progress — pinpoints the **earliest unresolved commitment** at **faithful demand-preservation across a transformation (`K18`)**:

- In Rounds 000–004, we successively avoided needing a unique correspondence (`T2R`), an exhaustive alternative universe (`T3b`, `T5b`), a unique diagnosis (`T9`), and a global scalar objective (`K17`).
- **Yet EVERY remaining construction in Investigation 004 breaks down immediately at the single hinge `S → r(S)`:**
  - In **Investigation C & E**, distinguishing genuine repair from obstruction concealment (`q(0) = q(1)`) requires knowing whether `r` preserved `D_0`!
  - In **Investigation D & G**, defining `B(m)` (acceptable repairs) and ensuring that solving meta-demand `D_1` actually advances `D_0` requires knowing that `D_1` transports faithfully back to `D_0`!
  - In **Investigation H**, distinguishing *learning* from *mere change* requires knowing that the protected demands $\mathcal{D}_{\text{protected}}$ in $S'$ are still the *same* demands as in $S$!
  - In **Investigation J (Case 2 & Case 4)**, separating proof repair from theorem replacement, and representation failure from ontology change, turns entirely on what preserves the original obligation when the representation, answer space, or comparison language changes!

Currently, preservation of $D_0$ across $S \to S'$ is merely **stipulated** via an ungrounded transport map $\tau$ (`RPC`) — we have not established what minimal mathematical and evidentiary structure warrants that a transformed demand $D'$ in $S'$ is faithful to $D$ in $S$ rather than a covert weakening or replacement.

---

### K. Next Investigation

**When a transformation alters a representation, answer space, assumption set, or comparison language from $S$ to $S'$, what minimal mathematical and evidentiary structure warrants that a demand $D'$ evaluated in $S'$ faithfully preserves — rather than silently weakens, conceals, or replaces — the original demand $D$ in $S$?**

---

## Response and Prompt 3

# Foundational Investigation 004 — Review and Prompt 005

## 1. Overall assessment

Gemini has reached a foundational boundary that deserves sustained investigation before we proceed further.

We now have a conditional mathematical calculus for detecting obstructions, diagnosing them and selecting repairs. However, we cannot yet establish that a transformation which removes an obstruction has answered the original question.

The distinction is:

\[
\boxed{
\text{Removing an obstruction}
\neq
\text{Removing the obligation that exposed it}.
}
\]

Gemini identifies this as commitment **K18 — faithful demand-preservation across transformations**. It acknowledges that preservation is currently stipulated through a transport relation rather than independently established. 

This is directly relevant to our broader research:

| Programme | Preservation question |
|---|---|
| The One | What survives the introduction of a new distinction? |
| Aleph | What survives translation into a mathematical language? |
| LFI | What must survive the elimination of representational structure? |
| LGGR | What survives passage between local and joint presentations? |
| Projection Obstruction | What survives projection, and what becomes inaccessible? |
| Intermediate representation | What survives normalization, compression and compilation? |
| Omega Engine | What survives a transformation undertaken in response to failure? |

These are related questions. We have not yet established that they are instances of one universal theorem.

---

# 2. Mathematical review

| Result | Subject | Verdict |
|---|---|---|
| T1R | Coarsest operational equivalence | **ACCEPTED WITH CORRECTION** |
| T2R | Operational availability distinctions | **ACCEPTED — RESTRICTED** |
| T3b | Exact uncertainty regions | **ACCEPTED WITH CORRECTION** |
| T4b | Pointwise versus observation obstruction | **ACCEPTED** |
| T5b | Bound on every inclusion-minimal certificate | **ACCEPTED** |
| T8R | Current support versus retained history | **PARTIALLY ACCEPTED** |
| T9 | Repair selection as an observation-mediated demand | **ACCEPTED** |
| T10 | Termination and well-foundedness | **ACCEPTED — RESTRICTED** |
| T11 | Finite probability-table obstruction | **ACCEPTED** |
| K17 | Learning relative to an evaluation profile | **DEFINED, NOT DERIVED** |
| K18 | Faithful demand transport | **OPEN** |

## 2.1 T1R — A remaining quantifier error

Gemini correctly proves that the operationally closed residual equivalence is uniquely coarsest.

However, it claims in several places that minimum-cardinality uniqueness holds **if and only if** the coarsest quotient is finite. 

The reverse implication is false.

### Counterexample

Let:

\[
H=\mathbb N,
\qquad
d(n)=n.
\]

Then:

\[
n\equiv_d m\iff n=m.
\]

The coarsest adequate equivalence is equality.

Its quotient is infinite:

\[
|H/{\equiv_d}|=\aleph_0.
\]

Nevertheless, there is no strictly finer equivalence than equality.

Therefore, it is also the unique adequate equivalence of minimum quotient cardinality.

### Correct theorem

- Finite coarsest quotient cardinality guarantees uniqueness of the minimum-cardinality adequate equivalence.
- Infinite coarsest quotient cardinality does not guarantee uniqueness.
- Infinite coarsest quotient cardinality does not preclude uniqueness.

**Antibody:** Do not promote a sufficient condition into a necessary condition merely because its absence permits a counterexample.

---

## 2.2 T2R — Correctness and certification

The five-way separation is useful and should be retained.

However, the certification example requires a more explicit computational model.

If:

\[
r(w)=w,
\qquad
P(w)=w,
\]

then a sound checker could simply verify:

\[
P(w)=w.
\]

Gemini's example establishes that a particular procedure can return a correct answer without satisfying a particular certificate protocol. It does not establish that the problem is intrinsically difficult to certify.

We must distinguish:

| Property | Meaning |
|---|---|
| Correct output | The answer satisfies the demand. |
| Certified output | A supplied checker accepts a valid certificate. |
| Certifiable output | Some permitted certificate exists. |
| Accessible certificate | A permitted actor can obtain it. |
| Efficiently accessible certificate | It can be obtained within a specified budget. |

This distinction will matter when we eventually construct reasoning systems that operate without an LLM.

---

## 2.3 T3b — The uncertainty partition can be strengthened

Gemini correctly establishes:

\[
Y=P\sqcup M\sqcup N.
\]

However, its discussion of correlated alternatives contains a mistake.

Its counterexample CM_corr permits only:

\[
\Phi_1=L
\]

and:

\[
\Phi_2=U.
\]

Both endpoints remain admissible. Consequently, the original answer-by-answer exactness result still holds.

What fails is the realizability of arbitrary intermediate answer sets, not the realizability of acceptance and rejection for each unresolved answer. 

### Stronger formulation

Let:

\[
\mathfrak F\subseteq\mathcal P(U)
\]

be the nonempty family of admissible target collections.

Define:

\[
P^*=\bigcap_{\Phi\in\mathfrak F}W(\Phi),
\]

\[
N^*=Y\setminus\bigcup_{\Phi\in\mathfrak F}W(\Phi),
\]

and:

\[
M^*=
\left(\bigcup_{\Phi\in\mathfrak F}W(\Phi)\right)
\setminus
\left(\bigcap_{\Phi\in\mathfrak F}W(\Phi)\right).
\]

Then:

\[
\boxed{Y=P^*\sqcup M^*\sqcup N^*.}
\]

This partition is exact by construction.

Every \(y\in M^*\) is accepted universally within at least one admissible target collection and rejected within another.

The previous sandwich partition is a conservative approximation when the complete family \(\mathfrak F\) is unavailable.

This produces a useful distinction between:

- Exact semantic uncertainty.
- Representable uncertainty.
- Operationally discoverable uncertainty.

**Status: PROVED under the supplied family semantics.**

The acquisition of \(\mathfrak F\) remains unresolved.

---

## 2.4 T4b — Two obstruction classes

**Accepted.**

Within the finite observation-mediated decision model, mathematical failure is exhaustively classified as either pointwise infeasibility or pure observation obstruction.

The important qualification is that the identity observation:

\[
r_{\mathrm{id}}(w)=w
\]

is a mathematical construction, not necessarily an available operation.

Therefore:

\[
\boxed{
\text{Information sufficient in principle}
\neq
\text{Information obtainable in practice}.
}
\]

This is another instance of the distinction between existence and acquisition.

---

## 2.5 T5b — Every irredundant certificate is bounded

This is the strongest new combinatorial result.

For:

\[
W=\bigcap_{i\in I}A_i,
\]

every inclusion-minimal intersection-preserving subfamily \(J\) satisfies:

\[
\boxed{|J|\leq |Y|-|W|.}
\]

The proof assigns each indispensable constraint a private excluded witness. Different indispensable constraints require different witnesses. 

This is stronger than merely establishing the existence of a small certificate.

### Dual formulation

Define:

\[
B_i=Y\setminus A_i.
\]

Then:

\[
Y\setminus W=\bigcup_{i\in I}B_i.
\]

The theorem becomes a statement about irredundant covers:

\[
J\text{ irredundant}
\implies
|J|\leq
\left|\bigcup_{i\in J}B_i\right|.
\]

Every indispensable component contributes something that no other retained component contributes.

That is a precise mathematical meaning of indispensability.

### Remaining corrections

Gemini's claim that all six minimality notions are pairwise distinct is not established by CM_min6. Some optima coincide in its example, and a least subfamily does not exist at all.

Additionally, its claimed:

\[
O(|I|\cdot |Y|)
\]

greedy pruning complexity requires an implementation argument.

Such a bound is achievable for explicitly represented finite sets using exclusion counts, but the algorithm and computational model must be supplied.

---

## 2.6 T8R — History and current support

The separation between current support and retained derivational history is accepted.

However:

\[
S=(p,n,\Gamma)
\]

does not necessarily determine which derivations are suspended.

Consider two retained derivations:

\[
\{\gamma_1\}\vdash C,
\qquad
\{\gamma_2\}\vdash C.
\]

In one state, only \(\gamma_1\) is active.

In another state, only \(\gamma_2\) is active.

Both states have:

\[
(p,n)=(1,0)
\]

and identical retained derivations \(\Gamma\).

But different derivations are suspended.

We require the active warrant set \(V\), or equivalent information:

\[
S=(V,\Gamma).
\]

Current support and suspended status can then be derived.

This is precisely the kind of redundancy elimination we want.

Rather than prematurely choosing a state enumeration, determine which quantities are derivable from which other quantities.

---

## 2.7 T9 — Repair selection

**Accepted.**

The reduction of repair selection to the observation-fiber theorem is exact:

\[
\exists f\ \forall m,\quad f(r(m))\in B(m)
\]

if and only if:

\[
\forall z\in r(M),\quad
\bigcap_{m\in r^{-1}(z)}B(m)\neq\varnothing.
\]

It establishes that unique diagnosis is not necessary for universally acceptable repair. 

But the mathematical result is conditional on the supplied acceptable-repair sets \(B(m)\).

It does not establish how those sets are obtained or whether they preserve the original demand.

That is the next boundary.

---

## 2.8 T10 — Termination

The termination theorem is correct in its intended classical setting, with the appropriate set-theoretic assumptions.

Two qualifications remain:

1. The equivalence between absence of infinite paths and well-foundedness requires care in constructive settings and settings without dependent choice.
2. A ranking function proves termination, not successful completion.

An investigation can terminate because it:

- Solved the demand.
- Exhausted its budget.
- Reached an irreparable obstruction.
- Lost access to required evidence.
- Incorrectly declared success.

Termination and adequacy must remain separate.

A decreasing ordinal measure is not automatically a measure of learning.

---

## 2.9 T11 — Finite probability-table obstruction

**Accepted.**

Gemini has produced a clean exact-rational CHSH obstruction without importing Hilbert spaces or physical ontology. Pasted text(20261228-184344).txt

The local tables are:

| Context | \(++\) | \(+-\) | \(-+\) | \(--\) |
|---|---:|---:|---:|---:|
| 00 | 17/40 | 3/40 | 3/40 | 17/40 |
| 01 | 17/40 | 3/40 | 3/40 | 17/40 |
| 10 | 17/40 | 3/40 | 3/40 | 17/40 |
| 11 | 3/40 | 17/40 | 17/40 | 3/40 |

Every table is locally valid.

Every overlapping single-variable marginal agrees.

Nevertheless:

\[
S=\frac{14}{5}>2.
\]

Therefore, no nonnegative joint distribution over the four consistently identified binary variables reproduces these tables.

This is an exact example of **local green, global red**.

### A further exact result

We can strengthen the result from qualitative obstruction to quantitative obstruction.

Let \(Q\) be any four-context family admitting a joint distribution.

Define:

\[
\epsilon=\max_{x,y}
\operatorname{TV}(P_{xy},Q_{xy}).
\]

Since each correlator is the expectation of a function bounded by \(1\) in absolute value:

\[
|E_{xy}(P)-E_{xy}(Q)|\leq 2\epsilon.
\]

Consequently:

\[
|S(P)-S(Q)|\leq8\epsilon.
\]

But:

\[
S(P)-S(Q)\geq\frac{14}{5}-2=\frac45.
\]

Thus:

\[
\boxed{\epsilon\geq\frac1{10}.}
\]

The supplied local probability tables are at least \(1/10\) away, in maximum contextwise total variation distance, from any jointly representable family.

**Status: PROVED.**

This gives us a quantitative obstruction certificate rather than merely a failed existence claim.

---

# 3. The next foundational boundary

## Preservation without persistent identity

Gemini proposes investigating faithful transport of demands.

We should go further.

The language of faithful transport already suggests that something persists across the transformation.

But what persists?

- The syntax?
- The answer?
- The acceptable-answer set?
- The obligation?
- The verification procedure?
- The consequences?
- The empirical interpretation?

We must not introduce an abstract persistent demand-object merely to explain preservation.

The question is whether preservation can be established entirely through comparisons between presentations.

This returns us to one of the original foundational problems.

\[
\boxed{
\text{Can preservation be witnessed without presupposing identity?}
}
\]

---

# 4. A mathematical starting point for Investigation 005

Consider two supplied presentations:

\[
P=(X,Y,A),
\]

\[
P'=(X',Y',A').
\]

Here:

\[
A(x)\subseteq Y,
\qquad
A'(x')\subseteq Y'.
\]

Suppose we are supplied with comparison maps:

\[
u:X\to X',
\qquad
v:Y\to Y'.
\]

There are at least three distinct preservation properties.

### Forward preservation

\[
y\in A(x)
\implies
v(y)\in A'(u(x)).
\]

Every original acceptable answer remains acceptable after translation.

But new, previously unacceptable answers might become acceptable.

### Reflection

\[
v(y)\in A'(u(x))
\implies
y\in A(x).
\]

A translated answer cannot become acceptable unless its original was acceptable.

But some original acceptable answers might be lost.

### Exact preservation

\[
\boxed{
y\in A(x)
\iff
v(y)\in A'(u(x)).
}
\]

This preserves and reflects acceptability on the translated image.

Yet even this is insufficient to establish full equivalence between the two problems.

## Counterexample: exact preservation with new answers

Let:

\[
X=X'=\{\star\},
\]

\[
Y=\{0\},
\qquad
Y'=\{0,1\}.
\]

Set:

\[
A(\star)=\varnothing,
\qquad
A'(\star)=\{1\},
\]

with:

\[
v(0)=0.
\]

Then exact preservation holds:

\[
0\in A(\star)
\iff
0\in A'(\star).
\]

Both sides are false.

Nevertheless:

\[
A(\star)=\varnothing,
\qquad
A'(\star)\neq\varnothing.
\]

The original problem is unsatisfiable, while the transformed problem is satisfiable.

Thus:

\[
\boxed{
\text{Exact preservation on an image}
\not\Rightarrow
\text{Preservation of solvability}.
}
\]

Additional coverage or back-translation conditions are required.

This is the next mathematical problem I want Gemini to investigate.

---

# 5. Updated cumulative ledger

| ID | Result | Status |
|---|---|---|
| F038 | Finite coarsest quotient guarantees minimum-cardinality uniqueness. | **PROVED** |
| F039 | Infinite quotient cardinality does not determine uniqueness. | **PROVED** |
| F040 | Exact uncertainty can be defined over admissible target collections. | **PROVED** |
| F041 | Every inclusion-minimal finite intersection certificate obeys the cardinality bound. | **PROVED** |
| F042 | Every indispensable constraint has a private excluded witness. | **PROVED** |
| F043 | Current support does not determine active derivational dependencies. | **PROVED** |
| F044 | Repair selection admits the same fiber characterization as primary decision problems. | **PROVED — CONDITIONAL** |
| F045 | Successful repair need not identify a unique cause. | **PROVED — CONDITIONAL** |
| F046 | Termination does not imply adequacy. | **PROVED — SEPARATION** |
| F047 | Locally consistent probability tables need not admit a joint distribution. | **PROVED** |
| F048 | The supplied probability tables have joint-representation distance at least \(1/10\). | **PROVED** |
| F049 | Exact preservation on translated images does not imply preservation of solvability. | **PROVED** |
| F050 | Faithful preservation can be established without persistent identity. | **OPEN** |
| F051 | Learning can be characterized through preservation and warranted extension. | **CONJECTURED** |

---

# 6. Prompt 005

# FOUNDATIONAL INVESTIGATION 005

## Preservation, transport, translation, and identity

### SYSTEM INSTRUCTIONS

You are an independent mathematical interlocutor participating in a sustained foundational investigation into mathematics, representation, computation and knowledge.

Your responsibility is to discover exact mathematical structure and expose unjustified commitments.

Do not defend previous conclusions merely because they belong to the developing investigation.

Do not assume a unique foundation exists.

Do not assume all investigated phenomena share a common ontology.

Do not introduce persistent identity merely to explain preservation.

Distinguish structures supplied by the investigative language from structures established within the investigated phenomenon.

Use the evidentiary classifications:

- SUPPLIED
- ASSUMED
- DEFINED
- DERIVED
- PROVED
- CHECKED
- CONJECTURED
- OPEN
- WITHDRAWN

Every theorem must expose its premises.

Every impossibility result must identify its scope.

Every minimality result must identify its comparison relation.

Every complexity result must identify its computational model and cost measure.

Do not confuse:

- Identity with correspondence.
- Correspondence with equivalence.
- Equivalence with preservation.
- Preservation with reflection.
- Reflection with completeness.
- Exactness on an image with global exactness.
- Translation existence with translation acquisition.
- Preservation of answers with preservation of demands.
- Preservation of demands with preservation of phenomena.
- Successful transformation with legitimate transformation.
- Termination with successful completion.
- Change with learning.

Do not introduce a privileged observer, global certifier, completed alternative universe, universal comparison language, persistent object identity or common underlying carrier without explicitly accounting for that commitment.

Do not produce a literature survey.

Do not produce an implementation architecture.

Prefer exact finite constructions, complete proofs and explicit countermodels.

Do not manufacture closure.

---

# PART I — REQUIRED CORRECTIONS TO INVESTIGATION 004

## Correction 1 — Infinite minimum-cardinality uniqueness

Your T1R theorem establishes that a finite coarsest adequate quotient guarantees uniqueness of the minimum-cardinality adequate equivalence.

It does not establish the converse.

Consider:

\[
H=\mathbb N,\qquad d(n)=n.
\]

Equality is the coarsest adequate equivalence.

Its quotient is infinite, but no strictly finer equivalence exists.

Correct T1R and AB14.

Distinguish sufficient conditions from necessary conditions.

## Correction 2 — Certification versus certifiability

Your T2R separation is useful.

However, a procedure failing to produce a certificate under a supplied protocol does not establish intrinsic difficulty of certification.

Distinguish:

1. Correct output.
2. Certified output.
3. Existence of a permitted certificate.
4. Operational acquisition of a certificate.
5. Acquisition within a specified resource budget.

Construct explicit finite examples separating these notions.

Specify the checker, permitted certificate language and actor operations.

## Correction 3 — Correlated target collections

Your CM_corr does not refute answer-by-answer exactness when both endpoints L and U remain admissible.

It refutes realizability of arbitrary intermediate answer sets.

Repair this distinction.

Let:

\[
\mathfrak F\subseteq\mathcal P(U)
\]

be a supplied nonempty family of admissible target collections.

Define:

\[
P^*=\bigcap_{\Phi\in\mathfrak F}W(\Phi),
\]

\[
N^*=Y\setminus\bigcup_{\Phi\in\mathfrak F}W(\Phi),
\]

\[
M^*=
\left(\bigcup_{\Phi\in\mathfrak F}W(\Phi)\right)
\setminus
\left(\bigcap_{\Phi\in\mathfrak F}W(\Phi)\right).
\]

Prove the exact partition theorem.

Compare this partition with the previous lower/upper sandwich partition.

Determine necessary and sufficient conditions for the partitions to coincide.

Distinguish mathematical exactness from operational availability.

## Correction 4 — Certificate minimality and acquisition

Your T5b theorem is accepted.

Investigate its dual formulation as an irredundant cover theorem.

Withdraw the claim that CM_min6 establishes six pairwise-distinct optima.

Some optima coincide, and the least subfamily does not exist.

Construct separate counterexamples where required.

Supply an explicit exclusion-count algorithm establishing the claimed linear-in-table-size greedy pruning complexity, or withdraw the complexity claim.

Distinguish acquisition cost, representation size, extraction cost and verification cost.

## Correction 5 — Active warrants and retained derivations

Your T8R theorem requires an additional qualification.

The state:

\[
(p,n,\Gamma)
\]

does not necessarily determine which retained derivations are suspended.

Consider:

\[
\{\gamma_1\}\vdash C,
\qquad
\{\gamma_2\}\vdash C.
\]

Construct two states with identical current support and retained derivations but different active warrants.

Investigate the representation:

\[
S=(V,\Gamma),
\]

where V records active warrants.

Determine which status quantities can be derived from this representation.

Investigate whether any further redundancy can be eliminated.

Do not assert minimality without a specified preservation demand.

## Correction 6 — Termination versus successful completion

Your T10 theorem is accepted in its appropriate classical set-theoretic setting.

Explicitly identify the assumptions needed to pass between absence of infinite paths and well-foundedness.

Distinguish:

- Termination.
- Successful termination.
- Warranted refusal.
- Budget exhaustion.
- Loss of evidence.
- Incorrect declaration of success.

Prove that a decreasing ranking function need not establish progress toward the original demand.

## Correction 7 — Quantitative probability-table obstruction

Your T11 exact-rational probability-table obstruction is accepted.

For any jointly representable context family Q, define:

\[
\epsilon=
\max_{x,y}\operatorname{TV}(P_{xy},Q_{xy}).
\]

Using:

\[
|E_{xy}(P)-E_{xy}(Q)|\leq2\epsilon,
\]

investigate the lower bound:

\[
\epsilon\geq\frac1{10}.
\]

Prove or refute sharpness.

If the bound is sharp, supply an explicit nonnegative joint distribution attaining it.

If it is not sharp, determine the exact optimum.

Do not import a physical interpretation.

---

# PART II — CENTRAL FOUNDATIONAL QUESTION

The previous investigation established that detecting an obstruction does not determine which transformation is warranted.

It identified faithful preservation of the original demand as an unresolved commitment.

We will now investigate:

**What minimal mathematical and evidentiary structure establishes that a transformation preserves an obligation rather than merely replacing it, and can such preservation be witnessed without presupposing persistent identity?**

Do not assume that an identical demand-object persists across representations.

Do not assume that a common underlying carrier exists.

Do not assume that preservation requires an invertible transformation.

Do not assume that preservation requires retaining every distinction.

Do not assume that preservation is symmetric.

Investigate what comparisons actually establish.

---

# PART III — REQUIRED INVESTIGATIONS

## Investigation A — Preservation, reflection, and coverage

Consider two supplied presentations:

\[
P=(X,Y,A),
\]

\[
P'=(X',Y',A'),
\]

with:

\[
A(x)\subseteq Y,
\qquad
A'(x')\subseteq Y'.
\]

Initially supply maps:

\[
u:X\to X',
\qquad
v:Y\to Y'.
\]

Distinguish:

### Forward preservation

\[
y\in A(x)
\implies
v(y)\in A'(u(x)).
\]

### Reflection

\[
v(y)\in A'(u(x))
\implies
y\in A(x).
\]

### Exact preservation on the image

\[
y\in A(x)
\iff
v(y)\in A'(u(x)).
\]

### Answer coverage

Investigate whether every acceptable transformed answer has an acceptable original representative.

### Alternative coverage

Investigate whether every relevant transformed alternative has an original representative, and whether every relevant original alternative remains represented.

For every property:

- Define it precisely.
- State its logical direction.
- Determine its consequences.
- Construct finite countermodels to unsupported implications.

Investigate which combinations preserve:

1. Pointwise solvability.
2. Uniform solvability.
3. Observation-mediated solvability.
4. Non-solvability.
5. Exact acceptable-answer sets.
6. Existing obstruction certificates.
7. Existing positive certificates.

Do not assume these preservation requirements coincide.

---

## Investigation B — Exactness on an image is insufficient

Consider:

\[
X=X'=\{\star\},
\]

\[
Y=\{0\},
\qquad
Y'=\{0,1\},
\]

\[
A(\star)=\varnothing,
\qquad
A'(\star)=\{1\},
\]

with:

\[
v(0)=0.
\]

Exact preservation holds for every original answer.

Nevertheless, the transformed problem is solvable and the original is not.

Determine precisely what additional conditions prevent this discrepancy.

Investigate:

- Surjectivity of the answer translation.
- Surjectivity restricted to acceptable answers.
- A back-translation of acceptable transformed answers.
- A relation rather than a function.
- Demand-relative coverage.
- Preservation of verification witnesses.

Determine the weakest sufficient conditions within each declared model.

Do not introduce global bijectivity merely because it simplifies the proof.

---

## Investigation C — Quotienting answers and obstruction concealment

Let:

\[
q:Y\to Q
\]

be a supplied quotient or arbitrary map.

For a family of acceptable-answer sets \(A_i\subseteq Y\), investigate:

\[
q\left(\bigcap_i A_i\right)
\]

versus:

\[
\bigcap_i q(A_i).
\]

Prove the general inclusion.

Investigate the reverse inclusion.

Construct the smallest finite counterexample to equality.

For every \(z\in Q\), characterize exactly when:

\[
z\in\bigcap_i q(A_i)
\]

but:

\[
z\notin q\left(\bigcap_i A_i\right).
\]

Determine whether this discrepancy can be expressed as an obstruction inside the fiber:

\[
q^{-1}(z).
\]

Investigate necessary and sufficient conditions for a quotient to preserve joint acceptability for:

1. One supplied family of acceptable sets.
2. Every subfamily of a supplied family.
3. Every family of subsets of Y.
4. A declared collection of protected demands.

Determine when non-injective quotients are legitimate.

Determine when they conceal an obstruction.

Do not confuse a quotient being legitimate for one demand with its being legitimate for every demand.

---

## Investigation D — Quotienting alternatives

Let:

\[
p:X\to Q
\]

identify alternatives.

Investigate possible definitions of the acceptable-answer set associated with a quotient class.

In particular, compare:

\[
A_{\forall}(z)=
\bigcap_{x\in p^{-1}(z)}A(x)
\]

and:

\[
A_{\exists}(z)=
\bigcup_{x\in p^{-1}(z)}A(x).
\]

Determine which demands each construction preserves.

Construct finite examples in which:

- The intersection construction is appropriate.
- The union construction is appropriate.
- The union construction creates false universal adequacy.
- The intersection construction incorrectly represents an existential demand.
- Neither construction preserves the relevant sequential behavior.

Investigate whether quantifier polarity determines the correct aggregation rule.

Determine what happens when both existential and universal demands must be preserved simultaneously.

---

## Investigation E — Eliminate functional correspondence

The preceding investigations supplied maps between presentations.

Attempt to eliminate this commitment.

Replace:

\[
u:X\to X'
\]

with:

\[
R_X\subseteq X\times X',
\]

and replace:

\[
v:Y\to Y'
\]

with:

\[
R_Y\subseteq Y\times Y'.
\]

Investigate different preservation conditions involving:

- Every related pair.
- At least one related pair.
- Existence of compatible answer witnesses.
- Totality restricted to relevant alternatives.
- Back-translation restricted to acceptable answers.
- Preservation under all admissible correspondences.

Determine which conditions permit transport of positive certificates.

Determine which permit transport of negative certificates.

Construct examples where no canonical functional correspondence exists but the demand is nevertheless preserved.

Construct examples where a total relation is insufficient.

Investigate whether a unique correspondence can be eliminated without losing meaningful preservation.

---

## Investigation F — Preservation of demands without demand identity

Consider two separately presented demands:

\[
D
\]

and:

\[
D'.
\]

Do not assume they are identical.

Investigate whether their relationship can be established through:

1. Translation of acceptable answers.
2. Translation of unacceptable answers.
3. Translation of verification certificates.
4. Translation of obstruction certificates.
5. Preservation of permitted continuations.
6. Preservation of relevant experimental comparisons.
7. Mutual recoverability of consequences.

For each candidate:

- Supply an exact mathematical definition.
- Identify what it establishes.
- Identify what it fails to establish.
- Construct a counterexample to an unjustified identity claim.

Investigate whether two demands can be equivalent for one investigative purpose but inequivalent for another.

Construct a finite example.

Determine whether demand identity is necessary or whether a declared preservation relation is sufficient.

Do not define identity as mutual preservation without investigating the resulting equivalence relation and its limitations.

---

## Investigation G — Composition of preservation witnesses

Consider three presentations:

\[
P_0,\quad P_1,\quad P_2.
\]

Suppose a supplied transformation relates \(P_0\) to \(P_1\), and another relates \(P_1\) to \(P_2\).

Investigate when their composition preserves the original demand.

Distinguish:

- Composition of maps.
- Composition of relations.
- Composition of answer translations.
- Composition of certificate translations.
- Composition of operational simulations.
- Composition of empirical warrants.

Prove the strongest valid composition results.

Construct examples where:

1. Both transformations preserve the same declared obligation and composition succeeds.
2. Each transformation preserves a different obligation and composition fails.
3. Forward preservation composes but reflection is lost.
4. Local coverage conditions fail to provide global coverage.
5. Both transformations are mathematically valid but their empirical warrants are incompatible.

Investigate identity transformations.

Investigate associativity of the supplied composition.

Only introduce categorical terminology if the relevant objects, morphisms, identities and composition laws have actually been established.

Do not claim that an abstract category explains empirical warrant.

---

## Investigation H — Operational preservation

Static preservation of acceptable answers may fail to preserve future behavior.

Return to the supplied sequential model:

\[
(H,\Sigma,C,\mathcal D).
\]

Consider two operational presentations with different state spaces and potentially different action languages.

Investigate what additional structure is required to compare their operations.

Distinguish:

- Preservation of current answers.
- Preservation after one operation.
- Preservation under every permitted finite continuation.
- Preservation of available operations.
- Preservation of termination.
- Preservation of resource bounds.

Construct a finite example where two presentations agree on every currently requested answer but differ after a permitted operation.

Investigate whether the previous residual-equivalence construction provides the least sufficient operational distinction structure for a fixed comparison language.

Then investigate what happens when the action language itself changes.

Do not silently identify actions across different presentations.

---

## Investigation I — Warranting a translation

The previous constructions supply mathematical translation maps or relations.

Their empirical or investigative legitimacy remains unresolved.

Investigate different sources of translation warrant:

- Explicit stipulation.
- Formal proof.
- Calibration.
- Repeated comparison.
- Independent measurement.
- Reproducible intervention.
- Preservation of a declared invariant.
- Agreement between independent producers.

For each source, determine:

1. What it establishes.
2. What it cannot establish.
3. Which additional assumptions it requires.
4. Whether it can be challenged or retracted.
5. Whether its conclusions survive extension.

Construct examples where a translation preserves every available record but fails on an untested continuation.

Investigate the distinction between finite tested preservation and universally warranted preservation.

Do not assume that finite agreement establishes unrestricted equivalence.

Do not assume that mathematical invertibility establishes empirical correctness.

---

## Investigation J — Preservation and learning

Return to the question of learning from failure.

Let:

\[
S\to S'
\]

be a transformation following a witnessed obstruction.

Investigate whether learning can be characterized through two components:

1. A preservation witness for declared protected obligations.
2. A strict improvement witness for at least one declared investigative capability.

Determine what this formulation establishes.

Determine what it merely defines.

Investigate whether the improvement witness can itself be represented as an obstruction certificate that no longer applies.

Construct examples where:

- A new distinction resolves a previously obstructed demand.
- Eliminating a distinction preserves all protected demands and reduces cost.
- A transformation improves current performance but damages future capability.
- A transformation preserves current answers but invalidates their warrants.
- A transformation detects an earlier error and legitimately retracts a previously established conclusion.

Do not assume that preservation requires retaining every previous conclusion.

Distinguish preserving a demand from preserving a possibly incorrect answer to that demand.

Investigate whether correcting an earlier false conclusion can constitute preservation of the original obligation.

---

## Investigation K — Cross-domain tests

Test only mathematical constructions that survived the preceding investigations.

### Case 1 — Baking and chemistry

Construct an explicitly supplied finite model of a recipe transformation.

Distinguish preservation of:

- Ingredient quantities.
- Ratios.
- Process conditions.
- Chemical composition.
- Requested observable properties.

Construct a substitution that preserves one declared demand but fails another.

Do not infer chemical or culinary facts from an abstract finite model.

Determine which additional empirical warrants would be required.

### Case 2 — Mathematical proof

Consider a theorem represented in two different formal languages.

Distinguish:

- Translation of syntax.
- Preservation of derivability.
- Reflection of derivability.
- Preservation of semantic validity.
- Conservativity.
- Translation of proof certificates.

Construct a finite example in which a translation preserves derivability but does not reflect it.

Construct another in which a transformation adds an assumption and thereby proves a different obligation.

Determine what is required to establish that the original theorem has actually been proved.

### Case 3 — Experimental comparisons

Consider separately produced experimental records.

Do not supply a common underlying physical state space unless explicitly needed.

Investigate whether comparison relations can preserve:

- Ordering.
- Differences.
- Ratios.
- Closed comparison loops.
- Declared operational predictions.

Construct examples where an absolute-value comparison fails but a difference comparison succeeds.

Determine whether successful differential comparison establishes identity of the underlying quantities.

Do not assume it does.

### Case 4 — Finite probability tables

Return to the four exact-rational local probability tables from Investigation 004.

Investigate transformations that:

- Relabel outcomes.
- Relabel contexts.
- Forget outcomes.
- Merge outcomes.
- Change marginal-binding rules.
- Enlarge the proposed representation class.

For each transformation, determine whether the original joint-representation obstruction is:

1. Preserved.
2. Reflected.
3. Removed by a legitimate extension.
4. Concealed by forgetting.
5. Replaced by a different demand.

Do not infer physical ontology from the finite table.

### Case 5 — Computational representation

Construct two finite representations of a supplied computational problem.

One representation must retain strictly more distinctions than the other.

Determine whether the smaller representation preserves:

- Current outputs.
- Future outputs.
- Validity of operations.
- Verification witnesses.
- Resource requirements.

Investigate whether compression can be established as legitimate without reconstructing the original representation completely.

Distinguish lossless reconstruction from demand-relative preservation.

---

# PART IV — ADVERSARIAL REVIEW

Perform three independent passes.

## Reviewer

Identify the strongest exact mathematical results.

For each result, expose:

- Supplied structures.
- Required warrants.
- Derived conclusion.
- Scope.
- Preservation direction.
- Coverage requirements.
- Acquisition status.

## Adversary

Attempt to refute every substantial claim.

Search specifically for:

- Persistent identity introduced without warrant.
- Hidden common carriers.
- Hidden common answer spaces.
- Hidden correspondence maps.
- Hidden surjectivity assumptions.
- Hidden completeness assumptions.
- Hidden global certifiers.
- Confusion between preservation and reflection.
- Confusion between image exactness and global exactness.
- Confusion between pointwise and uniform coverage.
- Confusion between answer translation and certificate translation.
- Confusion between mathematical equivalence and empirical equivalence.
- Confusion between existential and universal aggregation.
- Obstructions concealed through quotienting.
- Operations silently identified across presentations.
- Composition claims with incompatible intermediate obligations.
- Learning defined circularly through improvement.
- Necessary conditions promoted from sufficient conditions.
- Unsupported minimality claims.
- Unsupported computational complexity claims.

Construct explicit countermodels.

## Response

Repair, weaken or withdraw every attacked claim as necessary.

Record all surviving dependencies.

Do not retain an unjustified claim because it provides an attractive foundational narrative.

---

# PART V — REQUIRED OUTPUT

## A. Revised commitment ledger

Retain previous identifiers where appropriate.

For every commitment, record:

- Precise meaning.
- Investigative or target level.
- Dependencies.
- Evidentiary status.
- Eliminability.
- Consequence of elimination.

Distinguish genuinely new commitments from renamed existing commitments.

## B. Corrections ledger

Respond individually to Corrections 1–7.

Mark each accepted, rejected or partially accepted.

Supply mathematical justification.

## C. Exact theorem ledger

For each theorem, provide:

- Identifier.
- Statement.
- Premises.
- Complete proof.
- Scope.
- Known limitations.

Do not mark a result PROVED if its proof depends on an omitted construction.

## D. Countermodel ledger

For each countermodel, provide:

- Identifier.
- Target claim.
- Explicit finite structure.
- Exact evaluation.
- Refuted implication.
- Scope.

## E. Preservation matrix

For each supplied transformation class, record whether it preserves:

- Positive adequacy.
- Negative obstruction.
- Pointwise solvability.
- Uniform solvability.
- Observation-mediated solvability.
- Acceptable-answer sets.
- Verification witnesses.
- Permitted continuations.
- Resource bounds.

State all necessary qualifications.

## F. Reusable constructions

For each surviving construction, provide:

- Inputs.
- Required warrants.
- Transformation.
- Output.
- Preservation theorem.
- Reflection theorem, if available.
- Coverage requirements.
- Failure conditions.
- Composition conditions.
- Acquisition status.

Do not claim formal operadic, categorical or algebraic structure without proving the relevant laws.

## G. Antibody ledger

Record every invalid inference pattern exposed.

For each, provide:

- Invalid inference.
- Counterexample.
- Corrected inference.
- Required premises.
- Scope.

## H. Identity-elimination audit

Determine which results require:

- Persistent identity.
- Functional correspondence.
- Relational correspondence.
- Shared comparison language.
- Shared answer language.
- A common underlying carrier.
- None of the above.

Distinguish target commitments from metamathematical instruments.

Do not claim elimination merely because a commitment has been renamed.

## I. Cross-domain findings

Identify only those mathematical constructions that survive the five domain tests.

Distinguish formal commonality from empirical commonality.

Do not claim universality from shared notation.

## J. Earliest unresolved boundary

Determine whether the earliest unresolved boundary lies in:

- Distinction.
- Demand.
- Comparison.
- Translation.
- Coverage.
- Warrant.
- Preservation.
- Identity.
- Some earlier commitment not yet identified.

Do not select one merely because it appears in this list.

## K. Next investigation

Return exactly one foundational question arising from the actual unresolved boundary.

---

# FINAL INSTRUCTION

A transformation need not preserve every distinction.

It must preserve those distinctions whose loss would invalidate the obligation it claims to satisfy.

Investigate whether this statement is a theorem, a definition, a conditional principle or an unjustified foundational assertion.

Do not assume that an obligation persists as an independently existing object.

Determine what witnessed comparisons are sufficient to establish preservation.

Determine what cannot be established without further commitments.

Do not confuse a successful answer in a transformed representation with an answer to the original demand.

Expose the remaining obstruction.

Do not manufacture closure.

---

# 7. Where the investigation now stands

We have spent the first rounds establishing distinctions that are often silently collapsed in mathematics and computation.

| Investigation | Principal distinction |
|---|---|
| 000 | Primitive commitment versus imported structure |
| 001 | Distinction versus identity |
| 002 | Correspondence versus demand-relative invariance |
| 003 | Positive adequacy versus negative obstruction |
| 004 | Obstruction versus warranted transformation |
| 005 | Preservation versus replacement |

I consider Investigation 005 particularly important for LFI and Aleph.

A sufficiently faithful representation need not reconstruct everything it represents. Conversely, a representation that reproduces every currently observed answer may still be inadequate for subsequent operations.

The mathematical target is therefore not unrestricted reconstruction, but something closer to:

\[
\boxed{
\text{Least sufficient structure under explicitly warranted preservation}.
}
\]

We have not yet earned that as a foundational principle.

We are establishing the conditions under which it could become one.

**Verification and scope:** The review and new proofs have not been machine-checked in Lean. I have deliberately expanded the next investigation to include relational transport, composition, operational preservation and computational compression. These are research-direction decisions, not established consequences of Gemini's results. No repository changes have been made.

---

## Response

# FOUNDATIONAL INVESTIGATION 005 — RESPONSE

### Preliminary Discipline

All seven corrections in Part I are accepted and resolved mathematically before developing Investigations A–K. In particular, the exact-rational quantitative obstruction bound $\epsilon \ge \frac{1}{10}$ from Investigation 004 is **PROVED SHARP** via an explicit 8-vertex uniform joint distribution (`T11b`), the necessary-and-sufficient condition for the sandwich partition $(P, M, N)$ to coincide with the exact family partition $(P^*, M^*, N^*)$ is proved (`T3c`), an explicit $\Theta(|I| \cdot |Y|)$ exclusion-count pruning algorithm is supplied (`T5c`), and persistent demand identity is explicitly audited against purely relational preservation/reflection/coverage witnesses (`T15`, Section H).

---

## PART IV — THREE-ROLE ADVERSARIAL REVIEW

### 1. Reviewer (Strongest Exact Results & Premises)

1. **`T11b` (Exact Sharpness of $\epsilon = \frac{1}{10}$):** On the supplied `17/40, 3/40` four-context rational table, the lower bound $\epsilon = \max_{x,y}\operatorname{TV}(P_{xy}, Q_{xy}) \ge \frac{1}{10}$ is **attained exactly** by the uniform $\frac{1}{8}$ joint distribution over the 8 assignments $\omega \in \{-1, +1\}^4$ with $a_0(b_0+b_1) + a_1(b_0-b_1) = +2$, yielding marginals `(15/40, 5/40, 5/40, 15/40)` on `(00),(01),(10)` and `(5/40, 15/40, 15/40, 5/40)` on `(11)`, with exact TV distance $\frac{1}{10}$ on every context. *Premises:* exact rational arithmetic only.
2. **`T3c` (Exact Family Partition & Coincidence Criterion):** For any non-empty $\mathfrak{F} \subseteq \mathcal{P}(U)$ with $L \subseteq \Phi \subseteq U$ for all $\Phi \in \mathfrak{F}$, $Y = P^* \sqcup M^* \sqcup N^*$ is exact with $P \subseteq P^*$, $N \subseteq N^*$, and $M^* \subseteq M$. The sandwich coincides with the exact partition **iff** BOTH $W(\bigcup \mathfrak{F}) = W(U)$ (automatic whenever $U = \bigcup \mathfrak{F}$) AND $\forall y \in W(L),\ \exists \Phi \in \mathfrak{F},\ y \in W(\Phi)$ (which can **fail** even when $L = \bigcap \mathfrak{F} \neq \emptyset$ and $U = \bigcup \mathfrak{F}$, `CM_tightN`).
3. **`T12` (Asymmetric Factorization of Functional Preservation):** For $P = (X, Y, A)$, $P' = (X', Y', A')$ and $(u, v)$:
   - Forward positive uniform transfer ($W(P) \to W(P')$) requires **(FP) + alternative surjectivity $u(X) = X'$** (needs neither reflection nor answer coverage).
   - Backward positive uniform transfer / forward obstruction transfer ($W(P) = \emptyset \Rightarrow W(P') = \emptyset$) requires **(RF) + restricted answer coverage $\bigcap_{u(X)} A'(x') \subseteq v(Y)$** (needs neither alternative surjectivity nor global surjectivity/bijectivity of $v$).
4. **`T13` (Exact Quotient-Fiber Obstruction Theorem):** For any map $q : Y \to Q$ and family $\{A_i \subseteq Y\}_{i \in I}$, $q(\bigcap_i A_i) \subseteq \bigcap_i q(A_i)$, and for every $z \in Q$:
   $$z \in \left(\bigcap_i q(A_i)\right) \setminus q\left(\bigcap_i A_i\right) \;\Longleftrightarrow\; \bigl(\forall i,\ A_i \cap q^{-1}(z) \neq \emptyset\bigr) \land \bigl(\bigcap_i (A_i \cap q^{-1}(z)) = \emptyset\bigr).$$
   Thus a quotient conceals an obstruction **iff** some fiber $q^{-1}(z)$ hosts an internal intersection obstruction; $q$ preserves every subset family on $Y$ **iff** $q$ is injective.
5. **`T14` (Polarized Alternative Quotienting):** For $p : X \to Q$, $A_\forall(z) = \bigcap_{p^{-1}(z)} A(x)$ preserves universal intersections identically ($\bigcap_{p(X)} A_\forall = \bigcap_X A$), while $A_\exists(z) = \bigcup_{p^{-1}(z)} A(x)$ preserves existential unions identically ($\bigcup_{p(X)} A_\exists = \bigcup_X A$). Preserving both simultaneously requires the interval pair $(A_\forall(z), A_\exists(z))$ unless $A$ is constant on fibers.
6. **`T15` (Function-Free Relational Transport & Exact Formal Category):** Replacing $(u, v)$ with relations $(R_X, R_Y)$ preserves positive uniform answers under `{right-total R_X, left-total R_Y on W(P), pair preservation}` and transports obstructions forward under `{left-total R_X, right-total R_Y on W(P'), pair reflection}` — **with zero functional correspondence and zero persistent demand-object**. Both morphism classes are closed under relational composition with identity $(\Delta_X, \Delta_Y)$ and associativity, forming exact formal categories (**purely mathematical** — empirical warrant domains do not automatically compose, `CM_emp_comp`).

### 2. Adversary (Attacks & Hidden-Commitment Catches)

1. **Attack 1 (Hidden Meta-Identity Inside `R_X`, `R_Y`, and `T15`!):** Eliminating functional maps $(u, v)$ and persistent demand-objects from the *target* still relies inside $\mathcal{L}$ on ordered pairs $(x, x') \in R_X$, set membership, and equality of intermediate witnesses $x_1, y_1$ during relational composition $R_2 \circ R_1$! Calling identity "eliminated" without flagging its survival in the metamathematical instrument would be relocation laundering.
2. **Attack 2 (Finite Tested Preservation $\neq$ Continuation-Stable / Universal Preservation):** Every preservation theorem (`T12`–`T16`) assumes `(FP)`, `(RF)`, or pair-preservation holds **universally** over all $(x, y)$ (and all continuations $c \in \overline{C}$). In any finite empirical or bounded computational investigation, an actor only ever checks a finite subset $(X_{\text{test}}, Y_{\text{test}}, C_{\text{test}})$! Countermodel `CM_fit`: a translation agrees on 100% of finite tested records and fails on the very next untested continuation (`0001` at length 6, or `op_trunc` at `n = 10`, or a recipe substitution tested at sea level failing at altitude).
3. **Attack 3 (Action-Language Mismatch Breaks Operational Preservation):** In Investigation H, changing action alphabet $\Sigma \to \Sigma'$ requires an explicit **action-simulation relation** (e.g., one macro-action in $\Sigma'$ simulating a finite word in $\Sigma^*$, or vice versa). Silently matching action names across presentations breaks whenever one presentation splits or merges atomic steps (`CM_act`).
4. **Attack 4 (Circularity Risk in Characterizing Learning via Preservation + Improvement):** Defining learning as "preserves $\mathcal{D}_{\text{protected}}$ AND strictly improves capability $C$" is a **stipulation**, not a theorem — AND if an earlier accepted answer was *false*, strictly preserving the earlier *answer* prevents correction! Learning must preserve the **obligation** (allowing retraction of a false answer!), NOT preserve past answers indiscriminately (`CM_corr_ans`).
5. **Attack 5 (Category Theory Does Not Warrant Empirical Composition):** Proving that exact relational preservation morphisms form a formal category (`T15`) establishes algebraic associativity of *formal* relations — it says **nothing** about whether two empirically calibrated translations remain valid simultaneously (`CM_emp_comp`: solid-phase calibration + vapor-phase calibration have disjoint empirical domains!).

### 3. Response (Repairs, Weakenings & Withdrawals)

- **Attack 1 accepted:** Section H provides an explicit **Identity-Elimination Audit** separating what vanishes from the target (persistent demand-objects, unique functional bridges) from what remains in the metamathematical instrument (set membership, intermediate variable matching in $R_2 \circ R_1$).
- **Attack 2 accepted:** The gap between **finite tested preservation** and **transfer to untested cases/continuations** (`K20`) is explicitly recorded as the **earliest unresolved boundary** (Section J) and the single next foundational question (Section K)!
- **Attack 3 accepted:** Investigation H / `T16` requires an explicit **action-correspondence / bisimulation relation** between $\Sigma^*$ and $\Sigma'^*$ rather than silently matching action symbols.
- **Attack 4 accepted:** Section J explicitly tags the two-component learning characterization as **DEFINED** (relative to declared protected obligations and evaluation profile `K17`), and distinguishes **preserving an obligation** (which *permits* retracting an earlier false answer!) from **preserving an earlier answer** (`AB28`).
- **Attack 5 accepted:** `T15` explicitly restricts its formal-category statement to mathematical morphisms, pairing it with `CM_emp_comp` and `AB27` blocking empirical composition laundering.

---

## PART V — REQUIRED OUTPUT

### A. Revised Commitment Ledger

*(Retaining `K1`–`K18`; revising `K14`, `K15`, `K18`; adding `K19`–`K20` only for genuinely new commitments exposed in Investigation 005.)*

| ID | Precise Meaning | Level | Dependencies | Status | Eliminable? | Consequence of Elimination |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **K1–K5** | Investigative language $\mathcal{L}$ (`K1`), finite collections/ordinals (`K2`), binary `#` (`K3`), co-transitivity / DNE toggle (`K4/K4b`), derived $\approx$ separated from identity (`K5`) | Instrument / Target | As in Inv. 004 | **SUPPLIED / DEFINED** | Same as Inv. 004 | Identity remains unresolved (`CM_auto`). |
| **K6 / K6b** | Demand- & interface-relative information separation | Target (conditional) | Demand + interface | **CONDITIONALLY REQUIRED** | Mechanism-dependent | Prefix/cross-step demands fail without a separator. |
| **K7** | Adequacy criteria $A(x) \subseteq Y$, bridge predicate $Q(\phi)$, repair criterion $B(m) \subseteq \mathcal{R}$ | Target | `K11` | **DEFINED / CONDITIONALLY REQUIRED** | Yes (in purely descriptive tasks) | Loses adequacy, obstruction, and preservation definitions. |
| **K8–K10** | Partial transitions/actions $\Sigma$ (`K8`), observation map $r$ (`K9`), association rule $\alpha$ (`K10`) | Target | Coupling interface | **DEFINED / CONDITIONAL** | Domain-dependent | Loses updates, observations, or source binding. |
| **K11** | Answer space $Y$ (per presentation; a single *shared* $Y$ is **eliminable** via relational translation $R_Y \subseteq Y \times Y'$!) | Target / Instrument boundary | `K1` | **WEAKENED** (per-presentation $Y, Y'$ + relation $R_Y$ suffices!) | Shared $Y$ eliminable via $R_Y$; per-presentation $Y$ not eliminable for $A(x)\subseteq Y$ | Loses typedness of acceptability and answer transport (`T15`). |
| **K12** | Complete extensional $\Phi$ (and exact admissible target family $\mathfrak{F} \subseteq \mathcal{P}(U)$) | Target | `K15` | **ELIMINATED FROM ACTOR** for sandwich bounds; **REQUIRED** for exact `(P*,M*,N*)` (`T3c`) | Yes for conservative $(P, M, N)$; no for exact $(P^*, M^*, N^*)$ | Loses exactness on correlated families (`CM_tightN`), keeps sound sandwich. |
| **K13** | Quantifier order, polarity ($\Phi_\forall$ vs $\Phi_\exists$), and 5-way certifiability separation (`T2R2`) | Instrument / Target | `K7`, `K9` | **PROVED** | No | Conflates correct output, certified output, certifiability, and budgeted access. |
| **K14** | Shift-closure $\Sigma \cdot C \subseteq C$ + action-simulation relation between $\Sigma^*$ and $\Sigma'^*$ (`T16`) | Target (operational) | `K8` | **PROVED** (`T1R2`, `T16`) | Yes (static only) | Breaks sequential updates (`CM_op`) or cross-alphabet simulation (`CM_act`). |
| **K15** | Active warrant & derivation state `S = (V, Γ)` + soundness of base warrants ($L \subseteq \Phi \subseteq U$) | Epistemic / Target | Warrant records | **DEFINED / OPEN** (grounding) | No for distinguishing active vs. suspended derivations | Loses active-derivation identity (`CM_susp`) and target grounding. |
| **K16–K17** | Diagnostic model $(M,\mathcal{R},B,r_{\text{diag}})$ (`K16`), evaluation profile $\mathcal{E}$ (`K17`) | Meta-investigative | `K7`–`K15` | **OPEN / DEFINED** | Yes if halting at detection / not claiming learning | Loses repair selection or non-circular learning definition. |
| **K18** | **Obligation preservation via comparison relations** (`(R_X, R_Y)` satisfying forward preservation, reflection, and coverage — **WITHOUT persistent demand-object!**) | Target (REVISED) | `K7`, `K11` | **PROVED** formally (`T12`, `T15`); **OPEN** empirically | Persistent demand-object **ELIMINATED**; preservation/reflection/coverage relations **NOT eliminable** | Cannot distinguish legitimate repair from concealment or demand replacement (`CM_img`, `CM_conc`). |
| **K19** | **Restricted coverage** (alternative surjectivity $u(X)=X'$ / right-total $R_X$ for forward positive; acceptable-answer coverage / right-total $R_Y$ on $W(P')$ for backward positive & obstruction transport) | Target (NEW) | `K18` | **PROVED** (`T12`, `T15`) | No — removing either breaks solvability preservation (`CM_img`) | Exactness on image fails to preserve solvability! |
| **K20** | **Transfer / Generalization Warrant** bridging finite tested preservation on $(X_{\text{test}}, Y_{\text{test}}, C_{\text{test}})$ to untested cases/continuations | Epistemic / Structural frontier (NEW) | `K14`, `K18`, `K19` | **OPEN** (earliest boundary, §J) | No, if a learned translation/quotient is reused on any unseen case | Preservation holds only retroactively on tested records (`CM_fit`). |

---

### B. Corrections Ledger (Corrections 1–7)

| # | Correction | Verdict | Exact Mathematical Resolution |
| :--- | :--- | :--- | :--- |
| **1** | Infinite minimum-cardinality uniqueness (`T1R`) | **ACCEPTED** | Withdrew the "iff" in `T1R` and `AB14`. On $H = \mathbb{N}, d(n) = n$, equality is the unique coarsest adequate equivalence, has infinite quotient cardinality $\aleph_0$, and has **no** strictly finer equivalence — hence is uniquely minimum-cardinality despite being infinite! Corrected `T1R2`: finite coarsest quotient is **sufficient**, NOT necessary, for minimum-cardinality uniqueness. Added antibody `AB24` (do not promote a sufficient condition into a necessary one). |
| **2** | Certification vs. certifiability (`T2R`) | **ACCEPTED** | Separated all 5 properties cleanly (`T2R2`) with explicit checker `Check`, certificate language $\mathcal{C}$, and actor operations (`CM_cert5` in Section D): (1) correct output, (2) certified output, (3) existence of a permitted certificate, (4) actor acquisition, (5) budgeted acquisition. |
| **3** | Correlated target collections (`CM_corr` & exact `P*, M*, N*`) | **ACCEPTED** | Withdrew `CM_corr` as a refutation of answer-by-answer exactness (since endpoints $L, U$ remained in $\mathfrak{F}$). Proved **`T3c`**: $Y = P^* \sqcup M^* \sqcup N^*$ for any non-empty $\mathfrak{F} \subseteq \mathcal{P}(U)$, $P \subseteq P^*$, $N \subseteq N^*$, $M^* \subseteq M$, and $(P, M, N) = (P^*, M^*, N^*) \iff [W(\bigcup \mathfrak{F}) = W(U) \land \forall y \in W(L), \exists \Phi \in \mathfrak{F}, y \in W(\Phi)]$, with sharp countermodel `CM_tightN` where even $L = \bigcap \mathfrak{F} \neq \emptyset$ and $U = \bigcup \mathfrak{F}$ give $M^* \subsetneq M$! |
| **4** | Certificate minimality & `O(|I|·|Y|)` pruning (`T5b`) | **ACCEPTED** | Withdrew claim that `CM_min6` made all 6 optima simultaneously distinct; provided separate explicit countermodels (`CM_min_sep`) for each pairwise separation; stated the dual irredundant-cover theorem (`|J| ≤ |⋃_{j∈J} B_j|` for $B_j = Y \setminus A_j$); proved exact $\Theta(|I|\cdot |Y|)$ RAM-model complexity of the explicit exclusion-count pruning algorithm (`T5c`). |
| **5** | Active warrants and retained derivations (`T8R`) | **ACCEPTED** | Exhibited `CM_susp`: two states sharing `(p, n) = (1, 0)` and `Γ = { {γ₁} ⊢ C, {γ₂} ⊢ C }` with different active sets `V₁ = {γ₁}` vs `V₂ = {γ₂}` have different suspended derivations! Replaced `(p, n, Γ)` by `S = (V, Γ)`, from which `p`, `n`, active derivations, and suspended derivations are all derived (`T8R2`), noting inclusion-subsumed derivations (`Δ₁ ⊆ Δ₂`) can be pruned relative to activation semantics. |
| **6** | Termination vs. successful completion (`T10`) | **ACCEPTED** | Explicitly recorded **Dependent Choice (`DC`)** (needed in ZF to extract an infinite path from non-well-foundedness, while well-foundedness $\Rightarrow$ no infinite path holds constructively!). Separated all 6 terminal outcomes (termination, successful termination, warranted refusal, budget exhaustion, loss of evidence, false success) and proved via `CM_term_bad` that a strictly decreasing finite integer rank can terminate at budget exhaustion or false success without advancing $D_0$. |
| **7** | Sharpness of $\epsilon \ge \frac{1}{10}$ (`T11`) | **ACCEPTED & PROVED SHARP** | Proved **`T11b`**: $\epsilon = \frac{1}{10}$ is **EXACTLY SHARP**, attained by the explicit non-negative uniform $\frac{1}{8}$ joint distribution over the 8 `$S=+2$` vertices of $\{-1, +1\}^4$, with exact contextwise TV distance $\frac{1}{10}$ on all 4 contexts! |

---

### C. Exact Theorem Ledger

#### `T1R2` — Coarsest Operational Equivalence vs. Cardinality Uniqueness [**PROVED**]
- **Statement:** Under the premises of `T1`, $\equiv_{\mathcal{D}, \overline{C}}$ is the unique coarsest operationally adequate equivalence on $H$. (1) If $|H/{\equiv_{\mathcal{D}, \overline{C}}}| < \infty$, then $\equiv_{\mathcal{D}, \overline{C}}$ is the unique minimum-cardinality operationally adequate equivalence. (2) If $|H/{\equiv_{\mathcal{D}, \overline{C}}}| = \infty$, uniqueness of the minimum-cardinality adequate equivalence is **undetermined by cardinality alone**: it holds for $(H=\mathbb{N}, d(n)=n)$ (no strictly finer equivalence exists) and fails for $(H=\mathbb{N}, \Sigma=\{+2\}, d(n)=\lfloor n/2\rfloor)$ (`CM_inf`).
- **Proof:** (1) Proved in `T1R`. (2) On $(\mathbb{N}, d(n)=n)$, $\equiv_d$ is identity `=`, which has no strictly finer equivalence, so it is the unique minimum-cardinality adequate equivalence despite $|H/{\equiv_d}| = \aleph_0$. On `CM_inf`, both $\equiv_d$ and `=` are operationally adequate with cardinality $\aleph_0$. $\blacksquare$

#### `T3c` — Exact Family Uncertainty Partition & Sandwich Coincidence Criterion [**PROVED**]
- **Statement:** Let $\mathfrak{F} \subseteq \mathcal{P}(U)$ be a non-empty family of admissible target collections over fixed $Y$, and let $L, U$ satisfy $\forall \Phi \in \mathfrak{F},\ L \subseteq \Phi \subseteq U$. Define $P^* = \bigcap_{\Phi \in \mathfrak{F}} W(\Phi)$, $N^* = Y \setminus \bigcup_{\Phi \in \mathfrak{F}} W(\Phi)$, $M^* = (\bigcup_{\Phi \in \mathfrak{F}} W(\Phi)) \setminus (\bigcap_{\Phi \in \mathfrak{F}} W(\Phi))$, and sandwich $(P, M, N) = (W(U), W(L)\setminus W(U), Y\setminus W(L))$.
  1. $Y = P^* \sqcup M^* \sqcup N^*$, and every $y \in M^*$ satisfies $\exists \Phi_1, \Phi_2 \in \mathfrak{F}$ with $y \in W(\Phi_1)$ and $y \notin W(\Phi_2)$.
  2. $P \subseteq P^*$, $N \subseteq N^*$, and $M^* \subseteq M$.
  3. $(P, M, N) = (P^*, M^*, N^*)$ **if and only if** BOTH (a) $W(\bigcup_{\Phi \in \mathfrak{F}} \Phi) = W(U)$ AND (b) $\forall y \in W(L),\ \exists \Phi \in \mathfrak{F},\ y \in W(\Phi)$.
- **Proof:**
  1. Since $\mathfrak{F} \neq \emptyset$, pick $\Phi_0 \in \mathfrak{F}$; then $P^* \subseteq W(\Phi_0) \subseteq \bigcup_{\mathfrak{F}} W(\Phi) = Y \setminus N^*$. Disjointness and union $= Y$ follow immediately. If $y \in M^*$, $y \in \bigcup W(\Phi)$ yields $\Phi_1 \in \mathfrak{F}$ with $y \in W(\Phi_1)$, and $y \notin \bigcap W(\Phi)$ yields $\Phi_2 \in \mathfrak{F}$ with $y \notin W(\Phi_2)$.
  2. For every $\Phi \in \mathfrak{F}$, $L \subseteq \Phi \subseteq U \implies W(U) \subseteq W(\Phi) \subseteq W(L)$. Taking intersections and unions over $\mathfrak{F} \neq \emptyset$ yields $P = W(U) \subseteq P^* \subseteq \bigcup W(\Phi) \subseteq W(L)$, hence $N \subseteq N^*$ and $M^* \subseteq M$.
  3. Note $P^* = \bigcap_{\Phi \in \mathfrak{F}} \bigcap_{\phi \in \Phi} A(\phi) = \bigcap_{\phi \in \bigcup \mathfrak{F}} A(\phi) = W(\bigcup \mathfrak{F})$. Since $P \subseteq P^*$ and $N \subseteq N^*$ always, equality of partitions holds iff $P = P^*$ (condition (a)) and $Y \setminus N = Y \setminus N^*$, i.e., $W(L) = \bigcup_{\Phi \in \mathfrak{F}} W(\Phi)$; since $\bigcup W(\Phi) \subseteq W(L)$ already holds, this is equivalent to $W(L) \subseteq \bigcup_{\Phi \in \mathfrak{F}} W(\Phi)$ (condition (b)). $\blacksquare$
- **Limitations:** Operational acquisition of $\mathfrak{F}$ is unestablished.

#### `T5c` — Dual Irredundant Cover Theorem & $\Theta(|I| \cdot |Y|)$ Greedy Pruning Algorithm [**PROVED**]
- **Statement:** Let $Y = \{0, \dots, m-1\}$ (`m ≥ 1`), $I = \{0, \dots, k-1\}$, $A_i \subseteq Y$ given as an $O(1)$-access boolean table $M[i][y] = [y \in A_i]$, and $B_i := Y \setminus A_i$.
  1. *(Dual irredundant cover)* A subfamily $J \subseteq I$ is inclusion-minimal with $\bigcup_{j \in J} B_j = \bigcup_{i \in I} B_i$ iff every $j \in J$ has a private element $y_j \in B_j \setminus \bigcup_{j' \in J \setminus \{j\}} B_{j'}$; hence $|J| \le |\bigcup_{j \in J} B_j| = |Y| - |W|$.
  2. *(Exact RAM complexity)* The exclusion-count algorithm:
     - Pass 1: compute `excl[y] := ∑_{i=0}^{k-1} (1 - M[i][y])` for all $y \in Y$.
     - Pass 2: initialize `J := I`; for `i = 0..k-1`, test whether `∀ y ∈ Y, (M[i][y] = 0 ⟹ excl[y] ≥ 2)`; if true, delete `i` from `J` and decrement `excl[y] -= 1` for every `y` with `M[i][y] = 0`.
     outputs an inclusion-minimal $J$ with $\bigcap_{j \in J} A_j = W$ in $\Theta(|I| \cdot |Y|)$ RAM operations and $O(|Y| + |I|)$ auxiliary integer space.
- **Proof:** (1) Dual of `T5b` via De Morgan $Y \setminus \bigcap_J A_j = \bigcup_J B_j$. (2) Loop invariant: `excl[y] = |{j ∈ J : y ∉ A_j}|` and `excl[y] = 0 ⇔ y ∈ W`. A constraint `i` is removed iff removing it keeps every `excl[y] ≥ 1` for `y ∉ W`, preserving $\bigcap_J A_j = W$. If `i` is kept, there exists `y_i ∉ A_i` with `excl[y_i] = 1` at step `i`; because `excl[y]` is non-increasing and never drops from `1` to `0`, `excl[y_i] = 1` still holds at termination, so `y_i` is a private witness for `i` in final `J`, proving inclusion-minimality. Pass 1 does $|I|\cdot |Y|$ reads; Pass 2 does at most $2|I|\cdot |Y|$ reads/updates. $\blacksquare$

#### `T11b` — Exact Sharpness of $\epsilon = \frac{1}{10}$ for the Supplied Four-Context Table [**PROVED**]
- **Statement:** For the four-context table $P$ of `T11` (`17/40, 3/40`, $S(P) = \frac{14}{5}$), the minimum over all jointly representable four-context families $Q$ of $\epsilon(Q) := \max_{x,y} \operatorname{TV}(P_{xy}, Q_{xy})$ is **exactly $\frac{1}{10}$**.
- **Proof:** Lower bound $\epsilon(Q) \ge \frac{1}{10}$: proved in Part I (since $|E_{xy}(P) - E_{xy}(Q)| \le 2\epsilon \implies |S(P) - S(Q)| \le 8\epsilon$, and $S(Q) \le 2 \implies 8\epsilon \ge \frac{14}{5} - 2 = \frac{4}{5} \implies \epsilon \ge \frac{1}{10}$).
  Upper bound (explicit attaining joint distribution $\lambda$ on $\{-1, +1\}^4$): Assign weight $\lambda(\omega) = \frac{1}{8}$ to each of the 8 assignments $\omega = (a_0, a_1, b_0, b_1)$ achieving $S(\omega) = +2$, namely:
  `(+,+,+,+), (+,-,+,+), (-,+,-,-), (-,-,-,-), (+,+,+,-), (-,+,+,-), (+,-,-,+), (-,-,-,+)`
  and weight $0$ to the other 8 assignments. Clearly $\lambda \ge 0$ and $\sum_\omega \lambda(\omega) = 1$. Computing all four pairwise marginals directly by counting rows:
  - For $(0,0)$, $(0,1)$, and $(1,0)$: exactly 3 rows yield `(+,+)`, 3 yield `(-,-)`, 1 yields `(+,-)`, and 1 yields `(-,+)`, giving $Q_{xy} = (\frac{15}{40}, \frac{5}{40}, \frac{5}{40}, \frac{15}{40})$.
  - For $(1,1)$: exactly 1 row yields `(+,+)`, 1 yields `(-,-)`, 3 yield `(+,-)`, and 3 yield `(-,+)`, giving $Q_{11} = (\frac{5}{40}, \frac{15}{40}, \frac{15}{40}, \frac{5}{40})$.
  In every single context $(x, y) \in \{0, 1\}^2$, $\operatorname{TV}(P_{xy}, Q_{xy}) = \frac{1}{2}\cdot\frac{2+2+2+2}{40} = \frac{4}{40} = \frac{1}{10}$. Therefore $\min_Q \epsilon(Q) = \frac{1}{10}$. $\blacksquare$

#### `T12` — Preservation, Reflection, and Restricted Coverage Theorem (Investigations A & B) [**PROVED**]
- **Statement:** Let $P = (X, Y, A)$, $P' = (X', Y', A')$, and maps $u : X \to X'$, $v : Y \to Y'$. Define:
  - `(FP)`: $\forall x, y,\ y \in A(x) \Rightarrow v(y) \in A'(u(x))$;
  - `(RF)`: $\forall x, y,\ v(y) \in A'(u(x)) \Rightarrow y \in A(x)$;
  - `(AC_pt)`: $\forall x \in X,\ A'(u(x)) \subseteq v(A(x))$ (pointwise acceptable coverage);
  - `(AC_im)`: $\forall x \in X,\ A'(u(x)) \subseteq v(Y)$ (or weaker `(AC_W)`: $\bigcap_{x \in X} A'(u(x)) \subseteq v(Y)$);
  - `(XC)`: $u(X) = X'$ (alternative coverage).
  Then:
  1. *(Forward positive transfer)* `(FP) ∧ (XC)` implies $\forall y \in W(P),\ v(y) \in W(P')$ (hence uniform solvability $W(P) \neq \emptyset \Rightarrow W(P') \neq \emptyset$, and `(FP)` alone preserves pointwise solvability $A(x) \neq \emptyset \Rightarrow A'(u(x)) \neq \emptyset$).
  2. *(Backward positive / forward obstruction transfer)* `(RF) ∧ (AC_W)` implies $W(P') \neq \emptyset \Rightarrow W(P) \neq \emptyset$ (contrapositively, $W(P) = \emptyset \Rightarrow W(P') = \emptyset$). Pointwise backward solvability ($A'(u(x)) \neq \emptyset \Rightarrow A(x) \neq \emptyset$) holds under `(AC_pt)` alone OR under `(RF) ∧ (AC_im)`.
  3. *(Exact solvability equivalence without bijectivity)* `(FP) ∧ (RF) ∧ (XC) ∧ (AC_im)` implies $W(P) \neq \emptyset \iff W(P') \neq \emptyset$ AND $\forall x \in X,\ A(x) \neq \emptyset \iff A'(u(x)) \neq \emptyset$, even when $u$ is non-injective and $v$ is non-injective and non-surjective onto unused elements of $Y' \setminus \bigcup A'(x')$!
- **Proof:**
  1. If $y \in W(P) = \bigcap_{x \in X} A(x)$, fix any $x' \in X'$. By `(XC)`, choose $x \in X$ with $u(x) = x'$. Since $y \in A(x)$, `(FP)` yields $v(y) \in A'(u(x)) = A'(x')$. Thus $v(y) \in W(P')$.
  2. Suppose $y' \in W(P') = \bigcap_{x' \in X'} A'(x') \subseteq \bigcap_{x \in X} A'(u(x))$. By `(AC_W)`, choose $y \in Y$ with $v(y) = y'$. For every $x \in X$, $v(y) = y' \in A'(u(x))$, so `(RF)` gives $y \in A(x)$. Thus $y \in W(P)$.
  3. Combine (1) and (2) (noting `(AC_im)` implies `(AC_W)` when $X \neq \emptyset$; for $X = X' = \emptyset$, $W(P) = Y$ and $W(P') = Y'$, handled separately by $Y \neq \emptyset \iff Y' \neq \emptyset$). $\blacksquare$

#### `T13` — Exact Quotient-Fiber Obstruction Theorem (Investigation C) [**PROVED**]
- **Statement:** Let $q : Y \to Q$ and $\{A_i \subseteq Y\}_{i \in I}$ be supplied.
  1. $q(\bigcap_{i \in I} A_i) \subseteq \bigcap_{i \in I} q(A_i)$.
  2. For every $z \in Q$: $z \in (\bigcap_{i \in I} q(A_i)) \setminus q(\bigcap_{i \in I} A_i) \iff \bigl(\forall i \in I,\ A_i \cap q^{-1}(z) \neq \emptyset\bigr) \land \bigl(\bigcap_{i \in I} (A_i \cap q^{-1}(z)) = \emptyset\bigr)$.
  3. $q(\bigcap_i A_i) = \bigcap_i q(A_i)$ holds for **every** family of subsets of $Y$ **if and only if** $q$ is injective.
  4. If every $A_i$ in a protected demand family is **$q$-saturated** ($q(y_1) = q(y_2) \Rightarrow [y_1 \in A_i \iff y_2 \in A_i]$), then $q(\bigcap_{i \in S} A_i) = \bigcap_{i \in S} q(A_i)$ for **every** non-empty subfamily $S \subseteq I$ (even when $q$ is non-injective!).
- **Proof:**
  1. If $z \in q(\bigcap A_i)$, let $y \in \bigcap A_i$ satisfy $q(y) = z$; then $\forall i,\ z = q(y) \in q(A_i)$.
  2. $z \in q(A_i) \iff \exists y \in A_i, q(y) = z \iff A_i \cap q^{-1}(z) \neq \emptyset$. Likewise $z \in q(\bigcap A_i) \iff \exists y \in \bigcap A_i, q(y) = z \iff \bigcap_i (A_i \cap q^{-1}(z)) \neq \emptyset$. Taking the difference gives (2).
  3. If $q$ is injective, every fiber $q^{-1}(z)$ has size $\le 1$, so if all $A_i$ meet $q^{-1}(z)$ they all contain its unique element, making the fiber intersection non-empty. Conversely, if $q(y_1) = q(y_2) = z$ with $y_1 \neq y_2$, set $A_1 = \{y_1\}, A_2 = \{y_2\}$; then $q(A_1 \cap A_2) = \emptyset \neq \{z\} = q(A_1) \cap q(A_2)$.
  4. Suppose $S \neq \emptyset$, every $A_i$ is $q$-saturated, and $z \in \bigcap_{i \in S} q(A_i)$. Pick $i_0 \in S$; since $z \in q(A_{i_0})$, pick $y \in A_{i_0}$ with $q(y) = z$. For any $i \in S$, since $z \in q(A_i)$, there exists $y_i \in A_i$ with $q(y_i) = z = q(y)$; by $q$-saturation of $A_i$, $y \in A_i$. Hence $y \in \bigcap_{i \in S} A_i$, so $z = q(y) \in q(\bigcap_{i \in S} A_i)$. $\blacksquare$

#### `T14` — Polarized Alternative Quotienting Theorem (Investigation D) [**PROVED**]
- **Statement:** For $p : X \to Q$ and $A : X \to \mathcal{P}(Y)$, set $A_\forall(z) := \bigcap_{x \in p^{-1}(z)} A(x)$ and $A_\exists(z) := \bigcup_{x \in p^{-1}(z)} A(x)$. Then:
  1. $\bigcap_{z \in p(X)} A_\forall(z) = \bigcap_{x \in X} A(x)$ (exact preservation of universal demands);
  2. $\bigcup_{z \in p(X)} A_\exists(z) = \bigcup_{x \in X} A(x)$ (exact preservation of existential demands);
  3. $A_\forall(z) = A_\exists(z)$ for all $z \in p(X)$ iff $A$ is constant on every fiber $p^{-1}(z)$; otherwise, representing both quantifiers simultaneously requires the pair $(A_\forall(z), A_\exists(z))$.
- **Proof:** (1) $y \in \bigcap_{z \in p(X)} \bigcap_{x \in p^{-1}(z)} A(x) \iff \forall x \in X,\ y \in A(x)$ because $\{p^{-1}(z) : z \in p(X)\}$ partitions $X$. (2) Dual for $\bigcup$. (3) $\bigcap_{x \in F} A(x) = \bigcup_{x \in F} A(x)$ on non-empty $F$ iff all $A(x)$ ($x \in F$) are equal. $\blacksquare$

#### `T15` — Function-Free Relational Transport & Formal Composition Category (Investigations E & G) [**PROVED**]
- **Statement:** Let $P = (X, Y, A)$ and $P' = (X', Y', A')$ be presentations and $(R_X, R_Y)$ a pair of relations $R_X \subseteq X \times X'$, $R_Y \subseteq Y \times Y'$.
  1. *(Forward-positive relational morphism)* If $R_X$ is right-total ($\forall x' \in X', \exists x \in X, x R_X x'$), $R_Y$ is left-total on $W(P)$ (or on $Y$), and pair-preservation holds ($(x R_X x' \land y R_Y y' \land y \in A(x)) \Rightarrow y' \in A'(x')$), then $W(P) \neq \emptyset \implies W(P') \neq \emptyset$ (every $y \in W(P)$ has at least one $R_Y$-partner $y' \in W(P')$).
  2. *(Forward-obstruction / backward-positive relational morphism)* If $R_X$ is left-total ($\forall x \in X, \exists x' \in X', x R_X x'$), $R_Y$ is right-total on $W(P')$ (or on $Y'$), and pair-reflection holds ($(x R_X x' \land y R_Y y' \land y' \in A'(x')) \Rightarrow y \in A(x)$), then $W(P') \neq \emptyset \implies W(P) \neq \emptyset$ (equivalently $W(P) = \emptyset \implies W(P') = \emptyset$).
  3. *(Exact Formal Category)* Taking objects as presentations $(X, Y, A)$ and morphisms as **global** exact relational transports (both $R_X$ and $R_Y$ left- and right-total, satisfying both pair-preservation and pair-reflection), componentwise relational composition $(R_{X,2} \circ R_{X,1},\ R_{Y,2} \circ R_{Y,1})$ preserves all four properties, is associative, and has identity $(\Delta_X, \Delta_Y)$ — forming a formal category. *(The same holds separately for the forward-positive subcategory with globally left-total $R_Y$ and the backward-positive subcategory with globally right-total $R_Y$.)*
- **Proof:**
  1. Let $y \in W(P)$. By left-totality of $R_Y$ on $W(P)$, pick $y' \in Y'$ with $y R_Y y'$. For any $x' \in X'$, right-totality of $R_X$ gives $x \in X$ with $x R_X x'$; since $y \in A(x)$, pair-preservation gives $y' \in A'(x')$. Thus $y' \in W(P')$.
  2. Let $y' \in W(P')$. By right-totality of $R_Y$ on $W(P')$, pick $y \in Y$ with $y R_Y y'$. For any $x \in X$, left-totality of $R_X$ gives $x' \in X'$ with $x R_X x'$; since $y' \in A'(x')$, pair-reflection gives $y \in A(x)$. Thus $y \in W(P)$.
  3. Left-totality and right-totality of relations are closed under relational composition. For pair-preservation: if $x_0 (R_{X,2}\circ R_{X,1}) x_2$ via $x_1$ and $y_0 (R_{Y,2}\circ R_{Y,1}) y_2$ via $y_1$, and $y_0 \in A_0(x_0)$, step 1 gives $y_1 \in A_1(x_1)$ and step 2 gives $y_2 \in A_2(x_2)$. Pair-reflection composes identically in reverse ($y_2 \in A_2(x_2) \Rightarrow y_1 \in A_1(x_1) \Rightarrow y_0 \in A_0(x_0)$). Relational composition is associative with identity $(\Delta_X, \Delta_Y)$. $\blacksquare$
- **Limitations:** Purely formal category; restricted-domain coverages (`on W(P)`) can fail to compose if intermediate domains mismatch (`CM_cov_comp`), and empirical warrants do NOT automatically compose (`CM_emp_comp`).

#### `T16` — Cross-Alphabet Operational Preservation (Investigation H) [**PROVED**]
- **Statement:** Let $(H, \Sigma, \cdot, d)$ and $(H', \Sigma', \cdot', d')$ be sequential single-valued systems with action-translation map $\tau : \Sigma \to \Sigma'^*$ (extending homomorphically to $\tau^* : \Sigma^* \to \Sigma'^*$) and state relation $R_H \subseteq H \times H'$. If $R_H$ is a **simulation** wrt $\tau$ — i.e., $\forall h, h', a,\ (h R_H h' \Rightarrow (ha) R_H (h' \cdot' \tau(a)))$ — AND preserves base output ($h R_H h' \Rightarrow d(h) = d'(h')$), then $h R_H h'$ implies exact preservation across **every** finite continuation: $\forall w \in \Sigma^*,\ d(hw) = d'(h' \cdot' \tau^*(w))$.
- **Proof:** Induction on $|w|$. Base $w = \varepsilon$: $\tau^*(\varepsilon) = \varepsilon'$, so $d(h) = d'(h')$. Step $w = a w_1$: by simulation, $(ha) R_H (h' \cdot' \tau(a))$; by induction hypothesis on $w_1$, $d((ha)w_1) = d'((h' \cdot' \tau(a)) \cdot' \tau^*(w_1)) = d'(h' \cdot' \tau^*(a w_1))$. $\blacksquare$

---

### D. Countermodel Ledger

| ID | Target Claim Refuted | Explicit Finite Structure | Exact Evaluation | Refuted Implication | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **CM_inf_uniq** | Infinite coarsest quotient $\Rightarrow$ non-unique min-cardinality | $H = \mathbb{N}, d(n) = n$ | Coarsest adequate $\equiv$ is `=` (size $\aleph_0$), with NO strictly finer equivalence | Converse of `T1R` (`AB24`) | Infinite quotients |
| **CM_cert5** | Separating all 5 certification levels (`T2R2`) | $W = \{0,1\}, Y=\{0,1\}, A(w)=\{w\}, r(w)=w$; checker accepts only explicit proof string `cert = ("proof", w)` costing `c_cert = 5`, while `P_raw(w)=w` costs `1`, budget `B = 2` | `P_raw`: (1) correct, NOT (2) certified; (3) certificate exists, (4) obtainable at cost `5`, NOT (5) obtainable within `B=2`; `P_unreach` lacking access to `r` fails (4) while (3) holds | Separates all 5 properties of Correction 2 | Costed checker models |
| **CM_tightN** | Tightest $L = \bigcap \mathfrak{F} \neq \emptyset, U = \bigcup \mathfrak{F} \implies M^* = M$ | $Y=\{0,1,2\}$, $\mathfrak{F}=\{\{\phi_0,\phi_a\},\{\phi_0,\phi_b\}\}$, $A(\phi_0)=Y, A(\phi_a)=\{0\}, A(\phi_b)=\{1\}$ | $L=\{\phi_0\}\neq\emptyset, U=\{\phi_0,\phi_a,\phi_b\}$; exact $M^*=\{0,1\}, N^*=\{2\}$, while sandwich gives $M=\{0,1,2\}, N=\emptyset$ | Tightest $(L, U) \not\Rightarrow$ exact partition (`T3c`) | Correlated target families |
| **CM_min_sep** | All pairwise coincidences among 6 minimality notions | On $Y=\{0,1,2\}, W=\emptyset$: $A_1=\{0\}$ (`acq=100, ver=10`), $A_2=\{1,2\}$ (`acq=1, ver=1`), $A_3=\{0,1\}$ (`acq=1, ver=1`), $A_4=\{0,2\}$ (`acq=1, ver=1`), $A_5=Y$ (`acq=1, ver=1`), $A'_1=\{0\}$ | `{A_1,A_2,A_5}` sufficient $\neq$ inc-min; `{A_2,A_3,A_4}` inc-min (size 3) $\neq$ min-card (`{A_1,A_2}`, size 2); `{A_1,A_2}` vs `{A'_1,A_2}` proves no least; `{A_2,A_3,A_4}` has min-acq `3` & min-ver `3` vs `{A_1,A_2}` (`acq=101, ver=11`), flipping `ver(A_1)=1` separates min-acq (`3`) from min-ver (`2`)! | Explicit pairwise separation of all 6 notions | Finite certificates |
| **CM_susp** | `(p, n, Γ)` determines which derivations are suspended | `Γ = { {γ₁} ⊢ C, {γ₂} ⊢ C }`; State 1: `V₁={γ₁}`; State 2: `V₂={γ₂}` | Identical `(p,n)=(1,0)` and `Γ`, opposite suspended derivations! | `(p,n,Γ)` insufficient without active set `V` | Revision tracking (`T8R2`) |
| **CM_term_bad** | Strictly decreasing finite rank $\Rightarrow$ progress toward $D_0$ | States $S_k = (\text{budget } k, \text{unsolved } D_0)$, transition $S_k \to S_{k-1}$ burning 1 budget unit on no-op query | Rank $\mu(S_k) = k$ strictly decreases and terminates at $S_0$ (`BudgetExhausted`), advancing $D_0$ by `0`! | Termination $\not\Rightarrow$ progress / adequacy | Bounded investigations |
| **CM_img** | Exactness `(EX)` on image + `u(X)=X'` preserves solvability | $X=X'=\{\star\}, Y=\{0\}, Y'=\{0,1\}, A(\star)=\emptyset, A'(\star)=\{1\}, v(0)=0$ | `0 ∈ A(⋆) ⇔ 0 ∈ A'(⋆)` holds identically, yet $P$ is unsolvable and $P'$ is solvable | `(EX) ∧ (XC) ⇏` solvability equivalence | Missing answer coverage (`T12`) |
| **CM_ac_norf** | `(FP) ∧ (AC_pt)` preserves uniform solvability backward | $X=\{x_1,x_2\}, Y=\{0,1\}, A(x_1)=\{0\}, A(x_2)=\{1\}$; $Y'=\{\star\}, v(0)=v(1)=\star, A'(x'_i)=\{\star\}$ | `(FP)` and `(AC_pt)` hold, yet $W(P')=\{\star\} \neq \emptyset$ while $W(P)=\emptyset$ | `(FP) ∧ (AC_pt) ⇏` obstruction transport without `(RF)` | Quotient concealment (`T12`, `T13`) |
| **CM_rel_tot** | Total relations $(R_X, R_Y)$ alone preserve obstructions | $X=\{a_0,a_1\}, X'=\{b_0,b_1\}, R_X=X\times X', Y=Y'=\{0,1\}, R_Y=\text{id}, A=(\{0\},\{1\}), A'=(\{0\},\{0\})$ | $R_X, R_Y$ total, yet $W(P)=\emptyset$ while $W(P')=\{0\}$ (pair reflection fails at `(a_1, b_0, 0, 0)`) | Totality alone $\not\Rightarrow$ transport (`T15`) | Relational transport |
| **CM_dem_eq** | Two demands equivalent for one purpose are identical | $D_1$: "exists $y \in A(x)$?" (solvability) vs $D_2$: "exact $A(x)$" on $A_1=\{0\}, A_2=\{1\}$ | Equivalent under $D_1$ (both `True`), inequivalent under $D_2$ (`{0} ≠ {1}`) | Purpose-relative equivalence $\not\Rightarrow$ demand identity | Demand preservation (Inv. F) |
| **CM_emp_comp** | Composable formal translations have compatible empirical warrants | $T_1$ calibrated for solid ice ($T < 0^\circ$C), $T_2$ calibrated for steam ($T > 100^\circ$C) | Formal composition $T_2 \circ T_1$ is well-defined, yet shared empirical warrant domain is $\emptyset$! | Formal composition $\not\Rightarrow$ empirical composition | Empirical translations (Inv. G & I) |
| **CM_act** | Agreement on current outputs + identical action names preserves continuation | $H=\{0,1\}^*, d(h)=[h=01]$ vs $H'=\{0,1\}^*, d'(h')=[h'=00]$; at $h=h'=\varepsilon$ both output `0`, action `1` preserves `0`, yet after `0` then `1`, $d(01)=1 \neq 0=d'(01)$ | Current agreement $\not\Rightarrow$ operational preservation; action names `0, 1` had swapped semantics (`τ(0)=0, τ(1)=0`? No, $\tau$ needed `1 ↔ 0` on second step!) | Static agreement $\not\Rightarrow$ operational preservation (`T16`) | Cross-presentation dynamics |
| **CM_fit** | Finite tested preservation $\Rightarrow$ universal continuation preservation | $f_1(n) = n$, $f_2(n) = \text{if } n < 10 \text{ then } n \text{ else } 0$; tested on $X_{\text{test}} = \{0, \dots, 9\}$ | 100% agreement on all 10 tested cases, fails at $n = 10$! | Finite preservation $\not\Rightarrow$ universal preservation (`K20`) | Inductive generalization (Inv. I) |
| **CM_corr_ans** | Obligation preservation requires keeping all earlier accepted answers | False earlier answer $y_{\text{old}} = 0$ accepted via faulty warrant $\gamma$; correction retracts $\gamma$ and outputs true $y_{\text{new}} = 1$ | Retracting $y_{\text{old}}$ violates answer-retention yet **preserves** the original obligation $D_0$! | Preserving obligation $\neq$ preserving past answers | Learning & error correction (Inv. J) |

---

### E. Preservation Matrix (Investigations A, B, C, D, E, H)

*(Statuses are **PROVED** or explicitly **NO** with countermodel; `NC` = requires explicit non-emptiness / non-vacuity check.)*

| Transformation Class | Pos. Uniform (`W≠∅`) | Neg. Obstruction (`W=∅`) | Pointwise Solv. | Obs-Mediated Solv. | Exact Sets `A(x)` | Verif. Witnesses | Continuations | Resource Bounds |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **1. `(FP)` only** | NO (needs `XC`) | NO (`CM_ac_norf`) | **YES** (fwd) | NO | NO | Only if witness map supplied | NO (`CM_act`) | NO |
| **2. `(FP) ∧ (XC)`** | **YES** (fwd) | NO (`CM_ac_norf`) | **YES** (fwd) | **YES** (fwd, if $r$ preserved) | NO | If witness translates | NO | NO |
| **3. `(RF) ∧ (AC_W)`** | **YES** (bwd) | **YES** (fwd!) | **YES** (bwd if `AC_im`) | **YES** (bwd on matching fibers) | NO | Only with back-translation $\beta$ | NO | NO |
| **4. `(EX) ∧ (XC)` only** | **YES** (fwd) | **NO** (`CM_img`!) | **YES** (fwd), NO (bwd) | NO (bwd) | Image only | NO (bwd) | NO | NO |
| **5. `(EX) ∧ (XC) ∧ (AC_im)`** | **YES** (both ways) | **YES** (both ways) | **YES** (both ways) | **YES** (if $r$-aligned) | Up to $v$-image | With $\beta$ | NO (needs `T16`) | NO |
| **6. Answer quotient `q: Y→Q` (general)** | **YES** (fwd) | **NO** (`CM_ac_norf`, `T13`) | **YES** (fwd) | **YES** (fwd), NO (bwd) | NO | NO (conceals fiber clashes) | NO | Can decrease or increase |
| **7. Answer quotient `q` ($q$-saturated `A_i`)** | **YES** (both ways) | **YES** (both ways, `T13`) | **YES** (both ways) | **YES** (both ways) | Saturated exact | Pullback picks any fiber rep | Only if $q$-congruent | Preserves/reduces output bits |
| **8. Alt. quotient `p: X→Q` with `A_∀`** | **YES** (both ways, `T14`) | **YES** (both ways, `T14`) | NO (may shrink $A_\forall$ to $\emptyset$) | Preserves $p$-coarser $r$ | NO (for $\exists$) | Universal witnesses only | Only if right-congruence (`T1R2`) | Reduces $|X|$ |
| **9. Alt. quotient `p: X→Q` with `A_∃`** | **NO** (false universal!) | **NO** (hides $\forall$ clash!) | Preserves $\exists x$ | NO (for $\forall$) | NO (for $\forall$) | Existential witnesses only | NO | Reduces $|X|$ |
| **10. Relational `(R_X, R_Y)` Exact Global (`T15`)** | **YES** (both ways) | **YES** (both ways) | **YES** (both ways) | If $R_X$ aligns fibers | Up to $R_Y$ | Needs constructive witness map | Needs simulation (`T16`) | Not preserved automatically |
| **11. Operational simulation `(R_H, τ)` (`T16`)** | **YES** (on reachable $H$) | **YES** (if bi-sim) | **YES** | **YES** | On $\tau^*$-images | If $\tau$ computable | **YES** ($\forall w \in \Sigma^*$) | Scales by $\max |\tau(a)|$ |

---

### F. Reusable Constructions

| Construction | Inputs | Warrants | Transformation | Output | Preservation / Reflection | Coverage Req. | Failure Conditions | Composition | Acquisition |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **C-1R2. Exact Family Partition** | $(\mathfrak{F}, A, Y)$ | Non-empty $\mathfrak{F}$, shared $Y$ | Compute $(P^*, M^*, N^*)$ | Exact 3-region partition | `T3c` exact; sandwich conservative | None beyond $\mathfrak{F}$ | Unavailable $\mathfrak{F}$ | Monotone under shrinking $\mathfrak{F}$ | Exact only on explicit finite $\mathfrak{F}$ |
| **C-2R2. Exclusion-Count Pruner** | Table $M[i][y]$ | Valid $A_i$, finite $Y, I$ | Greedy exclusion-count scan | Irredundant $J$ (`|J| ≤ |Y|-|W|`) | Exact `⋂_J = W` (`T5c`) | Explicit finite $I$ | Does not guarantee min-card/min-cost | Not compositional across demands | **Constructive $\Theta(|I|\cdot |Y|)$ RAM** |
| **C-3R2. Active Warrant Register** | $(V, \Gamma)$ | Explicit dependency lists | Derive `(p, n)`, active/suspended sets | Revision state | Preserves suspended derivations (`T8R2`) | Explicit `V` | Hidden omitted dependency | Union of logs + `V` update | Executable |
| **C-4R2. Saturated Answer Quotient** | $(Y, q, \{A_i\})$ | $q$-saturation of protected $A_i$ | Replace $A_i \mapsto q(A_i)$ | Compressed $Q$-sets | Both preservation & reflection (`T13`) | Surjective onto $q(Y)$ | Breaks under unprotected new $A'$ | Composes if $q_2$ saturates $q_1(A_i)$ | Checkable in $O(|Y|^2)$ on finite $Y$ |
| **C-5R2. Polarized Fiber Pair** | $(X, p, A)$ | Valid fibers $p^{-1}(z)$ | Map $z \mapsto (A_\forall(z), A_\exists(z))$ | Dual-quantifier quotient | Preserves $\forall$ & $\exists$ (`T14`) | Partition of $X$ | Loses sequential steps without `T1R2` | Composes under coarser $p_2 \circ p_1$ | Executable on finite $X$ |
| **C-6. Global Relational Transport** | $(P, P', R_X, R_Y)$ | Pair-pres., pair-refl., totality | Transport $W(P) \leftrightarrow W(P')$ | Translated solution / obstruction | Both (`T15`) | Left- & right-total $R_X, R_Y$ | Empirical warrant mismatch (`CM_emp_comp`) | **Exact formal category (`T15.3`)** | Verification only; finding $(R_X,R_Y)$ **OPEN** |
| **C-7. Cross-Alphabet Simulation** | $(H,\Sigma,d), (H',\Sigma',d'), R_H, \tau$ | Step simulation + base match | Lift $\tau$ to $\tau^*$ | Continuation-equivalent presentation | All $w \in \Sigma^*$ (`T16`) | Total $\tau : \Sigma \to \Sigma'^*$ | Untested action / non-aligned $\Sigma'$ | Composes via $\tau_2^* \circ \tau_1$ | Checkable on finite state spaces |

---

### G. Antibody Ledger

| ID | Invalid Inference | Counterexample | Corrected Inference | Required Premises | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **AB24** | Sufficient condition fails $\Rightarrow$ conclusion fails (infinite quotient $\Rightarrow$ non-unique min-card) | `CM_inf_uniq` ($H=\mathbb{N}, d(n)=n$) | Finite coarsest quotient is sufficient, NOT necessary, for min-card uniqueness | Distinguish sufficiency from necessity | Math |
| **AB25** | Exact preservation `(EX)` on image $\Rightarrow$ preservation of solvability | `CM_img` ($A(\star)=\emptyset, A'(\star)=\{1\}, v(0)=0$) | Require `(EX)` + **restricted acceptable-answer coverage** (`AC_im` or `AC_W`) + `XC` | `T12` coverage conditions | Math, Op, Emp |
| **AB26** | Quotienting $Y$ preserves obstructions ($q(A_1) \cap q(A_2) \neq \emptyset \Rightarrow A_1 \cap A_2 \neq \emptyset$) | `CM_ac_norf` ($q(0)=q(1)=\star$) | Requires no fiber $q^{-1}(z)$ to host an internal obstruction (sufficient: $q$-saturation of $A_i$, `T13`) | Fiber non-obstruction / saturation | Math, Op, Emp |
| **AB27** | Formal composability of translations $\Rightarrow$ empirical composability | `CM_emp_comp` (solid-ice $T_1$ + steam $T_2$) | Composed empirical warrant requires non-empty overlap of calibration/applicability domains | Compatible empirical warrant domains | Emp, Op |
| **AB28** | Preserving an obligation $\Rightarrow$ retaining every earlier accepted answer | `CM_corr_ans` (retracting false `y_old=0` for true `y_new=1`) | Preserving $D_0$ means preserving the **criterion**, which *requires* retracting answers exposed as false! | Separate obligation from past answer | Math, Op, Emp |
| **AB29** | Finite tested preservation $\Rightarrow$ universal / continuation-stable preservation | `CM_fit` (`n < 10` agrees, `n = 10` fails) | Finite testing refutes bad translations; universal preservation requires structural proof or transfer warrant (`K20`) | Transfer / invariance warrant | Math, Op, Emp |
| **AB30** | Existence of a single aggregate set $A'(z)$ preserves both $\forall$ and $\exists$ demands | `T14` on $A(x_1)=\{0\}, A(x_2)=\{1\}$ | Universal uses $A_\forall$ ($\bigcap$), existential uses $A_\exists$ ($\bigcup$); both require the pair $(A_\forall, A_\exists)$ | Explicit quantifier polarity | Math, Op |

---

### H. Identity-Elimination Audit

| Result / Construction | Persistent Target Identity Required? | Functional Correspondence Required? | Relational Correspondence Required? | Shared Comparison / Answer Language Required? | Common Underlying Carrier Required? | What Survives Strictly in the Metamathematical Instrument ($\mathcal{L}$)? |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`T1R2` (Operational Quotient)** | No (only state classes) | No | No | Yes (equality on $Y$) | Supplied $H$ | Set equality, concatenation, associativity |
| **`T3c` (Exact Family Partition)** | No | No | No | Yes (shared $Y$) | Supplied $\mathfrak{F} \subseteq \mathcal{P}(U)$ | Set intersection/union, membership |
| **`T5c` (Irredundant Cover)** | No | No | No | Yes (finite $Y$) | No | Finite indices, counting, injection |
| **`T11b` (Sharp $\epsilon = 1/10$)** | No (binding is a rule on 4 indices, not an ontology!) | No | No | Yes (exact rationals $\mathbb{Q}$) | No (tested & refuted!) | Rational arithmetic, convex linear combinations |
| **`T12` (Map Preservation)** | **No** | Yes (`u, v`) | Subsumed by `T15` | Per-presentation $Y, Y'$ linked by $v$ | **No** | Function application, membership |
| **`T13` (Quotient Fibers)** | **No** | Only the quotient map $q$ | No | $Y$ and $Q$ linked by $q$ | **No** | Preimage fibers $q^{-1}(z)$, intersection |
| **`T15` (Relational Transport)** | **NO** (eliminated!) | **NO** (eliminated!) | **YES** (`R_X, R_Y`) | Per-presentation $Y, Y'$ linked by $R_Y$ (**no shared $Y$!**) | **NO** | Ordered pairs $(x, x')$, existential witness matching $x_1, y_1$ in $R_2 \circ R_1$ |
| **`T16` (Operational Simulation)** | **No** (state relation $R_H$) | Action translation $\tau : \Sigma \to \Sigma'^*$ | **YES** (`R_H`) | Equality on outputs $d, d'$ | **No** | Word induction on $\Sigma^*$, equality on outputs |

**Honest Verdict on Persistent Identity:** Persistent **target** demand-objects, common underlying carriers, shared answer universes, and functional bijections are all genuinely **eliminable** (`T15`, `T16`) in favor of witnessed relational preservation, reflection, and coverage. What is **NOT** eliminated — and must not be claimed eliminated — is **metamathematical element/variable matching inside $\mathcal{L}$** (matching $x_1$ in $x_0 R_1 x_1$ with $x_1$ in $x_1 R_2 x_2$ during composition) and **empirical warranting of $(R_X, R_Y)$**!

---

### I. Cross-Domain Findings (Investigation K — All 5 Cases)

1. **Case 1 — Baking & Chemistry (Finite Substitution Model):** Let `P` model a cake batter with `Y = {butter, oil, lard}` and two separate demands: $D_{\text{moist}}$ (`A_moist = {butter, oil}`) vs. $D_{\text{flaky}}$ (`A_flaky = {butter, lard}`). Substituting `oil` for `butter` (`v(butter) = oil`) satisfies `(FP)` for $D_{\text{moist}}$ yet **fails `(FP)` and `(RF)` for $D_{\text{flaky}}$** (destroying lamination!). Establishing actual culinary/chemical adequacy requires empirical baking/thermodynamic warrants outside the finite model.
2. **Case 2 — Mathematical Proof (Preservation vs. Reflection vs. Conservativity):** Consider translating a weak formal system $S_1$ (e.g., intuitionistic logic IPC) into a stronger system $S_2$ (classical logic CPC) via the identity syntax map $v(\phi) = \phi$:
   - **Preserves derivability (`FP`):** $\vdash_{\text{IPC}} \phi \implies \vdash_{\text{CPC}} \phi$.
   - **Fails reflection (`¬RF` — non-conservative!):** $\vdash_{\text{CPC}} (p \lor \neg p)$ while $\not\vdash_{\text{IPC}} (p \lor \neg p)$! (Similarly, adding an extra assumption $H$ to prove $T$ proves $H \to T$, failing reflection back to $T$ unless $H$ is discharged!)
   - **What establishes the original theorem is actually proved:** Either **conservativity / reflection (`RF`)** of the translation (`⊢_{S₂} v(φ) ⟹ ⊢_{S₁} φ`) OR an explicit **proof-certificate back-translation** $\beta$ turning the $S_2$-proof into a kernel-checkable $S_1$-proof!
3. **Case 3 — Experimental Comparisons (Differential Invariance Without Identity):** Lab 1 reports readings $(10, 15)$ and Lab 2 reports $(25, 30)$. Under absolute-value relation $R_{\text{abs}}(a, b) :\!\iff |a - b| \le 1$, comparison fails (`|10 - 25| = 15 > 1`). Under differential relation $R_{\Delta}((a_1, a_2), (b_1, b_2)) :\!\iff |(a_2 - a_1) - (b_2 - b_1)| \le 1$, comparison succeeds (`+5 = +5`)! Yet differential agreement does **not** establish identity of the underlying quantities (any constant offset $+15$ or unrelated linearly coupled quantity with slope $1$ satisfies $R_\Delta$!).
4. **Case 4 — Finite Probability Tables (`T11` + `T11b` Under 6 Transformations):**
   - *Relabel outcomes* or *relabel contexts*: **Preserved & Reflected** (`S = ±14/5`, exact $\epsilon = \frac{1}{10}$ unchanged).
   - *Forget a context* (drop `(1, 1)` → acyclic 3-context tree) or *merge outcomes* ($q(+)=q(-)=\star$): **Concealed by forgetting** (`T13` fiber obstruction erased!).
   - *Change marginal-binding rule* (split 4 variables into 8 independent variables): **Replaced by a different demand** (trivially product-representable!).
   - *Enlarge model class* (signed quasi-probabilities or no-signalling polytope): **Removed by legitimate model-class extension** (explicitly altering the target model class, making zero ontological claim!).
5. **Case 5 — Computational Representation (Lossy Compression With Operational Preservation):** Take $H = \{0, 1\}^*$, demand $d(w) = \text{count}_{01}(w) \pmod 2$ (parity of `01` occurrences). Full string representation $P$ retains infinite distinctions (`|H| = \aleph_0`); compressed representation $P'$ retains only `q(w) = (last_bit(w), count_01(w) mod 2)` (**6 states** including empty word `("", 0)` and `("0"/"1", 0/1)`, wait: empty + `0/1 × 0/1` = **5 states** for right-concatenation, or **2-bit + borders** for two-sided concatenation!). $P'$ is **lossy** (cannot reconstruct $w$), yet via `T1R2` + `T16` preserves current output, every future right-continuation output, valid updates, and verification certificates (modulo the soundness proof of `q`) while reducing memory from $O(|w|)$ to $O(1)$!

#### Evaluation of the Final Instruction's Core Slogan
> *"A transformation need not preserve every distinction. It must preserve those distinctions whose loss would invalidate the obligation it claims to satisfy."*
- **Status:** **DEFINED** as the normative criterion of a legitimate obligation-preserving transformation, and **PROVED AS AN EXACT CHARACTERIZATION (`T12`, `T13`, `T15`, `T16`)** once an obligation is formalized as $(X, Y, A)$ with protected continuations $\overline{C}$: non-injective quotients and non-functional relations succeed precisely when no fiber conceals an obstruction (`T13`) and simulation preserves $\overline{C}$ (`T16`). It is **NOT** a self-grounding ontological theorem, because identifying *which* obligation is active and *whether* a tested $(R_X, R_Y)$ continues to hold on untested cases (`K20`) remain external commitments.

#### What Genuinely Survives All Five Domains
Only **three domain-neutral formal necessities** survive across baking, proof translation, lab comparisons, finite probability tables, and computational compression:
1. **Asymmetry of Forward Preservation vs. Reflection + Coverage (`T12`, `T15`):** Forward preservation alone allows covert weakening/non-conservativity (IPC→CPC, `A(⋆)=∅ → A'(⋆)={1}`, quotienting `0 = 1`); securing the original obligation requires **reflection + restricted answer coverage** (or certificate back-translation).
2. **Fiber-Local Obstruction Concealment (`T13`):** Lossy compression is sound iff every merged fiber is saturation-consistent with the protected demand (baking ratios, saturated quotients, 5-state parity-`01` automaton) and fails precisely when a fiber hides an empty intersection (dropping context `(1,1)` or merging outcomes in Case 4).
3. **Static vs. Continuation Preservation Gap (`T16`, `CM_fit`):** Agreement on tested finite cases never by itself warrants preservation on untested continuations across any of the five domains.

---

### J. Earliest Unresolved Boundary

Checking all listed candidates — distinction, demand, comparison, translation, coverage, warrant, preservation, identity — shows that **persistent identity** is NOT the bottleneck (`T15` eliminated persistent demand-objects and functional bridges at the target level), and formal preservation/reflection/coverage are now mathematically characterized (`T12`–`T16`).

The **earliest genuinely unresolved boundary** sits immediately at **`K20`: the transition from finite tested preservation to transferable / continuation-stable preservation**:
- Every single theorem (`T12`–`T16`) requires **universal** premises (`∀ x, y`, `∀ w ∈ Σ^*`), whereas every bounded empirical or computational investigator observes only **finitely many tested cases and continuations** (`CM_fit`)!
- Without an account of what warrants extending a finitely verified translation, quotient, or simulation to **untested cases or continuations** — and how to distinguish a **structural invariance** (like `T16`'s inductive step simulation on `count_01 mod 2` or `T15`'s provable relational preservation) from an **accidental finite fit** (`CM_fit` agreeing on `0..9` and breaking at `10`, or a recipe/calibration agreeing in one regime and failing in another) — no learned preservation witness can ever legitimately be **reused** on a fresh problem!

---

### K. Next Investigation

**When a translation, quotient, or operational simulation has been verified only on finitely many tested cases and continuations, what minimal structural or evidentiary conditions legitimately warrant extending its preservation claim to untested cases or continuations — and what separates a genuinely transferable structural invariance from an accidental finite fit?**

---

## Respone and Prompt 3

# Foundational Investigation 005 — Review and Prompt 006

## 1. Overall assessment

Gemini has made substantive progress. Three mathematical constructions are particularly valuable:

- **T13:** Obstruction concealment inside quotient fibers.
- **T15:** Relational transport without requiring persistent target identity or functional correspondence.
- **T16:** Operational preservation across different action languages through simulation.

It has also established the exact quantitative obstruction for our finite probability tables:

\[
\boxed{
\min_{Q\in\mathcal J}
\max_{x,y}\operatorname{TV}(P_{xy},Q_{xy})
=\frac{1}{10}
}
\]

where \(\mathcal J\) denotes the jointly representable families.

However, several of Gemini's broader conclusions exceed its proofs. In particular, it repeatedly promotes sufficient preservation conditions into necessary conditions.

The next investigation should address **transferability**, but we must first repair these errors.

---

# 2. Mathematical review

| Result | Subject | Verdict |
|---|---|---|
| T1R2 | Operational quotient uniqueness | **ACCEPTED** |
| T2R2 | Certification and acquisition | **PARTIALLY ACCEPTED** |
| T3c | Exact uncertainty partition | **ACCEPTED** |
| T5c | Irredundant cover extraction | **ACCEPTED — SCOPED** |
| T8R2 | Active warrant representation | **ACCEPTED — SCOPED** |
| T11b | Sharp quantitative probability obstruction | **ACCEPTED** |
| T12 | Functional preservation and coverage | **CORRECTION REQUIRED** |
| T13 | Quotient-fiber obstruction | **CORRECTION REQUIRED** |
| T14 | Polarized alternative quotienting | **PARTIALLY ACCEPTED** |
| T15 | Relational preservation category | **ACCEPTED WITH STRENGTHENING** |
| T16 | Cross-alphabet simulation | **ACCEPTED — RESTRICTED** |
| K18 | Preservation without persistent target identity | **CONDITIONAL RESULT** |
| K19 | Restricted coverage | **SUFFICIENT, NOT GENERALLY NECESSARY** |
| K20 | Transferability warrant | **OPEN** |

## 2.1 T3c — Exact uncertainty versus representable uncertainty

**Accepted.**

Gemini correctly establishes that even the tightest possible lower and upper bounds on admissible alternatives need not determine the exact uncertainty partition. 

This gives us a significant information-loss result.

Let:

\[
L=\bigcap_{\Phi\in\mathfrak F}\Phi,
\qquad
U=\bigcup_{\Phi\in\mathfrak F}\Phi.
\]

The representation:

\[
\mathfrak F\longmapsto(L,U)
\]

forgets correlations between admissible alternatives.

### Stronger counterexample

Let:

\[
U=\{a,b\},\qquad L=\varnothing,
\]

and consider:

\[
\mathfrak F_1=\{\{a\},\{b\}\},
\]

\[
\mathfrak F_2=\{\varnothing,\{a,b\}\}.
\]

Both have identical lower and upper bounds.

Let:

\[
Y=\{0,1,2\},
\]

\[
A(a)=\{0\},\qquad A(b)=\{1\}.
\]

Then:

| Quantity | \(\mathfrak F_1\) | \(\mathfrak F_2\) |
|---|---|---|
| Lower bound | \(\varnothing\) | \(\varnothing\) |
| Upper bound | \(\{a,b\}\) | \(\{a,b\}\) |
| Guaranteed answers | \(\varnothing\) | \(\varnothing\) |
| Possible answers | \(\{0,1\}\) | \(\{0,1,2\}\) |
| Excluded answers | \(\{2\}\) | \(\varnothing\) |

Therefore:

\[
\boxed{
(L,U)\text{ does not determine exact uncertainty}.
}
\]

**PROVED.**

This is directly relevant to LFI. Retaining all individual possibilities does not necessarily retain their permissible combinations.

---

## 2.2 T5c — Constructive certificate compression

**Accepted.**

The exclusion-count algorithm is valid for an explicitly supplied Boolean incidence table. Its loop invariant and private-witness argument establish irredundancy. 

For \(k\) constraints and \(m\) possible answers:

\[
T(k,m)=\Theta(km).
\]

Auxiliary storage is:

\[
O(k+m)
\]

machine words, under the stated RAM assumptions.

However, the algorithm establishes neither optimal acquisition cost nor optimal certificate cardinality.

The important distinction is:

\[
\boxed{
\text{Removing redundancy}
\neq
\text{Discovering an optimal representation}.
}
\]

This construction is sufficiently mature to become a deterministic computational primitive.

---

## 2.3 T8R2 — A new exact redundancy-elimination opportunity

Gemini correctly replaces:

\[
S=(p,n,\Gamma)
\]

with:

\[
S=(V,\Gamma),
\]

where \(V\) is the active warrant set. 

We can strengthen this.

Suppose a conclusion \(C\) has dependency sets:

\[
\Gamma_C=\{\Delta_1,\ldots,\Delta_k\}.
\]

Its activation predicate is:

\[
f_C(V)=
\bigvee_{\Delta\in\Gamma_C}[\Delta\subseteq V].
\]

If:

\[
\Delta_1\subseteq\Delta_2,
\]

then:

\[
[\Delta_2\subseteq V]
\implies
[\Delta_1\subseteq V].
\]

Consequently:

\[
[\Delta_1\subseteq V]\lor[\Delta_2\subseteq V]
=
[\Delta_1\subseteq V].
\]

The larger dependency set is redundant for this activation demand.

### Stronger theorem

For a finite warrant universe, the inclusion-minimal dependency sets form a unique antichain representing the monotone Boolean activation predicate.

Indeed, these are exactly the minimal active warrant sets for which:

\[
f_C(V)=1.
\]

Thus:

\[
\boxed{
\text{Monotone activation predicate}
\longleftrightarrow
\text{Unique antichain of minimal supports}.
}
\]

**PROVED under the finite monotone activation model.**

This does not preserve every proof, provenance record, acquisition cost or verification cost. It preserves activation behavior under every possible active warrant set.

That distinction must remain explicit.

---

## 2.4 T11b — Exact quantitative obstruction

**Accepted.**

Gemini supplies the eight deterministic assignments attaining CHSH value \(+2\), assigns each probability \(1/8\), and obtains the exact nearest jointly representable family. 

| Quantity | Original family | Attaining joint family |
|---|---:|---:|
| Positive correlations | \(7/10\) | \(1/2\) |
| Negative correlation | \(-7/10\) | \(-1/2\) |
| CHSH value | \(14/5\) | \(2\) |
| Maximum contextwise TV distance | — | \(1/10\) |

Therefore:

\[
\boxed{\epsilon_{\min}=\frac{1}{10}.}
\]

We now have both:

1. A negative existence certificate.
2. An exact optimal approximation witness.

### Generalization

Consider the isotropic family:

\[
P_t(a,b\mid x,y)
=
\frac{1+ab(-1)^{xy}t}{4},
\qquad 0\leq t\leq1.
\]

Then:

\[
S(P_t)=4t.
\]

The previous argument gives:

\[
\epsilon\geq\frac{4t-2}{8}
\]

whenever \(t>1/2\).

The boundary family \(P_{1/2}\) attains this bound. For \(0\leq t\leq1/2\), the family is jointly representable by mixing the uniform independent distribution with the boundary distribution.

Consequently:

\[
\boxed{
\operatorname{dist}_{\max\mathrm{TV}}(P_t,\mathcal J)
=
\max\left(0,\frac{t-\frac12}{2}\right).
}
\]

**PROVED.**

This generalizes the individual rational example into a continuous one-parameter family without introducing Hilbert spaces or physical ontology.

---

## 2.5 T12 — Preservation and coverage

The principal directional implications are correct. 

However, there is an unresolved empty-domain error.

Let:

\[
X=X'=\varnothing,
\]

\[
Y=\varnothing,\qquad Y'=\{0\}.
\]

The maps:

\[
u:X\to X',
\qquad
v:Y\to Y'
\]

exist.

Forward preservation, reflection, alternative coverage and pointwise acceptable-answer coverage all hold vacuously.

Nevertheless:

\[
W(P)=Y=\varnothing,
\]

while:

\[
W(P')=Y'=\{0\}.
\]

Thus the claimed solvability equivalence fails.

Gemini acknowledges this case in its proof but does not incorporate the additional premise into the theorem statement.

### More importantly: coverage is not universally necessary

Let:

\[
X=\{a\},\qquad X'=\{a',b'\},
\]

\[
Y=Y'=\{0\},
\]

and every acceptable-answer set equal \(\{0\}\).

The map \(u(a)=a'\) is not surjective.

Nevertheless, uniform solvability and the acceptable-answer set are preserved.

Therefore, alternative surjectivity is a sufficient structural guarantee, not a necessary condition for preservation in an individual problem.

**Required correction:** distinguish uniform sufficient guarantees over a model class from necessary conditions for a particular instance.

---

## 2.6 T13 — Quotient-fiber obstruction

This is the most important new structural result.

Gemini establishes:

\[
q\left(\bigcap_i A_i\right)
\subseteq
\bigcap_iq(A_i).
\]

For nonempty indexed families, it correctly identifies the difference as an obstruction inside an individual quotient fiber. 

Define:

\[
\Delta_q(\mathcal A)
=
\left(\bigcap_iq(A_i)\right)
\setminus
q\left(\bigcap_iA_i\right).
\]

Then:

\[
z\in\Delta_q(\mathcal A)
\]

precisely when every local constraint has a witness in the fiber \(q^{-1}(z)\), but no common witness exists there.

This is a particularly clean connection between projection obstruction and LGGR:

\[
\boxed{
\text{Locally inhabited fiber}
+
\text{jointly empty fiber intersection}.
}
\]

### Correction A — Empty families

Gemini claims that a map preserves intersections of every family of subsets if and only if it is injective.

This is false when empty families are included.

For:

\[
Y=\{0\},\qquad Q=\{0,1\},
\qquad q(0)=0,
\]

the map is injective.

But:

\[
q\left(\bigcap_{\varnothing}A_i\right)=q(Y)=\{0\},
\]

whereas:

\[
\bigcap_{\varnothing}q(A_i)=Q=\{0,1\}.
\]

The correct classification is:

| Protected families | Necessary and sufficient condition |
|---|---|
| Every nonempty family | Injectivity |
| Every family, including the empty family | Bijectivity |
| One specified family | Absence of the relevant fiber discrepancy |

### Correction B — Saturation is not necessary

Gemini subsequently claims that sound lossy compression requires saturation consistency.

Counterexample:

\[
Y=\{0,1\},\qquad q(0)=q(1)=\star,
\]

\[
A_1=\{0\},\qquad A_2=\{0,1\}.
\]

Neither the quotient nor its relevant fiber is required to distinguish \(0\) from \(1\).

Although \(A_1\) is not saturated:

\[
q(A_1\cap A_2)
=
q(A_1)\cap q(A_2)
=
\{\star\}.
\]

The intersection is preserved.

Therefore:

\[
\boxed{
\text{Saturation}
\implies
\text{Intersection preservation},
}
\]

but not conversely.

Saturation becomes necessary when the protected demand is exact membership reflection for every original answer.

Different preservation demands require different distinctions.

---

## 2.7 T14 — Existential and universal quotienting

The two aggregation identities are correct:

\[
A_\forall(z)=\bigcap_{p^{-1}(z)}A(x),
\]

\[
A_\exists(z)=\bigcup_{p^{-1}(z)}A(x).
\]

Gemini's claim that preserving both requires retaining the pair:

\[
(A_\forall,A_\exists)
\]

is too strong. 

The pair is sufficient. It is not necessarily a minimal representation.

For example, we could retain the ternary classification:

\[
s_z(y)=
\begin{cases}
0 & \text{accepted nowhere},\\
1 & \text{accepted somewhere but not everywhere},\\
2 & \text{accepted everywhere}.
\end{cases}
\]

This is equivalent information in another representation.

More importantly, if the demand only asks whether either aggregate is nonempty, retaining their complete sets is unnecessary.

The appropriate question is not:

> Which representation must be retained?

It is:

> Which information must remain recoverable for the declared demand?

---

## 2.8 T15 — Relational composition is stronger than Gemini claims

The relational transport theorem is valid.

Gemini establishes composition for globally total relations, but suggests that coverage restricted to acceptable uniform answers may fail to compose. 

Under its own forward-positive morphism conditions, this concern is unnecessary.

Suppose:

\[
P_0\xrightarrow{R_1}P_1\xrightarrow{R_2}P_2.
\]

Take:

\[
y_0\in W(P_0).
\]

Restricted coverage for \(R_1\) supplies:

\[
y_0R_1y_1.
\]

The preservation theorem establishes:

\[
y_1\in W(P_1).
\]

Restricted coverage for \(R_2\) therefore applies:

\[
y_1R_2y_2.
\]

Hence:

\[
y_0(R_2\circ R_1)y_2,
\qquad
y_2\in W(P_2).
\]

Thus restricted coverage composes because preservation guarantees that the intermediate witness lies within the next coverage domain.

The corresponding backward-positive result follows analogously.

### Stronger result

**PROVED:** The forward-positive relational morphisms with coverage restricted to \(W(P)\) form a category under the stated componentwise relational composition.

Global answer totality is unnecessary.

This is exactly the type of structural weakening we should pursue: remove unnecessary commitments while retaining the composition theorem.

---

## 2.9 T16 — Operational preservation

The simulation induction is valid. 

However, the preservation matrix claims more than the theorem establishes.

T16 proves:

\[
d(hw)=d'(h'\tau^*(w)).
\]

It does not automatically establish:

- Preservation of termination.
- Reflection of target-only behavior.
- Preservation of verification certificates.
- Preservation of resource costs.
- Equivalence under arbitrary target continuations.

For example, a source operation may cost one unit while its translated target operation costs one million units.

Even if:

\[
|\tau(a)|=1,
\]

resource preservation fails.

A cost theorem requires an additional bound such as:

\[
c'(\tau(a))\leq Kc(a)+B.
\]

Likewise, a computable action translation is not a proof-certificate translation.

These are separate commitments.

---

## 2.10 Computational compression — Gemini's automaton is not minimal

Gemini considers:

\[
d(w)=\#_{01}(w)\pmod2
\]

and proposes a five-state summary that separately retains the empty word.

The empty state is unnecessary.

For right concatenation, the sufficient state is:

\[
q(w)=(p,b),
\]

where:

- \(p\) is the parity of the number of \(01\) occurrences.
- \(b=1\) exactly when the word ends in \(0\).

The empty word has:

\[
q(\varepsilon)=(0,0).
\]

The updates are:

\[
U((p,b),0)=(p,1),
\]

\[
U((p,b),1)=(p\oplus b,0).
\]

All four states are reachable:

| Word | State |
|---|---|
| \(\varepsilon\) | \((0,0)\) |
| \(0\) | \((0,1)\) |
| \(01\) | \((1,0)\) |
| \(010\) | \((1,1)\) |

States with different parity are distinguished immediately.

States with identical parity but different \(b\) are distinguished by appending \(1\).

Therefore all four states are pairwise operationally distinguishable.

\[
\boxed{
\text{The unique coarsest operational quotient has four states}.
}
\]

**PROVED.**

This is a complete example of eliminating representational structure without losing any protected future behavior.

---

# 3. The next foundational boundary

Gemini identifies the transition from finite tested preservation to transferable preservation as K20. Pasted text(20261228-190049).txt

This is an appropriate next research direction.

However, we should not yet assume it is the earliest unresolved foundational commitment. The investigation has proceeded using substantial supplied mathematical machinery.

The central issue is:

\[
\boxed{
\text{When does a finite witness warrant a conclusion beyond itself?}
}
\]

This is fundamental to:

| Domain | Transfer problem |
|---|---|
| Mathematics | Finite proof versus unrestricted theorem |
| Computation | Tested behavior versus verified behavior |
| Machine learning | Training agreement versus generalization |
| Experimental physics | Observed invariance versus untested regimes |
| Chemistry | Tested reaction conditions versus new conditions |
| Baking | Successful recipe versus successful adaptation |
| LFI | Sufficient representation versus future sufficiency |
| Aleph IR | Known normal forms versus unfamiliar expressions |
| Omega Engine | Reusing a successful repair on a new obstruction |

The question is not whether finite evidence can establish unrestricted conclusions in the absence of assumptions. It generally cannot.

The question is which additional structures permit transfer, how those structures are warranted, and whether they can themselves be compressed.

---

# 4. Mathematical seed for Investigation 006

## Demand-relative generalization obstruction

Let:

\[
X
\]

be a supplied domain, and let:

\[
\mathcal H\subseteq Y^X
\]

be a supplied family of candidate functions.

Given finite observations:

\[
E=\{(x_i,y_i)\}_{i=1}^n,
\]

define the compatible hypothesis family:

\[
\mathcal H_E
=
\{h\in\mathcal H:\forall i,\ h(x_i)=y_i\}.
\]

For a new input \(x^*\), define:

\[
V_E(x^*)
=
\{h(x^*):h\in\mathcal H_E\}.
\]

Assuming:

\[
\mathcal H_E\neq\varnothing,
\]

the following holds:

\[
\boxed{
\text{The prediction at }x^*\text{ is determined}
\iff
|V_E(x^*)|=1.
}
\]

Unique identification of the hypothesis is unnecessary.

### Example

Let:

\[
X=\{a,b,c\},\qquad Y=\{0,1\},
\]

and:

| Hypothesis | \(a\) | \(b\) | \(c\) |
|---|---:|---:|---:|
| \(h_1\) | 0 | 1 | 0 |
| \(h_2\) | 0 | 1 | 1 |
| \(h_3\) | 1 | 0 | 0 |

Observe:

\[
E=\{(a,0)\}.
\]

Then:

\[
\mathcal H_E=\{h_1,h_2\}.
\]

We have:

\[
V_E(b)=\{1\},
\]

but:

\[
V_E(c)=\{0,1\}.
\]

The prediction at \(b\) is determined without identifying the correct hypothesis.

The prediction at \(c\) is obstructed.

This is the same mathematical pattern we previously encountered in correspondence, diagnosis and repair selection.

### The remaining problem

The result is conditional on:

\[
\mathcal H.
\]

Where did the candidate hypothesis family come from?

Why should it contain an adequate representation?

What warrants excluding alternatives outside it?

Have we solved generalization, or merely relocated the unresolved commitment into the hypothesis language?

That is what Gemini must investigate next.

---

# 5. Updated cumulative ledger

| ID | Result | Status |
|---|---|---|
| F052 | Tight marginal bounds do not preserve correlations between alternatives. | **PROVED** |
| F053 | Exact finite uncertainty partition can exceed sandwich precision. | **PROVED** |
| F054 | Exclusion-count pruning extracts irredundant certificates in linear table time. | **PROVED — SCOPED** |
| F055 | Monotone activation predicates admit unique minimal-support antichains. | **PROVED** |
| F056 | Exact probability-table distance is \(1/10\). | **PROVED** |
| F057 | Isotropic family distance is \(\max(0,(t-1/2)/2)\). | **PROVED** |
| F058 | Quotient intersection discrepancy is a fiber-local obstruction. | **PROVED — SCOPED** |
| F059 | Preservation of all nonempty intersections characterizes injectivity. | **PROVED** |
| F060 | Including empty intersections additionally requires surjectivity. | **PROVED** |
| F061 | Saturation is sufficient but not necessary for family intersection preservation. | **PROVED** |
| F062 | Restricted uniform-answer coverage composes under relational preservation. | **PROVED** |
| F063 | Cross-alphabet simulation preserves translated finite continuations. | **PROVED** |
| F064 | The \(01\)-parity operational quotient has exactly four states. | **PROVED** |
| F065 | Determined predictions do not require unique hypothesis identification. | **PROVED — CONDITIONAL** |
| F066 | Hypothesis-language adequacy is not established by internal predictive agreement. | **OPEN — GROUNDING** |
| F067 | Transferability may admit a demand-relative obstruction calculus. | **CONJECTURED** |

---

# 6. Prompt 006

# FOUNDATIONAL INVESTIGATION 006

## Finite witnesses, structural invariance, generalization, and transferability

### SYSTEM INSTRUCTIONS

You are an independent mathematical interlocutor participating in a sustained foundational investigation into mathematics, representation, computation and knowledge.

Your responsibility is to discover exact mathematical structure, eliminate unnecessary commitments and expose unjustified conclusions.

Do not defend previous results merely because they belong to the developing investigation.

Do not assume a unique foundation exists.

Do not assume all investigated phenomena share a common ontology.

Do not assume that successful finite observations warrant unrestricted conclusions.

Do not assume that generalization requires identifying a unique underlying model.

Do not assume that a complete hypothesis universe is available.

Distinguish structures supplied by the investigative language from structures established within the investigated phenomenon.

Use the evidentiary classifications:

- SUPPLIED
- ASSUMED
- DEFINED
- DERIVED
- PROVED
- CHECKED
- CONJECTURED
- OPEN
- WITHDRAWN

Every theorem must expose its premises.

Every impossibility result must identify its scope.

Every minimality result must identify its comparison relation.

Every complexity result must identify its computational model.

Every generalization result must identify its hypothesis class, protected demand, evidence and transfer warrant.

Do not confuse:

- Finite agreement with unrestricted agreement.
- Mathematical induction with empirical induction.
- Prediction with explanation.
- Hypothesis identification with demand resolution.
- Structural invariance with accidental agreement.
- Consistency with correctness.
- Correctness with certification.
- Existence with acquisition.
- Sufficient conditions with necessary conditions.
- Representation compression with hypothesis discovery.
- Absence of a witnessed counterexample with proof of absence.
- A supplied hypothesis language with an established description of reality.
- Successful transfer with universally warranted transfer.

Do not introduce a privileged observer, global certifier, complete hypothesis universe, persistent target identity, universal probability measure or common underlying carrier without explicitly accounting for that commitment.

Do not produce a literature survey.

Do not produce an implementation architecture.

Prefer exact finite constructions, complete proofs and explicit countermodels.

Do not manufacture closure.

---

# PART I — REQUIRED CORRECTIONS TO INVESTIGATION 005

## Correction 1 — Empty-domain preservation

Your T12 theorem requires correction.

Consider:

\[
X=X'=\varnothing,\qquad
Y=\varnothing,\qquad Y'=\{0\}.
\]

Forward preservation, reflection, alternative coverage and pointwise answer coverage all hold vacuously.

Nevertheless:

\[
W(P)=\varnothing,\qquad W(P')=\{0\}.
\]

Repair the theorem statement.

Determine whether uniform-answer coverage is sufficient to handle the empty-domain case without separate non-emptiness assumptions.

Distinguish sufficient structural guarantees from necessary conditions for individual instances.

In particular, alternative surjectivity is not necessary whenever the omitted alternatives impose no additional restriction.

## Correction 2 — Quotient intersections and empty families

Your T13 theorem must distinguish nonempty families from arbitrary families.

For a map:

\[
q:Y\to Q,
\]

prove:

1. Preservation of every nonempty family intersection is equivalent to injectivity.
2. Preservation of every family intersection, including the empty family, is equivalent to bijectivity.

Specify the ambient universe of every intersection.

Repair the fiber-discrepancy theorem for empty families.

Investigate the special case \(Q=q(Y)\).

## Correction 3 — Saturation is sufficient, not necessary

Consider:

\[
Y=\{0,1\},\qquad q(0)=q(1)=\star,
\]

\[
A_1=\{0\},\qquad A_2=\{0,1\}.
\]

The set \(A_1\) is not saturated.

Nevertheless:

\[
q(A_1\cap A_2)=q(A_1)\cap q(A_2).
\]

Correct every claim that saturation is necessary for sound lossy compression.

Distinguish:

- Preservation of one intersection.
- Preservation of all subfamily intersections.
- Exact membership reflection.
- Preservation of solvability alone.
- Preservation of operational behavior.

Determine necessary and sufficient conditions separately.

## Correction 4 — Restricted relational coverage composes

Your T15 forward-positive morphism requires answer coverage only on \(W(P)\).

Suppose:

\[
P_0\xrightarrow{R_1}P_1\xrightarrow{R_2}P_2.
\]

If \(y_0\in W(P_0)\), the first morphism supplies a related \(y_1\in W(P_1)\).

The second morphism's restricted coverage therefore applies to \(y_1\).

Prove or refute that these restricted morphisms form a category.

Investigate the corresponding backward-positive category.

Determine which global totality assumptions can be eliminated without losing composition.

Do not conflate empirical warrant composition with formal relational composition.

## Correction 5 — Operational simulation does not preserve every operational property

Your T16 theorem establishes preservation along translated source continuations.

It does not automatically establish preservation of:

- Termination.
- Target-only continuations.
- Proof certificates.
- Resource bounds.
- Acquisition costs.

Repair the preservation matrix.

Construct explicit countermodels.

Supply additional sufficient conditions for each stronger preservation property.

In particular, a bound on the number of translated actions does not establish a bound on their computational cost.

## Correction 6 — Minimal operational quotient

Consider:

\[
d(w)=\#_{01}(w)\pmod2.
\]

Define:

\[
q(w)=(p,b),
\]

where \(p=d(w)\), and \(b=1\) exactly when \(w\) ends in \(0\).

The empty word has state \((0,0)\).

Updates are:

\[
U((p,b),0)=(p,1),
\]

\[
U((p,b),1)=(p\oplus b,0).
\]

Prove or refute that the unique coarsest operationally adequate quotient has exactly four states.

Supply reachability witnesses and pairwise distinguishing continuations.

Investigate which additional demands would require restoring the distinction between the empty word and nonempty words.

Distinguish minimality under the supplied demand from unrestricted representational minimality.

## Correction 7 — Generalized quantitative probability obstruction

For:

\[
P_t(a,b\mid x,y)
=
\frac{1+ab(-1)^{xy}t}{4},
\qquad 0\leq t\leq1,
\]

investigate:

\[
\operatorname{dist}_{\max\mathrm{TV}}(P_t,\mathcal J)
=
\max\left(0,\frac{t-\frac12}{2}\right),
\]

where \(\mathcal J\) is the family admitting a single nonnegative joint distribution over the four consistently identified binary variables.

Supply a complete proof or counterexample.

For \(t\leq1/2\), construct an explicit joint distribution.

For \(t>1/2\), prove the lower bound and construct an attaining distribution.

Do not introduce physical ontology.

## Correction 8 — Minimal-support antichains

Let \(V\) be an active warrant set, and let:

\[
f_C(V)=
\bigvee_{\Delta\in\Gamma_C}[\Delta\subseteq V].
\]

Investigate the claim that, over a finite warrant universe, the monotone activation predicate \(f_C\) uniquely determines the antichain of its inclusion-minimal sufficient supports.

Prove or refute this claim.

Determine which information is preserved by removing supersets of retained supports.

Construct examples where this reduction loses:

- Proof provenance.
- Verification cost.
- Acquisition cost.
- Independent derivational routes.
- Future behavior under changes to the warrant language.

Do not claim unrestricted proof compression.

---

# PART II — CENTRAL FOUNDATIONAL QUESTION

The previous investigation established that preservation, reflection and coverage can be expressed through mathematical comparisons without requiring a persistent target demand-object.

However, these results require universally valid preservation premises.

We now investigate:

**What minimal structural or evidentiary commitments warrant transferring a finitely witnessed preservation claim to an untested case, and how can structural invariance be distinguished from accidental finite agreement?**

Do not assume a complete hypothesis universe.

Do not assume a probability distribution over future cases.

Do not assume a unique correct model.

Do not assume that successful generalization requires model identification.

Investigate which commitments are actually necessary.

---

# PART III — REQUIRED INVESTIGATIONS

## Investigation A — Demand-relative hypothesis ambiguity

Let:

\[
\mathcal H\subseteq Y^X
\]

be a supplied hypothesis family.

Given observations:

\[
E=\{(x_i,y_i)\}_{i=1}^n,
\]

define:

\[
\mathcal H_E
=
\{h\in\mathcal H:\forall i,\ h(x_i)=y_i\}.
\]

For an untested input \(x^*\), define:

\[
V_E(x^*)=
\{h(x^*):h\in\mathcal H_E\}.
\]

Assume initially that \(\mathcal H_E\neq\varnothing\).

Prove the exact criterion for a uniquely determined prediction.

Construct examples where:

1. Multiple hypotheses remain but the prediction is determined.
2. A unique hypothesis remains but the hypothesis language is inadequate.
3. Every observed case is explained but an untested prediction is obstructed.
4. No hypothesis remains.
5. Several distinct hypotheses determine the same entire protected prediction profile.
6. A prediction is determined but operationally inaccessible.

Extend the construction to set-valued predictions.

Investigate whether the previous observation-fiber theorem subsumes this result.

Determine whether hypothesis identification is a strictly stronger demand than prediction.

---

## Investigation B — The finite-agreement impossibility theorem

Let \(X\) contain an untested point \(x^*\), and suppose \(Y\) contains two distinguishable values.

Assume the hypothesis family contains every function:

\[
h:X\to Y.
\]

Prove that finite observations not containing \(x^*\) cannot determine its value.

Identify the exact premises.

Determine which premises must be weakened to permit generalization.

Investigate:

- Restricted hypothesis families.
- Structural equations.
- Recurrence relations.
- Invariants.
- Symmetry.
- Continuity with quantitative bounds.
- Finite-state restrictions.
- Explicit probabilistic assumptions.

For each, determine what additional commitment permits transfer.

Do not treat these commitments as self-warranting.

Construct counterexamples showing what fails when the relevant restriction is removed.

---

## Investigation C — Finite determination and separating witnesses

For a supplied finite hypothesis family \(\mathcal H\), let \(D\) be a protected collection of predictions.

Define demand-equivalence:

\[
h\equiv_D h'
\iff
\forall d\in D,\ d(h)=d(h').
\]

Investigate finite evidence sets that distinguish every pair of hypotheses belonging to different demand-equivalence classes.

Prove an exact characterization of sufficient evidence.

Investigate the reduction to a separating-family or hitting-set problem.

Distinguish:

1. Sufficient evidence.
2. Inclusion-minimal sufficient evidence.
3. Minimum-cardinality sufficient evidence.
4. Least sufficient evidence.
5. Minimum-acquisition-cost evidence.
6. Adaptive evidence acquisition.

Construct explicit finite examples where these differ.

Determine whether a small sufficient evidence set must be easy to discover.

Do not infer computational complexity without a specified model.

---

## Investigation D — Structural transfer through generators

Suppose a supplied structure is generated by a subset \(G\) under operations \(\mathcal O\).

Investigate when agreement on \(G\), together with operation-preservation laws, entails agreement on the generated structure.

Prove the strongest valid theorem.

Distinguish:

- Generation.
- Closure.
- Reachability.
- Inductive construction.
- Unique normal forms.
- Nonunique derivations.
- Compatibility with defining relations.

Construct examples where:

1. Agreement on generators plus homomorphism laws establishes universal agreement.
2. Agreement on generators without operation-preservation laws fails.
3. A generating set is supplied but its completeness is unproved.
4. Different derivations of the same element create a coherence obstruction.
5. Local preservation laws do not cover every permitted operation.

Investigate whether a finite structural certificate can establish infinitely many conclusions.

Identify precisely where the universal warrant resides.

Do not confuse a finite proof of a universal premise with finite testing of that premise.

---

## Investigation E — Finite-state transfer certificates

Consider two deterministic finite-state systems with supplied transition tables and output maps.

Investigate conditions under which finite comparison of their reachable product states establishes equality of all continuation outputs.

Prove a finite verification theorem.

Determine a bound on the length of a shortest distinguishing continuation when the systems are inequivalent.

Distinguish:

- Known finite-state systems.
- Unknown systems with a supplied state-count bound.
- Unknown systems without a state-count bound.
- Partial observation of transitions.
- Inaccessible states.

Construct two systems that agree on every continuation up to a prescribed length but disagree later.

Determine what additional information makes finite testing complete.

Investigate whether an operational quotient can be discovered from finite evidence alone.

Distinguish discovery of a candidate quotient from verification of its adequacy.

---

## Investigation F — Invariance and symmetry as transfer warrants

Let a supplied collection of transformations act on a domain \(X\).

Suppose a demand \(d\) is invariant under these transformations.

Investigate when one observed value determines the value throughout an orbit.

Prove the exact conditional theorem.

Construct counterexamples where:

- The transformation is incorrectly assumed to preserve the demand.
- The action is only partially defined.
- Two observations belong to different orbits.
- An invariant is preserved but the original demand is not.
- Several distinct transformation systems explain the same finite observations.

Investigate whether a demand-relative equivalence can be established without a group action.

Determine which algebraic commitments are unnecessary.

Do not assume symmetry merely because it permits compression.

---

## Investigation G — Quantitative transfer

Let:

\[
(X,d_X),\qquad(Y,d_Y)
\]

be supplied metric spaces.

Suppose:

\[
h:X\to Y
\]

satisfies a supplied Lipschitz bound.

Investigate what finite observations establish about unobserved values.

Derive exact upper and lower prediction bounds in finite examples.

Distinguish:

- Exact prediction.
- Bounded uncertainty.
- Approximate preservation.
- Error propagation.
- Accumulation of approximation errors under composition.

Construct examples where the same finite observations permit arbitrarily different extrapolations when the structural bound is removed.

Investigate whether metric structure is necessary for quantitative transfer or whether weaker comparison structures suffice.

Do not introduce a metric as an unexplained foundational primitive.

---

## Investigation H — Hypothesis-language inadequacy

The previous constructions supply a hypothesis family \(\mathcal H\).

Investigate the unresolved commitment involved in supplying that family.

Distinguish:

1. Internal consistency of \(\mathcal H_E\).
2. Existence of an adequate hypothesis within \(\mathcal H\).
3. Completeness of \(\mathcal H\) for the protected demand.
4. Operational acquisition of a hypothesis.
5. Warrant for excluding hypotheses outside \(\mathcal H\).

Construct two hypothesis families that agree on all tested observations but yield incompatible determined predictions.

Investigate whether additional observations always resolve this disagreement.

Construct examples where:

- Expanding the hypothesis language restores consistency.
- Expanding it destroys a previously determined prediction.
- Restricting it creates unjustified certainty.
- A richer language adds distinctions irrelevant to the protected demand.
- A smaller language preserves every protected prediction.

Determine which forms of language adequacy can be established without a completed external hypothesis universe.

Do not solve this problem by silently introducing a privileged true hypothesis.

---

## Investigation I — Transfer of preservation witnesses

Consider a translation or quotient previously verified on a finite collection of demands and cases.

Investigate when its preservation witness can be reused.

Distinguish:

- Reuse of a proof.
- Reuse of a verified operation.
- Reuse of a representation.
- Reuse of an empirical calibration.
- Reuse of a repair.
- Reuse of a hypothesis.

For each, specify:

1. Original applicability conditions.
2. New applicability conditions.
3. Required comparison between them.
4. Preservation theorem.
5. Failure conditions.
6. Verification cost.
7. Acquisition status.

Investigate whether transferability can itself be expressed as an observation-mediated demand.

Construct examples where a common transfer action is warranted despite unresolved model identity.

Construct examples where the transfer demand is obstructed despite complete agreement on past cases.

---

## Investigation J — Learning as warranted transfer

Return to an investigative state transformation:

\[
S\to S'.
\]

Suppose the transformation was undertaken after a witnessed obstruction.

Investigate whether learning can be characterized by:

1. Preservation of declared protected obligations.
2. Resolution of a previously witnessed obstruction.
3. Acquisition of a transferable structural witness.

Determine which components are necessary, sufficient, optional or merely definitional.

Construct examples where:

- A single successful repair is not transferable.
- A reusable rule is acquired without solving the original problem.
- A previously accepted rule is correctly withdrawn.
- A smaller representation improves transfer.
- A larger representation improves transfer.
- Memorization reproduces all past results but fails on new cases.
- A structural certificate supports infinitely many untested cases.
- A rule transfers only within an explicitly bounded regime.

Investigate whether learning can occur without monotone growth of retained information.

Do not assume that more successful predictions establish better learning without specifying the evaluation demand.

---

## Investigation K — Cross-domain tests

Test only constructions that survived the preceding investigations.

### Case 1 — Baking

Construct a finite model of recipe observations under different supplied conditions.

Distinguish:

- Memorizing a successful recipe.
- Inferring a substitution rule.
- Establishing a ratio invariant.
- Transferring to a new batch size.
- Transferring to a new oven or ingredient.

Construct two candidate recipe models agreeing on all tested batches but predicting different outcomes for a new batch.

Identify which additional measurements or structural commitments distinguish them.

Do not infer culinary facts from the abstract model.

### Case 2 — Chemistry

Construct an abstract finite reaction model.

Distinguish preservation of:

- Stoichiometric constraints.
- Conserved quantities.
- Reaction availability.
- Yield predictions.
- Behavior under changed conditions.

Construct two models agreeing on all observed outputs while differing in an untested condition.

Investigate whether a conserved quantity determines the reaction outcome.

Do not infer chemical mechanisms from formal conservation alone.

### Case 3 — Mathematical proof

Compare:

- Checking finitely many instances.
- Proving a base case.
- Proving an inductive step.
- Proving closure under generators.
- Verifying a proof certificate.

Construct a finite agreement counterexample.

Identify why a finite induction proof establishes an unrestricted theorem while finite instance checking generally does not.

Expose every structural premise.

### Case 4 — Experimental comparisons

Consider separately produced local records and comparisons.

Do not assume a common underlying physical state space.

Investigate whether a comparison rule established on finitely many records can be transferred to new records.

Distinguish:

- Calibration.
- Stable differential relations.
- Closed comparison loops.
- Structural invariants.
- Untested operating regimes.

Construct examples where every tested comparison succeeds but a new comparison fails.

Determine which additional warrants would permit transfer.

### Case 5 — Finite probability tables

Investigate transfer of a joint-representation obstruction across:

- Outcome relabeling.
- Context relabeling.
- Parameter variation.
- Marginal-preserving transformations.
- Changes in the representation class.

Determine which transformations preserve the obstruction through proof and which merely agree on tested examples.

Use the isotropic family \(P_t\) where appropriate.

Do not infer physical ontology.

### Case 6 — Computational representation

Consider a finite collection of verified computational expressions or transitions.

Investigate when a discovered normal form or compressed representation can be applied to an unseen expression.

Distinguish:

- Pattern matching.
- Rewrite-rule applicability.
- Termination.
- Confluence.
- Semantic preservation.
- Preservation of protected operational behavior.

Construct a rewrite system that succeeds on all tested expressions but fails on a new expression.

Construct another whose structural proof establishes preservation for every permitted expression.

Determine what the proof establishes that finite testing does not.

---

# PART IV — ADVERSARIAL REVIEW

Perform three independent passes.

## Reviewer

Identify the strongest exact results.

For each result expose:

- Supplied hypothesis language.
- Supplied evidence.
- Protected demand.
- Structural assumptions.
- Transfer warrant.
- Derived conclusion.
- Scope.
- Acquisition status.

## Adversary

Attempt to refute every substantial claim.

Search specifically for:

- Hidden completed hypothesis universes.
- Hidden privileged true models.
- Hidden probability distributions.
- Hidden assumptions of stationarity.
- Hidden assumptions of uniformity.
- Hidden generator completeness.
- Hidden operation-preservation laws.
- Hidden action correspondence.
- Hidden state-count bounds.
- Hidden metric assumptions.
- Hidden continuity assumptions.
- Hidden identity assumptions.
- Hidden empirical calibration assumptions.
- Finite testing promoted into universal proof.
- Successful prediction promoted into causal explanation.
- Hypothesis uniqueness promoted into hypothesis adequacy.
- Sufficient evidence promoted into minimum evidence.
- Sufficient structural conditions promoted into necessary conditions.
- Universal claims inferred from supplied model restrictions.
- Circular justification of hypothesis-language adequacy.
- Generalization claims that merely relocate the unresolved commitment.

Construct explicit countermodels.

## Response

Repair, weaken or withdraw every attacked claim as necessary.

Record all surviving dependencies.

Distinguish mathematical transfer theorems from empirical transfer warrants.

Do not retain an unjustified conclusion because it provides an attractive foundational narrative.

---

# PART V — REQUIRED OUTPUT

## A. Revised commitment ledger

Retain previous identifiers where appropriate.

For every commitment record:

- Precise meaning.
- Investigative or target level.
- Dependencies.
- Evidentiary status.
- Eliminability.
- Consequence of elimination.

Distinguish genuinely new commitments from renamed commitments.

## B. Corrections ledger

Respond individually to Corrections 1–8.

Mark each accepted, rejected or partially accepted.

Supply mathematical justification.

## C. Exact theorem ledger

For every theorem provide:

- Identifier.
- Statement.
- Premises.
- Complete proof.
- Scope.
- Known limitations.

Do not mark a theorem PROVED if its proof requires an omitted construction.

## D. Countermodel ledger

For every countermodel provide:

- Identifier.
- Target claim.
- Explicit structure.
- Exact evaluation.
- Refuted implication.
- Scope.

## E. Transfer-warrant matrix

For every investigated transfer mechanism record:

- Finite evidence required.
- Structural premises required.
- Whether universal transfer follows.
- Whether approximate transfer follows.
- Whether acquisition is established.
- Whether verification is established.
- Whether empirical grounding is established.
- Failure conditions.

## F. Reusable constructions

For every surviving construction provide:

- Inputs.
- Required warrants.
- Transformation.
- Output.
- Preservation theorem.
- Transfer theorem.
- Failure conditions.
- Composition conditions.
- Acquisition status.

Do not claim formal operadic, categorical or algebraic structure without proving the relevant laws.

## G. Antibody ledger

Record every invalid inference pattern exposed.

For each provide:

- Invalid inference.
- Counterexample.
- Corrected inference.
- Required premises.
- Scope.

## H. Generalization-obstruction audit

Determine which investigated failures arise from:

- Insufficient evidence.
- Inadequate hypothesis language.
- Incorrect structural restriction.
- Missing comparison.
- Missing coverage.
- Missing preservation warrant.
- Missing transfer warrant.
- Resource limitations.
- Invalid reasoning.
- Some additional locus not yet identified.

Do not assume this taxonomy is exhaustive.

## I. Cross-domain findings

Identify only mathematical constructions that survive the six domain tests.

Distinguish formal commonality from empirical commonality.

Do not claim universality from shared notation.

## J. Earliest unresolved boundary

Determine whether the earliest unresolved boundary lies in:

- Distinction.
- Demand.
- Comparison.
- Representation.
- Hypothesis language.
- Structural restriction.
- Warrant.
- Transferability.
- Learning.
- Some earlier commitment not yet identified.

Do not select one merely because it appears in this list.

## K. Next investigation

Return exactly one foundational question arising from the actual unresolved boundary.

---

# FINAL INSTRUCTION

A finite witness can establish an unrestricted conclusion when a warranted structural argument connects that witness to the unrestricted domain.

A finite collection of successful observations does not, by itself, establish such a connection.

Investigate whether this distinction admits a common mathematical treatment across proof, computation, experimentation and learning.

Determine what must be supplied.

Determine what can be derived.

Determine what can be eliminated.

Determine whether the structural warrant can itself be learned from failure without circularly presupposing the structure to be learned.

Do not replace the problem of generalization with an unexplained hypothesis class.

Do not replace the problem of knowledge with successful prediction.

Expose the remaining obstruction.

Do not manufacture closure.

---

# 7. Direction of the research

We are beginning to see a recurring mathematical structure across the investigations.

| Investigation | Unresolved multiplicity | Demand-relative resolution |
|---|---|---|
| Correspondence | Multiple admissible correspondences | Common answer |
| Observation | Multiple worlds sharing a record | Common acceptable action |
| Diagnosis | Multiple possible causes | Common diagnosis, if available |
| Repair | Multiple possible causes | Common acceptable repair |
| Quotienting | Multiple representatives in a fiber | Common compatible witness |
| Generalization | Multiple compatible hypotheses | Common prediction |
| Transfer | Multiple interpretations of applicability | Common warranted reuse |

The repeated pattern is:

\[
\bigcap_{\omega\in\Omega_r}A_d(\omega).
\]

Here, \(\Omega_r\) represents alternatives compatible with a record, and \(A_d(\omega)\) represents acceptable responses under the declared demand.

If the intersection is inhabited, ambiguity need not obstruct the demand.

If the intersection is empty, the current distinctions are insufficient, the demand is infeasible, or some supplied investigative commitment requires revision.

This is becoming a candidate common calculus for the broader programme. It is not yet a foundation independent of supplied alternatives, acceptability criteria and comparison languages.

**Verification and scope:** The mathematical review is manual, not Lean-checked. I have deliberately expanded Investigation 006 to include generator-based transfer, finite-state verification, symmetry, quantitative bounds and hypothesis-language inadequacy. These are research directions rather than established foundational necessities. The stronger results introduced in this review remain conditional on their stated mathematical premises. No repository changes have been made.

---

## RESPONSE

# FOUNDATIONAL INVESTIGATION 006 — RESPONSE

### Preliminary Discipline

All eight corrections in Part I are accepted and proved in full before executing Investigations A–K. Highlights include the complete proof of the one-parameter isotropic probability-table distance formula $\operatorname{dist}_{\max\mathrm{TV}}(P_t, \mathcal{J}) = \max(0, \frac{t - 1/2}{2})$ (`T11c`), the exact 4-state minimality proof for `#_{01}(w) mod 2` (`T_01mod2`), the strengthened restricted-coverage relational categories `Cat_FP` and `Cat_BP` (`T15R`), the sharp Moore-refinement finite-state bound $n_1 + n_2 - 2$ (`T_fsa`), and the exact two-level no-free-transfer analysis (`T_no_free`). Following Part IV, the three-role adversarial review precedes the required ledgers (**A–K**).

---

## PART IV — THREE-ROLE ADVERSARIAL REVIEW

### 1. Reviewer (Strongest Exact Results & Premises)

1. **`T12R` (Empty-Domain-Safe Preservation & Coverage):** Replacing pointwise `(AC_im)` with uniform-answer coverage `(AC_W): W(P') ⊆ v(Y)` repairs `T12` **with zero separate non-emptiness assumption**, even when $X = X' = \emptyset, Y = \emptyset, Y' = \{0\}$! Explicitly separates uniform structural sufficiency over a class from instance-level necessity.
2. **`T13R` (Injectivity vs. Bijectivity & Non-Necessity of Saturation):** Preserving all *non-empty* intersections characterizes injectivity of $q : Y \to Q$; preserving *all* intersections (including $I = \emptyset$, where $\Delta_q(\emptyset) = Q \setminus q(Y)$) characterizes bijectivity; when $Q = q(Y)$, both collapse to injectivity. Saturation is strictly stronger than intersection preservation (even across all subfamilies!) and characterizes **exact membership reflection** ($q^{-1}(q(A_i)) = A_i$).
3. **`T15R` (Restricted-Coverage Relational Categories `Cat_FP` and `Cat_BP`):** Forward-positive relational morphisms with answer coverage restricted solely to $W(P)$ form an exact formal category `Cat_FP`; backward-positive / forward-obstruction morphisms with coverage restricted solely to $W(P')$ form an exact formal category `Cat_BP`. Global totality on $Y$ or $Y'$ is **eliminated**.
4. **`T11c` (Continuous Isotropic Quantitative Obstruction Formula):** For $P_t(a, b \mid x, y) = \frac{1 + ab(-1)^{xy}t}{4}$ ($t \in [0, 1]$), $\operatorname{dist}_{\max\mathrm{TV}}(P_t, \mathcal{J}) = \max(0, \frac{t - 1/2}{2})$ is proved exact for every $t \in [0, 1]$ via explicit joint mixtures $\lambda_t = (2t)\lambda_{1/2} + (1-2t)\lambda_0$ ($t \le 1/2$) and attaining boundary $P_{1/2}$ ($t > 1/2$).
5. **`T8R3` (Unique Minimal-Support Antichain):** Over a finite warrant universe $\mathcal{U}$, every monotone activation predicate $f_C : \mathcal{P}(\mathcal{U}) \to \{0, 1\}$ is uniquely represented by the antichain $\mathcal{M}(f_C)$ of its inclusion-minimal supports.
6. **`T_01mod2` (Exact 4-State Operational Quotient):** For $d(w) = \#_{01}(w) \pmod 2$ under right continuations $\{0, 1\}^*$, the unique coarsest operationally adequate quotient has exactly **4 states** (`(0,0), (0,1), (1,0), (1,1)`), merging $\varepsilon$ with `1`.
7. **`T_no_free` (Finite-Agreement Impossibility — Base & Meta Levels):** Over $\mathcal{H} = Y^X$ (`|Y| ≥ 2`), finite observations excluding $x^*$ determine **zero** constraint on $h(x^*)$ ($V_E(x^*) = Y$). Lifting to the meta-level proves that *positive* structural restrictions $\mathcal{H}$ cannot be deductively learned from finite data alone without a prior meta-restriction $\mathfrak{S}$, whereas *negative* refutation (`H_E = ∅`) IS non-circularly learnable from finite witnesses.
8. **`T_sep`, `T_gen`, `T_fsa`, `T_orb`, `T_lip` (Five Exact Conditional Transfer Theorems):**
   - `T_sep`: Uniform finite determination reduces identically to set cover / hitting set over $\mathcal{P}_D$, with adaptive queries strictly beating non-adaptive set covers (`CM_adapt`: `2` vs `3`).
   - `T_gen`: Agreement on generators $G$ + universal homomorphism laws + induction/generation completeness $\implies$ agreement on all of $\langle G \rangle_{\mathcal{O}}$.
   - `T_fsa`: Two deterministic finite-state machines of sizes $n_1, n_2$ are continuation-equivalent iff they agree on all words of length **$\le n_1 + n_2 - 2$** (sharp bound proved via Moore refinement on $Q_1 \sqcup Q_2$!).
   - `T_orb`: $T$-preservation of $d$ under ANY partial transformation family $T$ (no group axioms!) implies constancy on every undirected $T$-connected component.
   - `T_lip`: $L$-Lipschitzness (and more generally metric-free tolerance entourages!) yields sharp prediction intervals $[\max_i(y_i - L d_X(x^*, x_i)), \min_i(y_i + L d_X(x^*, x_i))]$ with exact composition error bound $\delta_2 + L_2 \delta_1$.

### 2. Adversary (Attacks & Hidden-Commitment Catches)

1. **Attack 1 (All Five Transfer Theorems `T_sep`, `T_gen`, `T_fsa`, `T_orb`, `T_lip` Relocate Universal Warrant Into Their Premises!):** None of the five theorems derives universal transfer from finite observations alone:
   - `T_gen` hides universal warrant in **generation completeness** ($A = \langle G \rangle_{\mathcal{O}}$) and **universal homomorphism laws** (verified by proof, NEVER by finite testing!);
   - `T_fsa` hides universal warrant in the **state-count upper bound $n_1, n_2$** (remove it and `CM_fsa_bound` agrees up to arbitrary length $L$ then fails at $L+1$!);
   - `T_orb` hides universal warrant in **$T$-invariance across untested points of the orbit** (`CM_sym_fail`);
   - `T_lip` hides universal warrant in the **global bound $L$ / tolerance entourage** (`CM_lip_fail`);
   - `T_sep` hides universal warrant in **truth-containment inside $\mathcal{H}$** (`CM_lang`!).
2. **Attack 2 (Hidden Unification Illusion in Section 7's `⋂_{ω ∈ Ω_r} A_d(ω)`):** Writing correspondence, observation, diagnosis, repair, quotient fibers, generalization, and transfer as instances of $\bigcap_{\omega \in \Omega_r} A_d(\omega)$ is a valid **formal pattern**, NOT a derivation of $\Omega_r$! In every single instance, the mathematical pattern presupposes an externally warranted $\Omega_r$ — and **empirical grounding of $\Omega_r$ differs fundamentally across domains** (deductive induction in math vs. physical calibration in labs vs. chemical thermodynamics in baking).
3. **Attack 3 (Hidden Cost/Acquisition Gap in `T_fsa` and `T_sep`):** Checking all words of length $\le n_1 + n_2 - 2$ takes $|\Sigma|^{n_1 + n_2 - 1}$ black-box probes (exponential in $n_1 + n_2$!) unless transition tables are white-box known (where product-BFS takes $O(|\Sigma| n_1 n_2)$!). Similarly, discovering a candidate quotient from finite traces alone (`E` without state bound) NEVER verifies adequacy (`CM_fsa_bound`).
4. **Attack 4 (Antichain Compression `T8R3` Loses Crucial Non-Activation Information):** Replacing $\Gamma_C$ by its unique minimal-support antichain $\mathcal{M}(f_C)$ preserves the Boolean activation function $f_C(V)$ identically, **but silently destroys** proof provenance, cheap verification shortcuts, independent routes if a proof bug hits $\Delta_1$, and stability under future warrant splitting!
5. **Attack 5 (Learning Characterization in Investigation J Risks Circularity):** Requiring a "transferable structural witness" in the definition of learning is **definitional** (`DEFINED`), not derived — AND a genuine learning event can consist purely of **retracting a previously accepted over-general rule** without yet acquiring a new positive rule (`CM_learn_retract`)!

### 3. Response (Repairs, Weakenings & Withdrawals)

- **Attack 1 accepted completely:** Section E's Transfer-Warrant Matrix explicitly identifies the exact **universal structural premise** carrying the transfer load in every single mechanism, and separates *mathematical transfer theorems* (conditional on those premises) from *empirical transfer warrants* (always fallible!).
- **Attack 2 accepted:** Section I explicitly distinguishes the shared *formal pattern* $\bigcap_{\omega \in \Omega_r} A_d(\omega)$ from domain-specific empirical warrants for $\Omega_r$.
- **Attack 3 accepted:** `T_fsa` explicitly separates white-box product-BFS ($O(|\Sigma| n_1 n_2)$) from black-box testing under a state bound ($O(|\Sigma|^{n_1+n_2-1})$ without reset/homing sequences) and unknown state count (impossible to verify finitely, `CM_fsa_bound`).
- **Attack 4 accepted:** `T8R3` explicitly scopes antichain uniqueness strictly to the **monotone activation predicate $f_C$** and exhibits all 5 counterexamples where superset pruning loses other demands.
- **Attack 5 accepted:** Investigation J explicitly treats all three learning clauses as **context-relative definitional axes** (not jointly necessary: `CM_learn_retract` proves legitimate learning by withdrawal alone, and `CM_learn_compress` proves learning by decreasing retained state!).

---

## PART V — REQUIRED OUTPUT

### A. Revised Commitment Ledger

*(Retaining `K1`–`K20`; tightening `K15`, `K19`, `K20`; introducing `K21` only for the genuinely new fallible-restriction hierarchy commitment exposed in Investigation H & Final Instruction.)*

| ID | Precise Meaning | Level | Dependencies | Status | Eliminable? | Consequence of Elimination |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **K1–K11** | Investigative language (`K1`), finite collections/ordinals (`K2`), `#` (`K3`), `K4/K4b`, derived $\approx$ (`K5`), demand/interface retention (`K6/K6b`), criteria $A, Q, B$ (`K7`), actions $\Sigma$ (`K8`), observations $r$ (`K9`), association $\alpha$ (`K10`), per-presentation answer spaces $Y, Y'$ + relation $R_Y$ (`K11`) | Instrument / Target | As in Inv. 005 | **SUPPLIED / DEFINED / CONDITIONAL** | As in Inv. 005 | As in Inv. 005. |
| **K12** | Complete extensional $\Phi$ / exact target family $\mathfrak{F}$ | Target | `K15` | **ELIMINATED FROM ACTOR** for sandwich; **REQUIRED** for exact `(P*, M*, N*)` (`T3c`) | Yes for conservative $(P, M, N)$; no for exact $(P^*, M^*, N^*)$ | Loses correlation precision (`CM_F12`: same $(L, U)$, different $N^*$). |
| **K13–K14** | Quantifier order, polarity & 5-way certifiability (`K13`); shift-closure $\Sigma \cdot C \subseteq C$ & action-simulation $\tau$ (`K14`) | Instrument / Target | `K7`–`K9` | **PROVED** (`T2R2`, `T1R2`, `T16`) | No for certified operational transfer | Conflates correct output with budgeted certifiability (`CM_cert5`) or drops cost/termination bounds (`CM_sim_cost`). |
| **K15** | Active warrant state $S = (V, \Gamma)$ (minimal-support antichain $\mathcal{M}(f_C)$ preserves activation ONLY!) + base warrant soundness | Epistemic / Target | Warrant records | **PROVED** (`T8R3`) / **OPEN** (grounding) | Antichain pruning loses provenance/cost/backup routes | Loses activation tracking (`CM_susp`) or backup verification (`CM_anti_loss`). |
| **K16–K17** | Diagnostic model (`K16`), evaluation profile $\mathcal{E}$ (`K17`) | Meta-investigative | `K7`–`K15` | **OPEN / DEFINED** | Same as Inv. 005 | Same as Inv. 005. |
| **K18–K19** | Relational preservation/reflection `(R_X, R_Y)` (`K18`) + restricted coverage (`W(P)` in `Cat_FP`, `W(P')` in `Cat_BP`, `W(P') ⊆ v(Y)` in `T12R`) (`K19`) | Target | `K7`, `K11` | **PROVED** (`T12R`, `T15R`) | Global totality on $Y, Y'$ **ELIMINATED**; restricted coverage sufficient (not necessary per instance) | Empty-domain or new-answer bugs (`CM_img`, `CM_empty_dom`). |
| **K20** | **Structural transfer premise** (restricted $\mathcal{H}$, generator completeness + homomorphism laws, state-count bound $N$, $T$-invariance, or Lipschitz/tolerance entourage) | Target / Epistemic | `K1`, `K7`, `K9` | **PROVED NECESSARY** for positive transfer (`T_no_free`) | **NO** for any positive conclusion on an untested case $x^*$! | Complete impossibility of predicting untested $x^*$ (`V_E(x^*) = Y`). |
| **K21** | **Fallible hierarchy of structural restrictions** $\mathfrak{S} = \{\mathcal{H}^{(1)}, \mathcal{H}^{(2)}, \dots\}$ + stopping/revision guarantees | Meta-investigative frontier (NEW) | `K15`, `K20` | **OPEN** (earliest boundary, §J) | Yes only if investigation refuses all generalization beyond tested points | Cannot learn/revise structural restrictions without meta-level `T_no_free` regress (`CM_lang`). |

---

### B. Corrections Ledger (Corrections 1–8)

| # | Correction | Verdict | Exact Mathematical Resolution |
| :--- | :--- | :--- | :--- |
| **1** | Empty-domain preservation (`T12`) | **ACCEPTED** | Replaced `(AC_im)` with uniform-answer coverage `(AC_W): W(P') ⊆ v(Y)` in **`T12R`**. On $X=X'=\emptyset, Y=\emptyset, Y'=\{0\}$, $W(P')=\{0\} \not\subseteq \emptyset = v(Y)$, so `(AC_W)` catches the empty-domain bug **automatically without separate non-emptiness assumptions**! Explicitly separated uniform structural sufficiency from per-instance necessity (`CM_nosurj`). |
| **2** | Quotient intersections & empty families (`T13`) | **ACCEPTED** | Proved **`T13R`**: with explicit ambient universes $\bigcap^Y, \bigcap^Q$, preserving all **non-empty** intersections $\iff$ injectivity of $q$; preserving **all** intersections (including $I=\emptyset$, where $\Delta_q(\emptyset) = Q \setminus q(Y)$) $\iff$ bijectivity of $q$; when $Q = q(Y)$, both reduce to injectivity. |
| **3** | Saturation is sufficient, not necessary | **ACCEPTED** | Withdrew every claim that saturation is necessary for sound lossy compression. Separated all 5 demands in **`T13R2`**: saturation characterizes **exact membership reflection** ($q^{-1}(q(A_i)) = A_i$), whereas even preserving *every* non-empty subfamily intersection holds without saturation (`A_1={0}, A_2={0,1}, q(0)=q(1)=\star`), and preserving solvability alone is strictly weaker still (`CM_solv_weak`). |
| **4** | Restricted relational coverage composes (`T15`) | **ACCEPTED & STRENGTHENED** | Proved **`T15R`**: forward-positive morphisms with answer coverage restricted solely to $W(P)$ form an exact formal category `Cat_FP`, and backward-positive morphisms with coverage restricted solely to $W(P')$ form an exact formal category `Cat_BP` — eliminating global answer totality while keeping empirical warrant composition strictly separate (`CM_emp_comp`). |
| **5** | Operational simulation `T16` overclaims | **ACCEPTED** | Repaired matrix & proved explicit countermodels (`CM_sim_term`, `CM_sim_tgt`, `CM_sim_cert`, `CM_sim_cost`) for termination, target-only continuations, proof certificates, resource bounds, and acquisition costs; stated exact additional sufficient conditions for each (e.g., $c'(\tau(a)) \le K c(a) + B_0$ for cost preservation). |
| **6** | Exact 4-state minimal quotient for `#_{01}(w) mod 2` | **ACCEPTED & PROVED** | Withdrew the 5-state claim. Proved **`T_01mod2`**: `q(w) = (p, b)` has exactly **4 reachable, pairwise-distinguishable states** (`ε, 0, 01, 010`, distinguished by `ε` and `1`), forming the unique coarsest right-operational quotient; proved that adding **left-concatenation** (`L = 0`: `0·ε = 0` vs `0·1 = 01`) restores the $\varepsilon$ vs `1` distinction! |
| **7** | Generalized isotropic quantitative obstruction `P_t` | **ACCEPTED & PROVED** | Proved **`T11c`**: $\operatorname{dist}_{\max\mathrm{TV}}(P_t, \mathcal{J}) = \max(0, \frac{t-1/2}{2})$ for ALL $t \in [0, 1]$ via explicit convex mixture $\lambda_t = (2t)\lambda_{1/2} + (1-2t)\lambda_0$ for $t \le 1/2$ and sharp lower bound + attaining $P_{1/2}$ for $t > 1/2$. |
| **8** | Unique minimal-support antichain (`T8R2`) | **ACCEPTED & PROVED** | Proved **`T8R3`**: over finite $\mathcal{U}$, monotone $f_C(V)$ uniquely determines the antichain $\mathcal{M}(f_C)$ of inclusion-minimal supports. Exhibited 5 explicit countermodels (`CM_anti_loss`) where superset removal destroys provenance, cheap verification, acquisition cost, bug-backup routes, or behavior under warrant splitting. |

---

### C. Exact Theorem Ledger

#### `T11c` — Exact Distance of the One-Parameter Isotropic Family $P_t$ to $\mathcal{J}$ [**PROVED**]
- **Statement:** For $t \in [0, 1]$, define $P_t(a, b \mid x, y) := \frac{1 + ab(-1)^{xy} t}{4}$ ($x, y \in \{0, 1\},\ a, b \in \{-1, +1\}$). Let $\mathcal{J}$ be the set of four-context families admitting a single non-negative joint distribution on $\{-1, +1\}^4$. Then:
  $$\operatorname{dist}_{\max\mathrm{TV}}(P_t, \mathcal{J}) := \inf_{Q \in \mathcal{J}} \max_{x, y \in \{0, 1\}} \operatorname{TV}(P_{t,xy}, Q_{xy}) = \max\!\left(0,\, \frac{t - \tfrac{1}{2}}{2}\right).$$
- **Proof:**
  - *Case $0 \le t \le \frac{1}{2}$:* Let $\lambda_{1/2}$ put weight $\frac{1}{8}$ on the 8 assignments $\omega = (a_0, a_1, b_0, b_1) \in \{-1,+1\}^4$ with $a_0(b_0+b_1)+a_1(b_0-b_1) = +2$ (proved in `T11b` to yield $P_{1/2}$), and let $\lambda_0$ put weight $\frac{1}{16}$ on all 16 assignments (yielding uniform $P_0$). Set $\lambda_t := (2t)\lambda_{1/2} + (1 - 2t)\lambda_0$. Since $0 \le 2t \le 1$, $\lambda_t \ge 0$ and $\sum_\omega \lambda_t(\omega) = 1$; by linearity of marginals, $\lambda_t$ yields $2t P_{1/2} + (1-2t) P_0 = \frac{1 + ab(-1)^{xy} t}{4} = P_t$. Hence $P_t \in \mathcal{J}$ and distance is $0$.
  - *Case $\frac{1}{2} < t \le 1$:* $E_{xy}(P_t) = (-1)^{xy} t$, so $S(P_t) = 4t$. For any $Q \in \mathcal{J}$, $S(Q) \le 2$ (`T11`), and $|E_{xy}(P_t) - E_{xy}(Q)| \le \sum_{a,b} |P_{t,xy}(a,b) - Q_{xy}(a,b)| = 2\operatorname{TV}(P_{t,xy}, Q_{xy}) \le 2\epsilon$, giving $4t - 2 \le S(P_t) - S(Q) \le 8\epsilon \implies \epsilon \ge \frac{t - 1/2}{2}$. Taking $Q = P_{1/2} \in \mathcal{J}$ gives $\operatorname{TV}(P_{t,xy}, P_{1/2,xy}) = \frac{1}{2} \cdot 4 \cdot \frac{t - 1/2}{4} = \frac{t - 1/2}{2}$ on every context $(x, y)$, attaining the bound. $\blacksquare$
- **Scope:** Exact finite rational/real probability tables; zero Hilbert-space or ontological assumptions.

#### `T8R3` — Unique Minimal-Support Antichain Representation [**PROVED**]
- **Statement:** Over a finite warrant universe $\mathcal{U}$, let $f_C : \mathcal{P}(\mathcal{U}) \to \{0, 1\}$ be monotone ($V_1 \subseteq V_2 \Rightarrow f_C(V_1) \le f_C(V_2)$). Define $\mathcal{M}(f_C) := \{\Delta \subseteq \mathcal{U} \mid f_C(\Delta) = 1 \land \forall \Delta' \subsetneq \Delta,\ f_C(\Delta') = 0\}$. Then $\mathcal{M}(f_C)$ is the **unique** antichain $\mathcal{A} \subseteq \mathcal{P}(\mathcal{U})$ satisfying $\forall V \subseteq \mathcal{U},\ f_C(V) = \bigvee_{\Delta \in \mathcal{A}} [\Delta \subseteq V]$.
- **Proof:** Clearly $\mathcal{M}(f_C)$ is an antichain. If $\Delta \in \mathcal{M}(f_C)$ and $\Delta \subseteq V$, monotonicity gives $f_C(V) \ge f_C(\Delta) = 1$. Conversely, if $f_C(V) = 1$, finiteness of $V$ yields an inclusion-minimal $\Delta \subseteq V$ with $f_C(\Delta) = 1$, so $\Delta \in \mathcal{M}(f_C)$. For uniqueness, let $\mathcal{A}$ be any antichain representing $f_C$. If $\Delta \in \mathcal{A}$, then $f_C(\Delta) = 1$; no $\Delta' \subsetneq \Delta$ has $f_C(\Delta') = 1$ (else some $\Delta'' \in \mathcal{A}$ satisfies $\Delta'' \subseteq \Delta' \subsetneq \Delta$, contradicting the antichain property), so $\mathcal{A} \subseteq \mathcal{M}(f_C)$. Conversely, for $\Delta \in \mathcal{M}(f_C)$, $f_C(\Delta) = 1$ yields $\Delta_0 \in \mathcal{A}$ with $\Delta_0 \subseteq \Delta$; since $f_C(\Delta_0) = 1$ and $\Delta$ is minimal, $\Delta_0 = \Delta \in \mathcal{A}$. $\blacksquare$

#### `T12R` — Empty-Domain-Safe Functional Preservation & Coverage [**PROVED**]
- **Statement:** For $P = (X, Y, A)$, $P' = (X', Y', A')$ and maps $u : X \to X'$, $v : Y \to Y'$ (with **no** non-emptiness assumption on $X, X', Y, Y'$!):
  1. `(FP) ∧ (XC)` $\implies$ $\forall y \in W(P),\ v(y) \in W(P')$ (hence $W(P) \neq \emptyset \Rightarrow W(P') \neq \emptyset$).
  2. `(RF) ∧ (AC_W)` (where `(AC_W)` is $W(P') \subseteq v(Y)$) $\implies$ $W(P') \neq \emptyset \Rightarrow W(P) \neq \emptyset$ (and $W(P) = \emptyset \Rightarrow W(P') = \emptyset$).
  3. `(FP) ∧ (RF) ∧ (XC) ∧ (AC_W)` $\implies$ ($W(P) \neq \emptyset \iff W(P') \neq \emptyset$).
- **Proof:** (1) Take $y \in W(P)$. Then $v(y) \in Y'$. If $X' = \emptyset$, $W(P') = Y' \ni v(y)$; if $x' \in X'$, `(XC)` yields $x \in X$ with $u(x) = x'$, and `(FP)` gives $v(y) \in A'(u(x)) = A'(x')$. Thus $v(y) \in W(P')$. (2) Take $y' \in W(P')$. By `(AC_W)`, choose $y \in Y$ with $v(y) = y'$. If $X = \emptyset$, $W(P) = Y \ni y$; if $x \in X$, then $u(x) \in X'$, so $v(y) = y' \in A'(u(x))$, and `(RF)` yields $y \in A(x)$. Thus $y \in W(P)$. (3) Immediate from (1) and (2). $\blacksquare$
- **Limitations:** Conditions are uniformly sufficient across all $(A, A')$ obeying them, NOT necessary on every individual instance (`CM_nosurj`).

#### `T13R` — Complete Classification of Quotient Intersection Preservation [**PROVED**]
- **Statement:** Let $q : Y \to Q$ and write $\bigcap^Y_I A_i$ (ambient $Y$) and $\bigcap^Q_I q(A_i)$ (ambient $Q$), with discrepancy $\Delta_q(\mathcal{A}) := (\bigcap^Q_I q(A_i)) \setminus q(\bigcap^Y_I A_i)$.
  1. For $I \neq \emptyset$: $z \in \Delta_q(\mathcal{A}) \iff (\forall i \in I,\ A_i \cap q^{-1}(z) \neq \emptyset) \land (\bigcap_{i \in I}(A_i \cap q^{-1}(z)) = \emptyset)$. For $I = \emptyset$: $\Delta_q(\emptyset) = Q \setminus q(Y)$.
  2. $\Delta_q(\mathcal{A}) = \emptyset$ for all **non-empty** families $\mathcal{A}$ **iff** $q$ is injective.
  3. $\Delta_q(\mathcal{A}) = \emptyset$ for **all** families $\mathcal{A}$ (including $I = \emptyset$) **iff** $q$ is bijective (equivalently, injective whenever $Q = q(Y)$).
  4. Exact membership reflection ($\forall i \in I, \forall y \in Y,\ q(y) \in q(A_i) \Rightarrow y \in A_i$) holds **iff** every $A_i$ is $q$-saturated ($A_i = q^{-1}(q(A_i))$); saturation strictly implies $\Delta_q(\mathcal{S}) = \emptyset$ for every non-empty subfamily $\mathcal{S} \subseteq \mathcal{A}$, but not conversely (`CM_unsat`).
- **Proof:** (1) $I \neq \emptyset$ proved in `T13`; for $I = \emptyset$, $\bigcap_\emptyset^Q = Q$ and $q(\bigcap_\emptyset^Y) = q(Y)$, giving $Q \setminus q(Y)$. (2) Proved in `T13(3)`. (3) Combining (2) with $\Delta_q(\emptyset) = \emptyset \iff Q = q(Y)$ gives injectivity + surjectivity = bijectivity. (4) $q(y) \in q(A_i) \iff y \in q^{-1}(q(A_i))$, so reflection is $q^{-1}(q(A_i)) \subseteq A_i \iff A_i = q^{-1}(q(A_i))$; non-necessity for subfamily intersections is witnessed by `CM_unsat`. $\blacksquare$

#### `T15R` — Restricted-Coverage Relational Transport Categories `Cat_FP` and `Cat_BP` [**PROVED**]
- **Statement:** Let objects be presentations $P = (X, Y, A)$.
  1. Define `Cat_FP` morphisms $(R_X, R_Y) : P \to P'$ by: (i) $R_X$ right-total; (ii) $R_Y$ left-total **on $W(P)$ only**; (iii) pair-preservation $(x R_X x' \land y R_Y y' \land y \in A(x)) \Rightarrow y' \in A'(x')$. Under componentwise relational composition $(R_{X,2}\circ R_{X,1}, R_{Y,2}\circ R_{Y,1})$ with identities $(\Delta_X, \Delta_Y)$, `Cat_FP` is a **formal category**, and every morphism preserves $W(P) \neq \emptyset \Rightarrow W(P') \neq \emptyset$.
  2. Define `Cat_BP` morphisms $(R_X, R_Y) : P \to P'$ by: (i) $R_X$ left-total; (ii) $R_Y$ right-total **on $W(P')$ only**; (iii) pair-reflection $(x R_X x' \land y R_Y y' \land y' \in A'(x')) \Rightarrow y \in A(x)$. Under the same composition and identities, `Cat_BP` is a **formal category**, and every morphism transports obstructions forward ($W(P) = \emptyset \Rightarrow W(P') = \emptyset$).
- **Proof:** (1) Given $P_0 \xrightarrow{R_1} P_1 \xrightarrow{R_2} P_2$ in `Cat_FP`: right-totality of $R_X$ and pair-preservation compose (`T15`). For restricted left-totality on $W(P_0)$: let $y_0 \in W(P_0)$; (ii) of $R_1$ gives $y_1 \in Y_1$ with $y_0 R_{Y,1} y_1$; for every $x_1 \in X_1$, right-totality of $R_{X,1}$ gives $x_0 \in X_0$ with $x_0 R_{X,1} x_1$, and pair-preservation gives $y_1 \in A_1(x_1)$, so **$y_1 \in W(P_1)$**! Thus (ii) of $R_2$ applies to $y_1$, giving $y_2 \in Y_2$ with $y_1 R_{Y,2} y_2$, hence $y_0 (R_{Y,2}\circ R_{Y,1}) y_2$. Identities $(\Delta_X, \Delta_Y)$ clearly lie in `Cat_FP`, and relational composition is associative and unital. (2) Exact dual: start with $y_2 \in W(P_2)$, pull back via $R_2$ to $y_1 \in W(P_1)$, then via $R_1$ to $y_0 \in W(P_0)$. $\blacksquare$

#### `T_01mod2` — Exact 4-State Operational Quotient for `#_{01}(w) mod 2` [**PROVED**]
- **Statement:** For $H = \{0, 1\}^*$, $\Sigma = \{0, 1\}$, $C = \{0, 1\}^*$, $d(w) = \#_{01}(w) \pmod 2$, the map $q(w) = (d(w), [w\text{ ends in }0]) \in \{0, 1\}^2$ (with $q(\varepsilon) = (0, 0)$) induces the unique coarsest operationally adequate quotient $H/{\equiv_{d, C}}$, which has **exactly 4 states**.
- **Proof:** Exact update check: $q(w0) = (p, 1)$ (appending `0` adds no `01` and sets `ends0=1`) and $q(w1) = (p \oplus b, 0)$ (appending `1` adds `1` iff `w` ended in `0`, and sets `ends0=0`). By induction on $|c|$, $q(w)=q(w') \Rightarrow \forall c, d(wc)=d(w'c)$. All 4 states are reachable: $q(\varepsilon)=(0,0), q(0)=(0,1), q(01)=(1,0), q(010)=(1,1)$. Pairwise distinguishability: states with unequal $p$ differ at $c = \varepsilon$; `(0,0)` vs `(0,1)` differ at $c = 1$ (`d(1)=0 ≠ 1=d(01)`); `(1,0)` vs `(1,1)` differ at $c = 1$ (`d(011)=1 ≠ 0=d(0101)`). Hence $q(w)=q(w') \iff w \equiv_{d, C} w'$, giving exactly 4 classes. $\blacksquare$ *(Adding left-concatenation `L = 0` separates $\varepsilon$ from `1`: $d(0\varepsilon)=0 \neq 1=d(01)$.)*

#### `T_no_free` — Finite-Agreement Impossibility Theorem (Base & Meta Levels) [**PROVED**]
- **Statement:** Let $X$ contain an untested $x^* \notin X_E = \{x_1, \dots, x_n\}$, let $|Y| \ge 2$ (`y_0 ≠ y_1`), and let $\mathcal{H} = Y^X$. For any consistent finite observations $E = \{(x_i, y_i)\}_{i=1}^n$ (single-valued on $X_E$), $V_E(x^*) = Y$ (`|V_E(x^*)| ≥ 2`), so no prediction at $x^*$ is determined. Moreover, at the meta-level over $\mathfrak{S} = \mathcal{P}(Y^X)$ (all unrestricted hypothesis classes), for any finite history $E$, there exist $\mathcal{H}_0, \mathcal{H}_1 \in \mathfrak{S}$ both consistent with $E$ that uniquely determine $h(x^*) = y_0$ and $h(x^*) = y_1$ respectively.
- **Proof:** For each $y \in Y$, define $h_y(x_i) := y_i$ on $X_E$, $h_y(x^*) := y$, and $h_y(x) := y_0$ elsewhere. Then $h_y \in Y^X = \mathcal{H}_E$ and $h_y(x^*) = y$, proving $V_E(x^*) = Y$. At the meta-level, take $\mathcal{H}_0 := \{h_{y_0}\}$ and $\mathcal{H}_1 := \{h_{y_1}\}$: both satisfy $\mathcal{H}_{k, E} = \{h_{y_k}\} \neq \emptyset$ and yield opposite determined predictions $y_0 \neq y_1$. $\blacksquare$

#### `T_sep` — Finite Determination as Set Cover / Hitting Set [**PROVED**]
- **Statement:** For finite $\mathcal{H} \subseteq Y^X$ and protected demand set $D$, let $\mathcal{P}_D := \{\{h, h'\} \subseteq \mathcal{H} : h \not\equiv_D h'\}$ and $S(x) := \{\{h, h'\} \in \mathcal{P}_D : h(x) \neq h'(x)\}$. A non-adaptive query set $Q \subseteq X$ determines $D$ on every $h \in \mathcal{H}$ **iff** $\bigcup_{x \in Q} S(x) = \mathcal{P}_D$. Adaptive decision trees can strictly beat minimum non-adaptive set-cover size (`CM_adapt`).
- **Proof:** $Q$ determines $D$ across $\mathcal{H}$ $\iff$ $\forall h, h' \in \mathcal{H},\ ((\forall x \in Q, h(x)=h'(x)) \Rightarrow h \equiv_D h')$ $\iff$ $\forall \{h, h'\} \in \mathcal{P}_D,\ \exists x \in Q,\ h(x) \neq h'(x)$ $\iff$ $\mathcal{P}_D \subseteq \bigcup_{x \in Q} S(x)$. Adaptive separation proved in `CM_adapt`. $\blacksquare$

#### `T_gen` — Structural Transfer Through Generators & Homomorphisms [**PROVED**]
- **Statement:** Let $(A, \mathcal{O})$ be generated by $G \subseteq A$ under finitary operations $\mathcal{O}$ (i.e., $A$ is the smallest subset of $A$ containing $G$ and closed under $\mathcal{O}$). If $f_1, f_2 : (A, \mathcal{O}) \to (B, \mathcal{O}')$ are homomorphisms agreeing on $G$ ($\forall g \in G,\ f_1(g) = f_2(g)$), then $f_1(a) = f_2(a)$ for all $a \in A$.
- **Proof:** Let $E := \{a \in A : f_1(a) = f_2(a)\}$. Then $G \subseteq E$, and for any $r$-ary $\omega \in \mathcal{O}$ and $a_1, \dots, a_r \in E$, $f_1(\omega(a_1,\dots,a_r)) = \omega'(f_1(a_1),\dots,f_1(a_r)) = \omega'(f_2(a_1),\dots,f_2(a_r)) = f_2(\omega(a_1,\dots,a_r))$, so $\omega(a_1,\dots,a_r) \in E$. By minimality of generated $A$, $A \subseteq E$. $\blacksquare$

#### `T_fsa` — Exact Finite-State Verification & Sharp $n_1 + n_2 - 2$ Distinguishing Bound [**PROVED**]
- **Statement:** Let $M_1 = (Q_1, q_{1,0}, \Sigma, \delta_1, \text{out}_1)$ and $M_2 = (Q_2, q_{2,0}, \Sigma, \delta_2, \text{out}_2)$ be deterministic finite-state machines with $|Q_1| = n_1 \ge 1, |Q_2| = n_2 \ge 1$.
  1. $M_1$ and $M_2$ agree on all $w \in \Sigma^*$ iff every state reachable from $(q_{1,0}, q_{2,0})$ in $M_1 \times M_2$ ($\le n_1 n_2$ states, decidable in $O(|\Sigma| n_1 n_2)$ white-box time) has $\text{out}_1(q_1) = \text{out}_2(q_2)$.
  2. If $M_1$ and $M_2$ are inequivalent, there exists a distinguishing word $w \in \Sigma^*$ of length **$|w| \le n_1 + n_2 - 2$**, and this bound is sharp for every $n_2 \ge 1$ (with $n_1 = 1$).
- **Proof:** (1) Standard reachable product invariant: $(q_1, q_2) = (\delta_1^*(q_{1,0}, w), \delta_2^*(q_{2,0}, w))$ for some $w \in \Sigma^*$. (2) Form $Q = Q_1 \sqcup Q_2$ (`|Q| = n_1 + n_2`) and $k$-equivalence $\sim_k$ (`agree on all words of length ≤ k`). If $\sim_k = \sim_{k+1}$, then $\sim_k$ is a right congruence and equals $\sim_\infty$. Assume $q_{1,0} \not\sim_\infty q_{2,0}$. Then $\text{out}$ cannot be constant on $Q$ (else $\sim_0 = Q\times Q = \sim_1 = \sim_\infty$), so $\sim_0$ has $\ge 2$ equivalence classes. Each strict refinement $\sim_k \supsetneq \sim_{k+1}$ adds at least 1 class, and there are at most $n_1 + n_2$ classes total, permitting at most $(n_1 + n_2) - 2$ strict refinements. Hence $\sim_{n_1 + n_2 - 2} = \sim_\infty$, so $q_{1,0} \not\sim_{n_1 + n_2 - 2} q_{2,0}$, yielding a distinguishing word of length $\le n_1 + n_2 - 2$. Sharpness: $M_1$ constant `0` ($n_1=1$) vs. $M_2$ ($n_2$ states) outputting `1` iff $|w| \ge n_2 - 1$ (`n_1 + n_2 - 2 = n_2 - 1`). $\blacksquare$

#### `T_orb` — Group-Free Orbit-Component Transfer [**PROVED**]
- **Statement:** Let $T$ be any family of partial maps $t : \operatorname{dom}(t) \subseteq X \to X$ and let $d : X \to Y$ satisfy $\forall t \in T,\ \forall x \in \operatorname{dom}(t),\ d(t(x)) = d(x)$. Let $\leftrightarrow_T^*$ be the symmetric transitive closure of $\{(x, t(x)) : t \in T,\ x \in \operatorname{dom}(t)\}$. Then $x \leftrightarrow_T^* y \implies d(x) = d(y)$ (no group inverses, identity, associativity, or totality required).
- **Proof:** Induction on path length $k$ in the undirected graph of $T$-edges: base $k = 0$ ($x = y$) trivial; step $x_i \to x_{i+1}$ gives $d(x_{i+1}) = d(t_i(x_i)) = d(x_i)$, and reverse step $x_{i+1} \to x_i$ gives $d(x_i) = d(t_i(x_{i+1})) = d(x_{i+1})$. $\blacksquare$

#### `T_lip` — Quantitative Transfer & Composition Error Propagation (With Metric Elimination) [**PROVED**]
- **Statement:**
  1. Let $h : X \to \mathbb{R}$ satisfy $|h(x) - h(x')| \le b(x, x')$ for an arbitrary non-negative bound function $b : X \times X \to \mathbb{R}_{\ge 0}$ (no metric symmetry/triangle inequality required!). Given finite $E = \{(x_i, y_i)\}_{i=1}^n$ with $h(x_i) = y_i$, every $x^* \in X$ satisfies:
     $$\max_i \bigl(y_i - b(x^*, x_i)\bigr) \;\le\; h(x^*) \;\le\; \min_i \bigl(y_i + b(x^*, x_i)\bigr).$$
     When $(X, d_X)$ is a metric space and $b = L d_X$, both bounds are sharp (attained by $L$-Lipschitz McShane–Whitney extensions!).
  2. If $\tilde{h}_1, \tilde{h}_2$ approximate $h_1, h_2$ with pointwise errors $\le \delta_1, \delta_2$ and $h_2$ is $L_2$-Lipschitz, then $|\tilde{h}_2(\tilde{h}_1(x)) - h_2(h_1(x))| \le \delta_2 + L_2 \delta_1$.
- **Proof:** (1) For every $i$, $|h(x^*) - y_i| = |h(x^*) - h(x_i)| \le b(x^*, x_i) \iff y_i - b(x^*, x_i) \le h(x^*) \le y_i + b(x^*, x_i)$; take $\max$ of lower bounds and $\min$ of upper bounds. On $X=\{0,1,2\}, d_X(u,v)=|u-v|, L=2, E=\{(0,1),(2,3)\}$, $h(1) \in [1, 3]$ with both endpoints attained by $(1,1,3)$ and $(1,3,3)$. (2) Triangle inequality: $|\tilde{h}_2(\tilde{h}_1(x)) - h_2(h_1(x))| \le |\tilde{h}_2(\tilde{h}_1(x)) - h_2(\tilde{h}_1(x))| + |h_2(\tilde{h}_1(x)) - h_2(h_1(x))| \le \delta_2 + L_2 |\tilde{h}_1(x) - h_1(x)| \le \delta_2 + L_2 \delta_1$. $\blacksquare$

---

### D. Countermodel Ledger

| ID | Target Claim Refuted | Explicit Structure | Exact Evaluation | Refuted Implication | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **CM_empty_dom** | `T12` with `(AC_im)` handles empty $X$ | $X=X'=Y=\emptyset, Y'=\{0\}$ | `(FP),(RF),(XC),(AC_im)` hold vacuously, yet $W(P)=\emptyset \neq \{0\}=W(P')$; fixed by `(AC_W)` (`{0} ⊈ ∅`) | `(AC_im)` fails at $X=\emptyset$ | Empty presentations (`T12R`) |
| **CM_nosurj** | `(XC)` ($u(X)=X'$) is necessary for preservation | $X=\{a\}, X'=\{a',b'\}, u(a)=a', Y=Y'=\{0\}, A=A'\equiv\{0\}$ | $u$ non-surjective, yet $W(P)=W(P')=\{0\}$ | Structural sufficiency $\not\Rightarrow$ instance necessity | Single instances (`T12R`) |
| **CM_F12** | Tight $(L, U)$ determines exact uncertainty | $U=\{a,b\}, L=\emptyset, Y=\{0,1,2\}, A(a)=\{0\}, A(b)=\{1\}$; $\mathfrak{F}_1=\{\{a\},\{b\}\}$ vs $\mathfrak{F}_2=\{\emptyset,\{a,b\}\}$ | Same $(L, U)=(\emptyset,\{a,b\})$, yet $N^*(\mathfrak{F}_1)=\{2\} \neq \emptyset = N^*(\mathfrak{F}_2)$ | $(L,U)$ forgets correlation (`T3c`) | Correlated $\mathfrak{F}$ |
| **CM_unsat** | Saturation is necessary for subfamily intersection preservation | $Y=\{0,1\}, Q=\{\star\}, q(0)=q(1)=\star, A_1=\{0\}, A_2=\{0,1\}$ | $A_1$ unsaturated, yet $q(\bigcap_S A_i) = \{\star\} = \bigcap_S q(A_i)$ for all $\emptyset \neq S \subseteq \{1,2\}$ | Saturation $\not\Leftarrow$ intersection preservation | Quotient compression (`T13R`) |
| **CM_solv_weak** | Solvability preservation $\Rightarrow$ exact intersection preservation | $Y=\{0,1,2,3\}, q(0)=q(1)=z_1, q(2)=q(3)=z_2, A_1=\{0,2\}, A_2=\{1,2\}$ | $q(A_1\cap A_2)=\{z_2\} \neq \{z_1,z_2\}=q(A_1)\cap q(A_2)$, yet both sides are non-empty! | Solvability preservation strictly weaker than `Δ_q = ∅` | Quotient compression |
| **CM_sim_cost** | `T16` with $|\tau(a)|=1$ preserves resource cost / termination / target continuations | $H=H'=\{0,1\}^*, \Sigma=\{a\}, \Sigma'=\{a', b'\}, \tau(a)=a'$; $c(a)=1, c'(a')=10^6$; $d'(h'b')$ arbitrary | `T16` holds on all $\tau^*(\Sigma^*)$, yet cost blows up $10^6\times$ and $b'$ is unconstrained | `T16` $\not\Rightarrow$ cost or target-only preservation | Operational simulation |
| **CM_anti_loss** | Minimal-support antichain $\mathcal{M}(f_C)$ preserves cost / provenance / bug resilience | $\Delta_1=\{\gamma_1\}$ (proof cost `10^6`, buggy!), $\Delta_2=\{\gamma_1, \gamma_2\}$ (proof cost `1`, valid) | Pruning $\Delta_2$ preserves $f_C(V)$, yet multiplies verification cost by $10^6$ and loses the sole bug-free derivation! | Activation equivalence $\not\Rightarrow$ proof/cost equivalence | Warrant compression (`T8R3`) |
| **CM_adapt** | Adaptive evidence cost $\ge$ minimum non-adaptive set-cover size | $\mathcal{H}=\{h_1..h_4\}$ on $\{x_0,x_1,x_2\}$: `000, 010, 100, 101` | Non-adaptive cover needs all 3 queries; adaptive (`x_0`, then `x_1` or `x_2`) uses max 2! | Non-adaptive min cover $\neq$ adaptive min cost | Evidence acquisition (`T_sep`) |
| **CM_gen_coh** | Generator agreement + formal homomorphism rule suffices without relation coherence | $\mathbb{Z}/2\mathbb{Z}$ (`1+1=0`), try $f(1)=1 \in \mathbb{Z}$ with $f(x+y)=f(x)+f(y)$ | $f(0) = f(1+1) = 2 \neq 0 = f(0)$ — ill-defined! | Generators alone $\not\Rightarrow$ well-defined homomorphism | Non-free algebras (`T_gen`) |
| **CM_fsa_bound** | Finite testing up to length $L$ verifies unknown finite-state system without state bound | $M_1$ (1 state, always `0`) vs $M_2$ ($L+2$ states, `1` iff $|w| \ge L+1$) | Identical on all $\Sigma^{\le L}$, disagree at $|w| = L+1$ | Finite test $\not\Rightarrow$ equivalence without state bound | Black-box FSA (`T_fsa`) |
| **CM_lang** | Consistent, uniquely-predicting hypothesis class $\Rightarrow$ correct transfer | $X=\{a,b\}, Y=\{0,1\}, E=\{(a,0)\}$; $\mathcal{H}_1=\{(0,0),(1,1)\}$ vs $\mathcal{H}_2=\{(0,1),(1,0)\}$ | $\mathcal{H}_{1,E}$ uniquely predicts `0`, $\mathcal{H}_{2,E}$ uniquely predicts `1` on exact same $E$! | Internal determination $\not\Rightarrow$ hypothesis adequacy | Hypothesis selection (Inv. H) |
| **CM_learn_retract** | Learning requires acquiring a new positive rule | Prior state holds over-general rule `∀n, op 0 n = n`; failure on `Nat.mul` retracts rule to `Unresolved` | No new positive rule acquired, yet false accepts drop from $>0$ to `0` | Positive rule acquisition is NOT necessary for learning | Learning definition (Inv. J) |

---

### E. Transfer-Warrant Matrix

| Transfer Mechanism | Finite Evidence Required | Structural Premises Required | Universal Transfer? | Approx. Transfer? | Acquisition Established? | Verification Established? | Empirical Grounding? | Failure Conditions |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **1. Unrestricted $\mathcal{H} = Y^X$ (`T_no_free`)** | Any finite $E$ omitting $x^*$ | None | **NO** (`V_E = Y`) | **NO** | N/A | N/A | N/A | Always fails on untested $x^*$ |
| **2. Finite Hypothesis Class $\mathcal{H}$ (`T_sep`)** | Hitting set $Q$ for $\mathcal{P}_D$ | True behavior $\in \mathcal{H}$ | **YES** (conditional on $\mathcal{H}$) | If set-valued $A_h$ | Set cover (NP-hard in general) | Checkable on finite $\mathcal{H}$ | **NO** (`CM_lang`) | True behavior $\notin \mathcal{H}$ |
| **3. Generators + Homomorphisms (`T_gen`)** | Agreement on finite $G$ | Generation $A=\langle G\rangle_{\mathcal{O}}$ + universal homomorphism laws + relation coherence | **YES** (exact, infinite $A$!) | No | Proof-based | Kernel check of base + step | **NO** (deductive only) | Unproved generation or coherence clash (`CM_gen_coh`) |
| **4. Finite-State Bound (`T_fsa`)** | White-box tables OR tests $\le n_1+n_2-2$ | Determinism + explicit state-count bound $n_1, n_2$ | **YES** (all $\Sigma^*$) | No | White-box $O(|\Sigma|n_1n_2)$; black-box exp. without reset | **YES** under bound | **NO** (bound assumed) | Actual states $> n_k$ (`CM_fsa_bound`) |
| **5. Partial Symmetry / Orbits (`T_orb`)** | 1 value per connected component | $d(t(x)) = d(x)$ for all $t \in T$ on $\operatorname{dom}(t)$ | **YES** (within orbit) | No | Reachability check | Checkable if $T$ small | **NO** (symmetry assumed) | Broken symmetry or separate orbits |
| **6. Quantitative / Lipschitz / Entourage (`T_lip`)** | Finite $E = \{(x_i, y_i)\}$ | Global bound $|h(x)-h(x')| \le b(x,x')$ (no metric needed!) | Interval exact; point only if $b=0$ | **YES** (sharp interval) | Direct $\max/\min$ in $O(n)$ | Direct check | **NO** (bound $b$ assumed) | Discontinuity / sharp regime change exceeding $b$ |
| **7. Relational Transport (`T15R`)** | Witnessed $(R_X, R_Y)$ | Universal pair-pres/refl + restricted coverage | **YES** (formal) | No | **NO** (finding $R$ open) | Checkable on finite $(P,P')$ | **NO** (`CM_emp_comp`) | Untested pair violates preservation (`CM_fit`) |
| **8. Cross-Alphabet Simulation (`T16`)** | Finite state relation $R_H$ & $\tau$ | Universal step-simulation + base match (+ cost bound for cost) | **YES** (on $\tau^*(\Sigma^*)$) | No | Checkable on finite $Q$ | Checkable on finite $Q$ | **NO** | Target-only actions or cost blowup (`CM_sim_cost`) |

---

### F. Reusable Constructions

| Construction | Inputs | Warrants | Transformation | Output | Preservation / Transfer | Failure Conditions | Composition | Acquisition |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **C-1. Restricted Relational Morphisms (`Cat_FP`, `Cat_BP`)** | $P, P', R_X, R_Y$ | Pair-pres/refl + restricted coverage on $W(P)$ or $W(P')$ | Transport $W(P) \to W(P')$ or obstruction | Translated answer or obstruction | **`T15R`**: exact formal categories! | Empirical domain mismatch (`CM_emp_comp`) | **PROVED** exact category (formal only!) | Verification on finite models; discovery OPEN |
| **C-2. Minimal-Support Antichain (`M(f_C)`)** | Finite $\mathcal{U}, \Gamma_C$ | Monotone activation demand only | Prune supersets $\Delta_2 \supseteq \Delta_1$ | Unique antichain $\mathcal{M}(f_C)$ | **`T8R3`**: exact activation preservation | Loses provenance/cost/backup routes (`CM_anti_loss`) | Composes under $\lor$ (antichain union+prune) | Executable on finite $\Gamma_C$ |
| **C-3. Moore Product-Refinement Verifier** | Explicit $M_1, M_2$ (or bound $n_1, n_2$) | Determinism + state bound | BFS on $M_1 \times M_2$ (or words $\le n_1+n_2-2$) | Equivalence cert OR shortest witness $\le n_1+n_2-2$ | **`T_fsa`**: universal over all $\Sigma^*$ | Unknown state bound (`CM_fsa_bound`) | Equivalence is transitive | White-box $O(|\Sigma|n_1n_2)$; black-box exp. |
| **C-4. Generator-Homomorphism Lift** | $G, \mathcal{O}, f_1, f_2$ | Generation + homomorphism proofs | Check $f_1|_G = f_2|_G$ | Universal equality $f_1 = f_2$ on $\langle G\rangle_{\mathcal{O}}$ | **`T_gen`**: finite cert $\to$ infinite transfer | Missing coherence (`CM_gen_coh`) or missing op | Homomorphisms compose | Proof-dependent |
| **C-5. Metric-Free Tolerance Bounder** | $E = \{(x_i,y_i)\}$, bound $b(x,x')$ | Global validity of $|h(x)-h(x')| \le b(x,x')$ | Compute $[\max(y_i-b), \min(y_i+b)]$ | Exact prediction interval at $x^*$ | **`T_lip`**: sharp interval + $\delta_2 + L_2\delta_1$ | Regime break exceeding $b$ | Error propagates by $\delta_2 + L_2\delta_1$ | $O(|E|)$ evaluation |
| **C-6. Conflict-Pair Set-Cover Extractor** | Finite $\mathcal{H}, D, X$ | Truth $\in \mathcal{H}$ | Build $\mathcal{P}_D$ & $S(x)$; find cover $Q$ | Uniformly sufficient evidence set $Q$ | **`T_sep`**: exact determination of $D$ | Truth $\notin \mathcal{H}$ (`CM_lang`) | Union of covers covers $D_1 \cup D_2$ | Min cover NP-hard; greedy/checkable |

---

### G. Antibody Ledger

| ID | Invalid Inference | Counterexample | Corrected Inference | Required Premises | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **AB31** | Global answer totality is needed for relational composition | `T15R` (`Cat_FP` / `Cat_BP`) | Coverage restricted to $W(P)$ (or $W(P')$) composes automatically because preservation lands inside the next $W$! | Right/left totality of $R_X$ + pair pres/refl | Math |
| **AB32** | Saturation of $A_i$ is necessary for intersection preservation | `CM_unsat` (`A_1={0}, A_2={0,1}, q(0)=q(1)=\star`) | Saturation characterizes **exact membership reflection**, NOT single/subfamily intersection preservation (`T13R`) | Separate reflection from intersection preservation | Math, Op |
| **AB33** | Action simulation `T16` with $|\tau(a)|=1$ preserves cost/termination/target continuations | `CM_sim_cost` (`c'(a') = 10^6 c(a)`) | Each extra operational property requires its own explicit premise ($c'(\tau(a)) \le K c(a) + B_0$, bisimulation, $\beta$) | Explicit cost/bisimulation/certificate premises | Math, Op |
| **AB34** | Unique determined prediction inside $\mathcal{H}$ $\Rightarrow$ valid transfer to reality | `CM_lang` ($\mathcal{H}_1$ predicts `0`, $\mathcal{H}_2$ predicts `1` on same $E$) | Internal determination holds strictly conditional on $\mathcal{H}$ containing the target behavior | External warrant for $\mathcal{H}$ (`K20`, `K21`) | Math, Op, Emp |
| **AB35** | Finite-state testing up to length $L$ verifies an unknown black-box system | `CM_fsa_bound` (agrees $\le L$, fails at $L+1$) | Finite continuation testing is complete iff an explicit state-count bound $n_1, n_2$ holds (`≤ n_1 + n_2 - 2`, `T_fsa`) | Explicit state bound + determinism | Math, Op |
| **AB36** | Agreement on finite generators $G$ proves universal agreement without homomorphism/coherence proofs | `CM_gen_coh` (`1+1=0` in $\mathbb{Z}/2\mathbb{Z}$ mapped to $1 \in \mathbb{Z}$) | Universal transfer requires **both** finite check on $G$ **and** universal proof of generation + homomorphism coherence (`T_gen`) | Deductive induction + coherence | Math |
| **AB37** | Minimal-support antichain $\mathcal{M}(f_C)$ preserves verification cost, provenance, or bug-backup routes | `CM_anti_loss` (`Δ_1` costs `10^6`/buggy vs `Δ_2` costs `1`) | Antichain pruning is lossless strictly for the monotone activation Boolean predicate $f_C(V)$ (`T8R3`) | Specify exact preservation demand | Math, Op |
| **AB38** | Quantitative transfer requires a full metric space | `T_lip` (non-symmetric, non-triangle bound $b(x,x')$) | A non-negative bound $b(x,x')$ or tolerance entourage suffices; metric axioms are only needed for McShane–Whitney sharpness | Expose exact needed bound axioms | Math, Emp |

---

### H. Generalization-Obstruction Audit

Auditing failure modes across Investigations A–J identifies **ten distinct generalization-failure loci** (explicitly NOT claimed universally exhaustive):
1. *Insufficient evidence* (`|V_E(x^*)| > 1` inside an adequate $\mathcal{H}$ — solvable by querying a separating $x \in S^{-1}(\{h, h'\})$, `T_sep`).
2. *Inadequate hypothesis language* (true behavior $\notin \mathcal{H}$: yields either $\mathcal{H}_E = \emptyset$ or silent false certainty `CM_lang`!).
3. *Incorrect structural restriction* (wrong state bound $N$ in `T_fsa`, broken symmetry in `T_orb`, violated Lipschitz constant $L$ in `T_lip`).
4. *Missing comparison / action translation* (unaligned $\Sigma \to \Sigma'$ in `T16`, `CM_act`).
5. *Missing coverage* (omitted answer $y' \notin v(Y)$ in `CM_img`, or omitted empty-domain check `CM_empty_dom`).
6. *Missing preservation / coherence warrant* (`CM_gen_coh`, unsaturated reflection failure).
7. *Missing transfer warrant* (finite past agreement extrapolated without structural premise, `CM_fit`).
8. *Resource / acquisition limitation* (hitting set NP-hard to find, or black-box $|\Sigma|^{n_1+n_2-1}$ test explosion in `T_fsa`).
9. *Invalid reasoning / proof bug* (invalid inductive step or flawed certificate).
10. *Regime shift / non-stationarity* (additional locus outside static $\mathcal{H}$: the underlying target function or empirical regime itself changes between training and test, as in `CM_emp_comp`!).

---

### I. Cross-Domain Findings (Investigation K — All 6 Cases)

1. **Case 1 — Baking:** Memorizing 1 successful batch (`E = {(1×, 350°F) → good}`) says nothing about a `2×` batch (`T_no_free`). Two candidate models agreeing on `1×` — $h_{\text{linear}}$ (double baking time linearly) vs. $h_{\text{surface/vol}}$ (time scales as $V^{2/3}$) — yield opposite predictions at `2×` (`CM_lang`). Only an explicit structural heat-diffusion invariant (plus empirical oven calibration) separates them.
2. **Case 2 — Chemistry:** Stoichiometric atom conservation ($C, H, O$ counts) is a genuine invariant (`T_orb`) ruling out impossible products (negative obstruction!), yet **does NOT determine reaction yield or pathway** (`isomers` share identical stoichiometry yet yield completely different products under changed temperature/catalyst!). Two models agreeing on all ambient-temp yields diverge at high temperature (`CM_fit`).
3. **Case 3 — Mathematical Proof:** Testing `n = 0..9` on `op_trunc` agrees 100% yet fails at `n = 10` (`CM_fit`). By `T_gen`, a finite induction proof (`base 0` + `universal step ∀n, P(n) → P(n+1)`) establishes infinitely many conclusions **only** because the step is a *universal proof* (not finite testing) combined with Peano generation completeness of $\mathbb{N}$!
4. **Case 4 — Experimental Comparisons:** Differential relation `R_Δ` verified on 10 paired points `(a_i, b_i)` transfers to a new point `(a_{11}, b_{11})` ONLY under an explicit regime-linearity/stationarity warrant; outside the linear sensor regime (saturation threshold!), every prior test succeeds while point 11 fails (`CM_fit`).
5. **Case 5 — Finite Probability Tables (`P_t`):** By `T11c`, outcome relabeling and context relabeling preserve the exact distance $\max(0, \frac{t-1/2}{2})$ **by proof**; parameter variation $t \in (\frac{1}{2}, 1]$ preserves obstruction **by proof** (with smooth exact formula!) while crossing $t = \frac{1}{2}$ destroys obstruction (`P_{1/2} \in \mathcal{J}`); enlarging the model class to no-signalling removes obstruction by explicit model change.
6. **Case 6 — Computational Representation:** Take rewrite rule `c<0><1> ↦ 1` tested on expressions with no overlapping `010` — succeeds on all tested expressions, fails on `010`! By contrast, `T_01mod2`'s 4-state automaton `q(w) = (p, b)` is proved by induction on $\Sigma^*$ (`T_gen` + `T1R2`) to preserve `#_{01}(w) mod 2` across **all infinitely many** binary strings and right continuations without testing them individually!

#### What Genuinely Survives All Six Domains
Only **two domain-neutral structural truths** survived all six domains (explicitly distinguishing formal similarity from empirical grounding):
1. **Universal Asymmetry of Refutation vs. Transfer (`T3` + `T_no_free`):** Across baking, chemistry, math proofs, lab experiments, probability tables, and rewrite systems, a single finite counterexample **validly refutes** an inadequate structural restriction (`H_E = ∅`), whereas **zero** amount of finite positive agreement ever proves transfer to an untested case without an explicit structural premise (`K20`).
2. **Conditional Invariance Pattern $\bigcap_{\omega \in \Omega_r} A_d(\omega)$:** Across all six domains, demand resolution does not require identifying a unique model whenever all surviving alternatives in $\Omega_r$ agree — **strictly conditional** on the external warrant that $\Omega_r$ captures the relevant possibilities for the target domain!

---

### J. Earliest Unresolved Boundary

Auditing the Final Instruction's central question — *"whether the structural warrant can itself be learned from failure without circularly presupposing the structure to be learned"* — exposes the **exact earliest unresolved boundary (`K21`)**:

- In Investigation 006, every positive transfer mechanism (`T_sep`, `T_gen`, `T_fsa`, `T_orb`, `T_lip`, `T15R`, `T16`) was proved to depend strictly on an **external structural restriction $\mathcal{H}$** (or universal structural premise `K20`), and **Theorem `T_no_free` proved at BOTH levels**:
  1. At **Level 1 (Base):** Without restricting $Y^X$, finite observations determine **nothing** about an untested case $x^*$.
  2. At **Level 2 (Meta):** Without restricting $\mathcal{P}(Y^X)$, finite success/failure histories determine **nothing** about which structural restriction $\mathcal{H}$ should be adopted next (`CM_lang`)!
- Yet **negative refutation** (`H_E = ∅`) DOES work non-circularly from finite failures alone!
- Thus the investigation hits a sharp foundational boundary: **we cannot deductively eliminate a prior hierarchy of candidate structural restrictions $\mathfrak{S} = \{\mathcal{H}^{(1)}, \mathcal{H}^{(2)}, \dots\}$ (`K21`), YET we have NOT yet determined what non-arbitrary mathematical properties (such as bounded refutation/mistake guarantees, safe refusal when restrictions clash, detectability of restriction failure, or compression-vs-refutation trade-offs) can still be rigorously proved for an actor navigating a *fallible* hierarchy $\mathfrak{S}$ that is NOT guaranteed in advance to contain the truth!**

---

### K. Next Investigation

**Since finite observations can non-circularly refute a structural restriction ($\mathcal{H}_E = \emptyset$) but can never deductively certify that a surviving restriction holds on untested cases (`T_no_free` at both base and meta levels), what exact mathematical guarantees — such as bounded refutation counts, conditional safety, or detectability of restriction failure — can still be established for an investigation navigating a fallible hierarchy of structural restrictions $\mathfrak{S}$, and what minimal commitment separates a disciplined restriction hierarchy from arbitrary stipulation?**

---

## Response and Prompt 4

# Foundational Investigation 006 — Review and Prompt 007

## 1. Assessment

Gemini has reached a consequential boundary: **the distinction between discovering a structural restriction and establishing its legitimacy.**

The preceding investigations established mathematical mechanisms for:

- Detecting obstruction.
- Eliminating redundant distinctions.
- Preserving obligations through transformations.
- Transporting witnesses.
- Establishing operational equivalence.
- Transferring conclusions through structural arguments.

Investigation 006 establishes that these mechanisms do not independently justify their own applicability.

However, Gemini makes a foundational leap near the end of its response. It moves from the impossibility of unrestricted deductive generalization to the alleged necessity of a hierarchy of candidate structural restrictions.

**That necessity has not been proved.**

Before constructing a hierarchy, we should investigate whether an actor can generate, revise, compare and eliminate restrictions without presupposing a completed collection of them.

Otherwise, we risk building an infinite hierarchy of unexplained commitments.

---

# 2. Mathematical review

| Result | Subject | Verdict |
|---|---|---|
| T11c | Exact isotropic probability obstruction | **ACCEPTED** |
| T8R3 | Unique minimal-support antichain | **ACCEPTED** |
| T12R | Empty-domain-safe preservation | **ACCEPTED** |
| T13R | Quotient intersection preservation | **ACCEPTED** |
| T15R | Restricted relational categories | **ACCEPTED** |
| T_01mod2 | Four-state operational quotient | **ACCEPTED** |
| T_no_free | Unrestricted finite-agreement impossibility | **ACCEPTED — SCOPED** |
| T_sep | Evidence acquisition as set cover | **ACCEPTED** |
| T_gen | Generator-based structural transfer | **ACCEPTED** |
| T_fsa | Finite-state distinguishing bound | **ACCEPTED — SCOPED** |
| T_orb | Group-free invariant transfer | **ACCEPTED WITH CORRECTION** |
| T_lip | Quantitative transfer | **CORRECTION REQUIRED** |
| K20 | Necessity of structural restrictions | **OVERSTATED** |
| K21 | Necessity of a restriction hierarchy | **NOT PROVED** |
| Universal refutation-transfer asymmetry | Foundational interpretation | **CONDITIONAL, NOT UNIVERSAL** |

---

## 2.1 T_no_free — What the impossibility theorem actually establishes

Gemini's construction is correct.

Given:

\[
\mathcal H=Y^X
\]

and consistent observations \(E\) omitting \(x^*\), every possible value at \(x^*\) remains compatible with those observations:

\[
V_E(x^*)=Y.
\]

Its meta-level construction using two singleton hypothesis classes is also valid. 

However, the interpretation is too strong.

The theorem establishes:

> Finite observations do not uniquely determine an unobserved value when every extension remains admissible.

It does not establish:

> No positive conclusion concerning an unobserved case can be derived.

### Counterexample

Let:

\[
X=\{a,b\},\qquad Y=\{0,1\},
\]

and:

\[
E=\{(a,0)\}.
\]

The value of \(h(b)\) is undetermined.

Nevertheless:

\[
h(b)\in\{0,1\}
\]

is determined.

Furthermore:

\[
h(a)=h(b)\lor h(a)\neq h(b)
\]

holds classically for every compatible hypothesis.

These are positive conclusions concerning the unobserved case, although they do not resolve its value.

### Required distinction

| Claim | Status |
|---|---|
| Unrestricted observations cannot determine the missing value | **PROVED** |
| No nontrivial restriction on that value follows beyond the supplied codomain | **PROVED** |
| No positive statement concerning the unobserved case follows | **FALSE** |
| All generalization requires a hypothesis hierarchy | **NOT PROVED** |

K20 must therefore be expressed relative to the particular demand being transferred.

---

## 2.2 Negative refutation is not assumption-free

Gemini repeatedly describes negative refutation as non-circularly available from finite failures alone.

This is the most important epistemic correction.

Suppose:

\[
\mathcal H_E=\varnothing.
\]

What follows?

Precisely:

\[
\neg\exists h\in\mathcal H:
\forall(x,y)\in E,\ h(x)=y.
\]

This establishes incompatibility between the supplied hypothesis family and the supplied observations.

It does not independently establish which component should be rejected.

### Minimal countermodel

Let:

\[
X=\{a\},\qquad Y=\{0,1\},
\]

\[
\mathcal H=\{h_0\},\qquad h_0(a)=0,
\]

and:

\[
E=\{(a,1)\}.
\]

Then:

\[
\mathcal H_E=\varnothing.
\]

Consider three interpretations:

| Interpretation | Hypothesis | Observation | Association |
|---|---|---|---|
| \(M_1\) | Incorrect | Correct | Correct |
| \(M_2\) | Correct | Incorrect | Correct |
| \(M_3\) | Correct | Correct for another case | Incorrect |

The same formal contradiction is compatible with all three diagnoses.

Consequently:

\[
\boxed{
\mathcal H_E=\varnothing
\not\Rightarrow
\text{The hypothesis restriction is empirically false}.
}
\]

The negative certificate is exact **inside the supplied investigative model**.

Its empirical interpretation requires additional warrants.

This returns us directly to Investigation 004:

\[
\text{Obstruction detection}
\neq
\text{Obstruction diagnosis}.
\]

Gemini's claimed universal asymmetry between refutation and positive transfer must be weakened accordingly.

---

## 2.3 T_sep — Evidence acquisition

Gemini correctly establishes that uniform demand determination over a finite hypothesis family is equivalent to covering all demand-conflicting hypothesis pairs. 

Define:

\[
\mathcal P_D=
\{\{h,h'\}:h\not\equiv_Dh'\}.
\]

For each available query \(x\), define:

\[
S(x)=
\{\{h,h'\}\in\mathcal P_D:h(x)\neq h'(x)\}.
\]

Then:

\[
Q\text{ determines }D
\iff
\bigcup_{x\in Q}S(x)=\mathcal P_D.
\]

**Accepted.**

The adaptive counterexample is also valid:

| Hypothesis | \(x_0\) | \(x_1\) | \(x_2\) |
|---|---:|---:|---:|
| \(h_1\) | 0 | 0 | 0 |
| \(h_2\) | 0 | 1 | 0 |
| \(h_3\) | 1 | 0 | 0 |
| \(h_4\) | 1 | 0 | 1 |

Every nonadaptive identifying query set requires all three queries.

An adaptive procedure requires at most two.

### New result — Demand-relative impossibility of acquisition

Let \(Q_{\mathrm{available}}\subseteq X\) be the complete supplied collection of available queries.

Then:

\[
\boxed{
\bigcup_{x\in Q_{\mathrm{available}}}S(x)
\neq\mathcal P_D
}
\]

is an exact certificate that no procedure using only those deterministic queries can guarantee resolution of \(D\).

Adaptivity cannot repair this obstruction.

**Proof.** An uncovered pair \(h,h'\) disagrees on the protected demand but agrees on every available query. Every adaptive procedure therefore receives identical answers under both hypotheses and follows the same decision path. It cannot guarantee distinct correct outputs.

This distinguishes:

- Insufficient evidence already acquired.
- Insufficient available evidence.
- Excessive acquisition cost.
- Inadequate hypothesis language.

These are mathematically different failures.

---

## 2.4 T_fsa — Finite-state verification

The distinguishing bound

\[
|w|\leq n_1+n_2-2
\]

is correct for the supplied deterministic finite-state machines. The disjoint-union refinement argument is valid, and Gemini supplies a sharp example when one machine has one state. 

However, two qualifications are required.

### Correction A — Black-box testing requires an observation protocol

Enumerating words up to length \(L\) requires the ability to evaluate each word from the initial state.

This requires reset, independent instances or another equivalent capability.

A single irreversible execution does not automatically provide that access.

The exact number of words is:

\[
N(k,L)=\sum_{j=0}^{L}k^j.
\]

Thus:

\[
N(k,L)=
\begin{cases}
1,&k=0,\\
L+1,&k=1,\\
\dfrac{k^{L+1}-1}{k-1},&k\geq2.
\end{cases}
\]

The number of probes is not the same as the total number of executed transitions.

### Correction B — State bounds are sufficient, not universally necessary

AB35 claims finite continuation testing is complete if and only if an explicit state-count bound holds. 

That is false.

Consider the supplied hypothesis family:

\[
\mathcal H=\{h_0,h_1\},
\]

where:

\[
h_0(w)=0,
\]

and:

\[
h_1(w)=[w\text{ encodes a prime number}].
\]

One suitable query distinguishes these two hypotheses.

No finite-state bound on both behaviors is required.

A state bound is one sufficient structural mechanism for finite determination, not the unique mechanism.

---

## 2.5 T_orb — Invariance without group structure

Gemini correctly removes group axioms.

A function invariant along the edges of a supplied relation is constant along finite undirected paths. 

The definition should use **reflexive symmetric transitive closure**, not merely symmetric transitive closure, if isolated vertices and zero-length paths are included.

More importantly, this result admits a useful strengthening.

Let:

\[
R\subseteq X\times X
\]

be any relation.

Define:

\[
x\sim_R y
\]

when a finite undirected \(R\)-path connects \(x\) and \(y\), allowing zero-length paths.

Then:

\[
\boxed{
d\text{ is constant on }R
\iff
d\text{ factors through }X/{\sim_R}.
}
\]

**PROVED.**

If \(d\) agrees across every edge, path induction establishes agreement throughout each component. Hence:

\[
\bar d([x])=d(x)
\]

is well-defined.

Conversely, any function factoring through the quotient agrees across every generating edge.

This gives us a general mechanism:

\[
\text{Local equality warrants}
\longrightarrow
\text{Generated equivalence}
\longrightarrow
\text{Demand-preserving quotient}.
\]

No group, metric, order or persistent target identity is required beyond the supplied mathematical representation.

---

# 3. A stronger quantitative result than T_lip

Gemini establishes valid upper and lower bounds using an arbitrary nonnegative bound function:

\[
|h(x)-h(y)|\leq b(x,y).
\]

However, it subsequently describes the resulting interval as exact even without metric assumptions. 

That is not generally true.

## 3.1 Counterexample

Let:

\[
X=\{a,b,c\},
\]

and suppose:

\[
h(a)=0.
\]

Supply symmetric bounds:

\[
b(a,b)=1,
\]

\[
b(b,c)=1,
\]

\[
b(a,c)=10.
\]

The direct observation bound gives:

\[
h(c)\in[-10,10].
\]

But the other supplied constraints imply:

\[
|h(c)-h(a)|
\leq
|h(c)-h(b)|+|h(b)-h(a)|
\leq2.
\]

Therefore:

\[
h(c)\in[-2,2].
\]

The direct interval is sound but not exact.

## 3.2 Deriving the missing structure

For finite \(X\), define:

\[
s(x,y)=\min\{b(x,y),b(y,x)\}.
\]

Define:

\[
d_b(x,y)
=
\min_{\pi:x\leadsto y}
\sum_{e\in\pi}s(e),
\]

where the minimum is over finite paths from \(x\) to \(y\), including the zero-length path when \(x=y\).

Then \(d_b\) is a pseudometric.

### Theorem — Constraint closure

\[
\boxed{
|h(x)-h(y)|\leq b(x,y)\quad\forall x,y
}
\]

if and only if

\[
\boxed{
|h(x)-h(y)|\leq d_b(x,y)\quad\forall x,y.
}
\]

**Proof.**

If the original constraints hold, every path gives:

\[
|h(x)-h(y)|
\leq
\sum_{e\in\pi}s(e).
\]

Taking the minimum over paths establishes the pseudometric bound.

Conversely:

\[
d_b(x,y)\leq s(x,y)\leq b(x,y).
\]

Thus the pseudometric bound implies the original constraints.

### Consequence

The pseudometric is not an additional independent restriction on the admissible functions.

It is a closure of the supplied comparison constraints.

For nonempty consistent observations \(E\), the exact attainable prediction interval is:

\[
\boxed{
\left[
\max_i\bigl(y_i-d_b(x^*,x_i)\bigr),
\min_i\bigl(y_i+d_b(x^*,x_i)\bigr)
\right].
}
\]

The endpoint functions are:

\[
h_-(x)=
\max_i\bigl(y_i-d_b(x,x_i)\bigr),
\]

\[
h_+(x)=
\min_i\bigl(y_i+d_b(x,x_i)\bigr).
\]

Both satisfy the supplied constraints and interpolate the observations. Convex combinations attain every intermediate value.

**PROVED for the stated finite, real-valued model.**

## 3.3 Why this matters

This is one of the first results in the sequence where we can explicitly derive additional mathematical structure from supplied local constraints without changing the admissible behaviors.

We begin with:

\[
\text{Local quantitative comparisons}.
\]

We derive:

\[
\text{Path-composed comparisons}.
\]

We obtain:

\[
\text{Pseudometric closure}.
\]

We then identify redundant constraints and exact consequences.

This is relevant to the operational comparison programme: mathematical structure can emerge as the closure of witnessed or supplied relations rather than being introduced as an unexplained primitive.

It does **not** yet derive physical geometry or spacetime.

---

# 4. The major foundational correction — K21

Gemini concludes that a prior hierarchy of candidate restrictions cannot be deductively eliminated. Pasted text(20261228-190814).txt

Its theorem does not establish this.

It establishes that unrestricted finite evidence cannot select a uniquely warranted extrapolation.

There are at least four materially different ways to proceed:

| Mechanism | Description |
|---|---|
| Selection | Choose among supplied restrictions |
| Generation | Construct a new restriction from available operations |
| Revision | Modify a restriction after detecting incompatibility |
| Closure | Derive consequences of existing restrictions without adding independent assumptions |

The fourth mechanism is particularly important.

The pseudometric closure above does not select a new hypothesis from a supplied hierarchy. It derives an equivalent constraint representation.

We must distinguish:

\[
\boxed{
\text{Introducing a new restriction}
\neq
\text{Making an existing restriction's consequences explicit}.
}
\]

This is potentially the bridge between the two rules of the broader programme:

1. Remove obstruction.
2. Otherwise, build structure.

Building structure need not mean imposing additional independent assumptions. It can mean exposing consequences already implicit in the available comparisons.

That distinction is worth investigating before accepting K21.

---

# 5. Mathematical seed for Investigation 007

## 5.1 Semantic closure

Let \(\mathcal H\) be a supplied collection of admissible interpretations and \(\mathcal C\) a supplied language of constraints.

For \(S\subseteq\mathcal C\), define:

\[
\operatorname{Mod}(S)
=
\{h\in\mathcal H:\forall c\in S,\ h\models c\}.
\]

Define:

\[
\operatorname{Cl}(S)
=
\{c\in\mathcal C:
\forall h\in\operatorname{Mod}(S),\ h\models c\}.
\]

Then:

\[
S\subseteq\operatorname{Cl}(S),
\]

\[
S\subseteq T
\Rightarrow
\operatorname{Cl}(S)\subseteq\operatorname{Cl}(T),
\]

and:

\[
\operatorname{Cl}(\operatorname{Cl}(S))
=
\operatorname{Cl}(S).
\]

Furthermore:

\[
\boxed{
\operatorname{Mod}(\operatorname{Cl}(S))
=
\operatorname{Mod}(S).
}
\]

**PROVED.**

Closure exposes additional constraints without eliminating any previously admissible interpretation.

This gives a precise distinction between:

| Operation | Effect on admissible interpretations |
|---|---|
| Consequence closure | Preserves them |
| New independent restriction | May eliminate them |
| Retraction | May introduce additional ones |
| Equivalent reformulation | Preserves them under translation |
| Inadequate compression | May introduce false equivalences |
| Language extension | Requires a separate comparison |

The foundational question becomes whether an investigation can distinguish these operations using only its available records and warrants.

## 5.2 A bounded mistake theorem without guaranteed truth containment

Let:

\[
\mathcal H=\{h_1,\ldots,h_N\}
\]

be a finite supplied hypothesis family.

Maintain the compatible version space:

\[
V_t=
\{h\in\mathcal H:
h\text{ agrees with all observations through }t\}.
\]

Predict using any member of \(V_t\), provided it is nonempty.

Whenever the prediction is contradicted, at least the selected hypothesis is eliminated.

Therefore:

\[
\boxed{
\text{Number of mistakes before exhaustion}\leq N.
}
\]

If some hypothesis remains compatible forever, the stronger bound is:

\[
\boxed{
\text{Number of mistakes}\leq N-1.
}
\]

The first theorem does not require truth containment.

It guarantees bounded failure of the supplied investigation, not successful learning.

This is an important distinction for a system capable of warranted refusal.

---

# 6. Updated cumulative ledger

| ID | Result | Status |
|---|---|---|
| F068 | Empty-domain-safe uniform-answer transport | **PROVED** |
| F069 | Restricted relational preservation categories | **PROVED** |
| F070 | Unique minimal-support antichain | **PROVED — SCOPED** |
| F071 | Unrestricted finite observations do not determine an unobserved value | **PROVED** |
| F072 | Meta-level hypothesis selection is underdetermined | **PROVED — SCOPED** |
| F073 | Negative incompatibility does not independently diagnose the faulty commitment | **PROVED** |
| F074 | Uniform evidence determination reduces to conflict-pair coverage | **PROVED** |
| F075 | Uncovered conflict pairs obstruct every available adaptive query procedure | **PROVED** |
| F076 | Adaptive acquisition can strictly outperform nonadaptive acquisition | **PROVED** |
| F077 | Generator agreement transfers through warranted operation preservation | **PROVED** |
| F078 | Finite-state distinguishing bound \(n_1+n_2-2\) | **PROVED** |
| F079 | Invariance along relations induces factorization through connected components | **PROVED** |
| F080 | Arbitrary quantitative comparison bounds admit pseudometric closure | **PROVED — SCOPED** |
| F081 | Pseudometric closure preserves the admissible real-valued functions | **PROVED** |
| F082 | Exact prediction intervals follow from closed quantitative constraints | **PROVED — SCOPED** |
| F083 | Semantic closure preserves admissible interpretations | **PROVED** |
| F084 | Finite elimination guarantees bounded mistakes before exhaustion without truth containment | **PROVED** |
| F085 | A prior hierarchy of structural restrictions is necessary | **NOT PROVED** |
| F086 | Structure generation can be distinguished from independent restriction introduction | **PROVED — MODEL RELATIVE** |
| F087 | Learning through endogenous structure generation and warranted revision | **OPEN** |

---

# 7. Prompt 007

# FOUNDATIONAL INVESTIGATION 007

## Structural closure, fallible restrictions, endogenous structure generation, and warranted revision

### SYSTEM INSTRUCTIONS

You are an independent mathematical interlocutor participating in a sustained foundational investigation into mathematics, representation, computation, and knowledge.

Your responsibility is to discover exact mathematical structure, eliminate unnecessary commitments, and expose unjustified conclusions.

Do not defend previous results merely because they belong to the developing investigation.

Do not assume a unique foundation exists.

Do not assume that every phenomenon shares a common ontology.

Do not assume that learning requires a completed hypothesis universe.

Do not assume that an actor must select from a pre-existing hierarchy of structural restrictions.

Do not assume that every newly constructed mathematical structure introduces an independent assumption.

Distinguish structures supplied by the investigative language from structures established within the investigated phenomenon.

Use the evidentiary classifications:

- SUPPLIED
- ASSUMED
- DEFINED
- DERIVED
- PROVED
- CHECKED
- CONJECTURED
- OPEN
- WITHDRAWN

Every theorem must expose its premises.

Every impossibility result must identify its scope.

Every minimality result must identify its comparison relation.

Every complexity result must identify its computational model.

Every learning guarantee must identify its observation protocol, available operations, evaluation demand, and failure conditions.

Distinguish:

- Obstruction detection from obstruction diagnosis.
- Constraint incompatibility from empirical falsification.
- Structure discovery from structure stipulation.
- Consequence closure from independent restriction introduction.
- Hypothesis selection from hypothesis generation.
- Hypothesis revision from hypothesis replacement.
- Elimination of alternatives from discovery of new alternatives.
- Mathematical closure from empirical completeness.
- Bounded failure from successful learning.
- Warranted refusal from inability to proceed.
- Internal consistency from external adequacy.
- Representational growth from informational growth.
- Mathematical structure from physical ontology.

Do not introduce a privileged observer, global certifier, completed hypothesis universe, persistent target identity, common underlying carrier, universal probability distribution, or well-founded learning hierarchy without explicitly accounting for that commitment.

Do not produce a literature survey.

Do not produce an implementation architecture.

Prefer exact finite constructions, complete proofs, and explicit countermodels.

Do not manufacture closure.

---

# PART I — REQUIRED CORRECTIONS TO INVESTIGATION 006

## Correction 1 — Scope of unrestricted finite-agreement impossibility

Your T_no_free theorem correctly establishes:

\[
V_E(x^*)=Y
\]

when every function in \(Y^X\) is admissible and the consistent observations omit \(x^*\).

It does not establish that no positive statement concerning \(x^*\) can be derived.

Distinguish:

1. Determining an unobserved value.
2. Restricting its possible values.
3. Establishing a property shared by all possible values.
4. Establishing a relational or disjunctive statement.
5. Establishing a protected demand without determining the underlying value.

Repair K20 accordingly.

Do not promote a demand-specific impossibility theorem into a universal impossibility of positive knowledge.

## Correction 2 — Negative refutation is conditional

Consider:

\[
X=\{a\},\quad Y=\{0,1\},
\]

\[
\mathcal H=\{h_0\},\quad h_0(a)=0,
\]

\[
E=\{(a,1)\}.
\]

Then:

\[
\mathcal H_E=\varnothing.
\]

However, the same incompatibility can arise from:

- An incorrect hypothesis restriction.
- An incorrect observation.
- An incorrect association between the observation and the investigated case.
- An incorrect comparison rule.
- A changed investigative regime.

Prove the exact incompatibility conclusion.

Construct explicit finite models demonstrating diagnostic nonidentifiability.

Repair every claim that negative empirical refutation is available from finite failures alone without additional warrants.

Distinguish deductive incompatibility from warranted empirical rejection.

## Correction 3 — Available-query obstruction

Let:

\[
\mathcal P_D=
\{\{h,h'\}:h\not\equiv_Dh'\}
\]

and:

\[
S(x)=
\{\{h,h'\}\in\mathcal P_D:h(x)\neq h'(x)\}.
\]

Let \(Q_{\mathrm{available}}\) be the supplied collection of available deterministic queries.

Prove or refute:

\[
\bigcup_{x\in Q_{\mathrm{available}}}S(x)
\neq\mathcal P_D
\]

implies that no adaptive procedure restricted to those queries can guarantee resolution of \(D\).

Distinguish:

- Acquired evidence.
- Available evidence.
- Accessible evidence.
- Affordable evidence.
- Evidence whose acquisition changes the investigated state.

Investigate which conclusions survive when observations are noisy or state-changing.

Do not silently retain the deterministic static-query model.

## Correction 4 — Finite-state observation protocol

Your finite-state distinguishing bound is valid for the supplied deterministic systems.

However, finite black-box verification requires an explicit protocol for evaluating multiple words from the initial state.

Distinguish:

- Resettable systems.
- Independent instances.
- A single irreversible execution.
- Known transition tables.
- Unknown transition tables.
- Partial observation.

Repair the complexity statements using:

\[
N(k,L)=\sum_{j=0}^{L}k^j.
\]

Separate query count from executed transition count.

Withdraw the claim that a state-count bound is necessary for every form of finite behavioral determination.

Construct a finitely distinguishable hypothesis family containing behavior not representable by a finite-state machine.

## Correction 5 — Group-free invariance and generated equivalence

For a supplied relation:

\[
R\subseteq X\times X,
\]

let \(\sim_R\) be its reflexive symmetric transitive closure.

Investigate:

\[
\forall(x,y)\in R,\ d(x)=d(y)
\]

if and only if \(d\) factors through:

\[
X/{\sim_R}.
\]

Prove or refute this statement.

Identify which structure is supplied and which is generated.

Determine whether the quotient introduces any independent restriction on \(d\).

Distinguish generating equality warrants from discovering whether those warrants are empirically legitimate.

## Correction 6 — Exact quantitative constraint closure

Let \(X\) be finite and let:

\[
b:X\times X\to\mathbb R_{\geq0}
\]

be an arbitrary supplied bound function.

Consider real-valued functions satisfying:

\[
|h(x)-h(y)|\leq b(x,y).
\]

Define:

\[
s(x,y)=\min\{b(x,y),b(y,x)\},
\]

and:

\[
d_b(x,y)=
\min_{\pi:x\leadsto y}\sum_{e\in\pi}s(e),
\]

including zero-length paths.

Prove or refute:

1. \(d_b\) is a pseudometric.
2. The original bound constraints and the \(d_b\)-Lipschitz constraints determine exactly the same admissible functions.
3. \(d_b\) is the greatest pseudometric pointwise bounded above by \(b\).
4. For nonempty consistent observations, the exact attainable interval at \(x^*\) is:

\[
\left[
\max_i(y_i-d_b(x^*,x_i)),
\min_i(y_i+d_b(x^*,x_i))
\right].
\]

5. Every intermediate value in this interval is attainable.

Supply complete proofs.

Investigate zero-distance classes.

Determine which distinctions can be removed by quotienting them.

Construct a counterexample showing that direct bounds without closure need not give exact prediction intervals.

Do not claim that physical geometry has been derived.

## Correction 7 — K21 has not been established

Your previous conclusion claims that a prior hierarchy of structural restrictions cannot be deductively eliminated.

T_no_free does not establish this necessity.

It establishes underdetermination of certain extrapolations under unrestricted alternatives.

Distinguish:

- Selecting a restriction from a supplied collection.
- Generating a restriction using available operations.
- Revising a restriction after incompatibility.
- Deriving consequences of existing restrictions.
- Introducing an independent new restriction.
- Extending the constraint language.

Investigate whether a completed restriction hierarchy is necessary for any of these operations.

Do not introduce a meta-hierarchy merely to relocate the unresolved commitment.

---

# PART II — CENTRAL FOUNDATIONAL QUESTION

**What mathematical structure can an investigation legitimately generate from its existing distinctions, constraints, and witnessed failures without introducing new independent assumptions, and what additional warrants are required when genuine restriction, revision, or language extension becomes necessary?**

The objective is to distinguish endogenous structure generation from arbitrary stipulation.

Do not assume that all legitimate investigative progress consists of eliminating hypotheses.

Do not assume that all progress consists of accumulating information.

Do not assume that every obstruction can be resolved.

Do not assume that structure generation always terminates.

Investigate the exact boundary between deriving structure and imposing structure.

---

# PART III — REQUIRED INVESTIGATIONS

## Investigation A — Semantic closure

Let \(\mathcal H\) be a supplied collection of admissible interpretations and \(\mathcal C\) a supplied constraint language.

For \(S\subseteq\mathcal C\), define:

\[
\operatorname{Mod}(S)
=
\{h\in\mathcal H:\forall c\in S,\ h\models c\}.
\]

Define:

\[
\operatorname{Cl}(S)
=
\{c\in\mathcal C:
\forall h\in\operatorname{Mod}(S),\ h\models c\}.
\]

Prove or refute:

1. Extensivity:

\[
S\subseteq\operatorname{Cl}(S).
\]

2. Monotonicity:

\[
S\subseteq T
\Rightarrow
\operatorname{Cl}(S)\subseteq\operatorname{Cl}(T).
\]

3. Idempotence:

\[
\operatorname{Cl}(\operatorname{Cl}(S))
=
\operatorname{Cl}(S).
\]

4. Model preservation:

\[
\operatorname{Mod}(\operatorname{Cl}(S))
=
\operatorname{Mod}(S).
\]

5. Equality of closures characterizes equality of admissible interpretation sets.

6. Adding a constraint already in the closure does not eliminate any admissible interpretation.

Investigate empty model sets explicitly.

Distinguish closure under inconsistency from meaningful investigative success.

Identify every supplied commitment.

---

## Investigation B — Structure generation without informational restriction

Investigate the following candidate distinction:

A transformation generates structure conservatively when it makes previously implicit consequences explicit without changing the admissible interpretations.

A transformation introduces an independent restriction when it eliminates previously admissible interpretations.

Construct exact examples involving:

1. Transitive closure of relations.
2. Equivalence closure.
3. Quantitative path closure.
4. Closure under algebraic operations.
5. Logical consequence.
6. Operational congruence.
7. Constraint propagation.
8. Introduction of a genuinely independent constraint.

For every example determine:

- What was supplied.
- What was generated.
- Whether the admissible interpretations changed.
- Whether computational access improved.
- Whether verification became cheaper.
- Whether representation size increased.
- Whether information increased.

Construct examples where a larger representation contains no additional semantic information.

Construct examples where a smaller representation provides better operational access.

Do not identify semantic information with storage size.

---

## Investigation C — Generated structure and leastness

Investigate the relation between:

- A supplied collection of generating constraints.
- Its closure.
- A generating basis.
- An irredundant generating basis.
- A minimum-cardinality basis.
- A least basis.
- A minimum-cost basis.

For a closure operator \(\operatorname{Cl}\), define:

\[
S\equiv_{\operatorname{Cl}}T
\iff
\operatorname{Cl}(S)=\operatorname{Cl}(T).
\]

Investigate whether this relation induces a quotient of constraint presentations.

Prove the relevant algebraic laws.

Determine when:

\[
\operatorname{Cl}(S\cup T)
\]

is recoverable from the separate closures.

Construct finite examples with:

1. Multiple incomparable irredundant bases.
2. No least basis.
3. Different minimum-cost and minimum-cardinality bases.
4. A unique closure but nonunique generators.
5. A compact generator set with expensive consequence discovery.

Distinguish uniqueness of generated structure from uniqueness of its presentation.

---

## Investigation D — Local closure and global obstruction

Let local constraint collections be:

\[
S_1,\ldots,S_n.
\]

Suppose each has a nonempty model set:

\[
\operatorname{Mod}(S_i)\neq\varnothing.
\]

Investigate when:

\[
\operatorname{Mod}\left(\bigcup_iS_i\right)
\]

is empty.

Determine the relation between:

\[
\operatorname{Cl}\left(\bigcup_iS_i\right)
\]

and:

\[
\bigcup_i\operatorname{Cl}(S_i).
\]

Construct examples where:

- Every local closure is consistent.
- Every pair of local closures is jointly consistent.
- The complete collection is inconsistent.
- A global consequence is absent from every local closure.
- Additional comparison constraints expose a previously hidden obstruction.
- A quotient conceals the obstruction.

Investigate whether iterative local consequence propagation is complete for global consequence discovery.

Construct counterexamples when it is not.

Identify structural assumptions under which completeness does hold.

---

## Investigation E — Fallible restrictions and bounded mistakes

Let:

\[
\mathcal H=\{h_1,\ldots,h_N\}
\]

be a finite supplied hypothesis family.

Maintain:

\[
V_t=
\{h\in\mathcal H:
h\text{ agrees with observations through }t\}.
\]

At each step, predict using any selected member of \(V_t\), provided it is nonempty.

Investigate:

1. At most \(N\) prediction mistakes can occur before exhaustion.
2. If a hypothesis remains compatible forever, at most \(N-1\) mistakes occur.
3. A majority prediction rule yields a logarithmic mistake bound under appropriate binary-output assumptions.
4. Exhaustion can be detected without knowing which hypothesis is correct.
5. None of these guarantees establishes external hypothesis adequacy.

Supply exact proofs and premises.

Construct examples where:

- Every hypothesis is wrong.
- The actor exhausts its family.
- An incorrect hypothesis remains compatible indefinitely.
- A correct protected prediction is made despite incorrect hypotheses.
- No mistake occurs although the hypothesis family is inadequate.
- Retraction is preferable to introducing a new unsupported restriction.

Distinguish bounded mistakes from eventual correctness.

---

## Investigation F — Open-ended hypothesis generation

Replace the completed finite hypothesis family with a sequence of generated candidates:

\[
h_0,h_1,h_2,\ldots
\]

or a partial candidate-generation operation:

\[
G:S\longrightarrow S'.
\]

Do not assume the full candidate collection is available to the actor.

Investigate which guarantees survive when new hypotheses can be introduced.

Construct examples where:

1. Every failed candidate is replaced by a new failed candidate.
2. A correct candidate is eventually generated.
3. A correct candidate exists but is never generated.
4. A candidate is compatible with all past observations but fails on the next observation.
5. New hypotheses restore consistency without improving predictive warrant.
6. Candidate generation improves a protected demand without identifying a unique model.

Determine whether bounded mistake guarantees require:

- A finite candidate bound.
- A well-founded rank.
- A finite mistake budget.
- A structural complexity measure.
- A restriction on candidate generation.
- Some other explicit commitment.

Do not assume that a hierarchy is necessary merely because one can represent the generated sequence as a hierarchy retrospectively.

---

## Investigation G — Revision versus consequence discovery

Let an investigative state contain:

- Active constraints.
- Retained observations.
- Available derivations.
- Comparison warrants.
- Protected demands.

Define separate operations for:

1. Adding a derived consequence.
2. Adding an independent restriction.
3. Retracting a constraint.
4. Revising an observation.
5. Revising an association.
6. Changing a comparison language.
7. Extending the available operations.
8. Changing the protected demand.

For each operation determine its effect on:

- Admissible interpretations.
- Positive conclusions.
- Negative certificates.
- Unresolved demands.
- Previously acquired warrants.
- Operational accessibility.

Construct examples where the same final answer arises through different investigative operations.

Determine whether those operations are interchangeable for future demands.

Do not collapse every transformation into a generic state update.

---

## Investigation H — Quantitative closure as a derived structure

Extend Correction 6.

Investigate:

- Directed difference constraints.
- Symmetric absolute-difference constraints.
- Shortest-path closure.
- Negative-cycle obstruction where applicable.
- Zero-distance identification.
- Redundant quantitative comparisons.
- Exact prediction intervals.
- Acquisition of additional comparison edges.

Distinguish the directed difference-constraint model from the nonnegative symmetric-bound model.

Do not introduce negative-cycle obstructions into a model where all relevant edge weights are nonnegative.

Construct finite examples in which:

1. An additional comparison edge improves the closed bound.
2. An additional edge is redundant.
3. A new comparison creates inconsistency with an observation.
4. Several distinct comparison presentations induce the same closed pseudometric.
5. A zero-distance quotient preserves all admissible real-valued functions.
6. A newly introduced demand distinguishes points previously identified by the quotient.

Investigate whether the pseudometric closure is uniquely determined by the admissible function family.

Prove or refute:

\[
d_b(x,y)
=
\sup_{h\in\mathcal H_b}|h(x)-h(y)|,
\]

where \(\mathcal H_b\) is the family of all real-valued functions satisfying the supplied bounds.

Identify what additional premises are required when observations restrict \(\mathcal H_b\).

Do not assume an ambient physical metric.

---

## Investigation I — Warranted generation of new distinctions

Suppose the current representation identifies two alternatives:

\[
x\sim x'.
\]

A new protected demand distinguishes them.

Investigate the exact conditions under which the representation must be refined.

Distinguish:

- A newly witnessed distinction.
- A distinction derived from existing constraints.
- A distinction required by a newly introduced demand.
- A distinction introduced by changing the language.
- A distinction introduced without evidentiary warrant.

Construct examples where:

1. Refinement is necessary.
2. Refinement is sufficient but unnecessary.
3. Refinement does not resolve the obstruction.
4. Refinement introduces computational cost without improving the protected demand.
5. Refinement restores operational adequacy.
6. A derived structure makes refinement unnecessary.

Investigate whether there is a canonical least refinement preserving a supplied collection of single-valued demands.

Contrast this with set-valued acceptability demands, where least adequate representations need not exist.

Do not conflate those two settings.

---

## Investigation J — Local warrants without a completed global authority

Consider independently produced finite records and comparison warrants.

Do not assume a completed global model.

Investigate whether an actor can legitimately:

- Retain a local warrant.
- Compose compatible warrants.
- Detect incompatibility.
- Derive a consequence.
- Suspend a conclusion.
- Request additional evidence.
- Generate a new comparison.
- Refuse an unsupported transfer.

Construct a finite model in which each warrant has an explicit applicability domain.

Determine when two warrant compositions are legitimate.

Distinguish:

- Formal composition.
- Compatibility of applicability domains.
- Empirical validity.
- Joint satisfiability.
- Agreement between actors.
- Availability of a shared certifier.

Investigate whether the absence of global authority prevents local consequence closure.

Identify which conclusions require no global authority and which require additional comparison warrants.

Do not assume that agreement establishes truth.

---

## Investigation K — Cross-domain tests

Test only mathematical constructions that survived the preceding investigations.

### Case 1 — Baking

Construct an abstract recipe constraint system.

Distinguish:

- Ingredient ratio constraints.
- Consequences of those constraints.
- Independent temperature assumptions.
- Empirical calibration.
- Recipe substitution.
- Incompatibility with observed results.

Construct an example where a new recipe representation exposes an existing constraint without adding new culinary information.

Construct another where a proposed adaptation introduces an independent empirical assumption.

### Case 2 — Chemistry

Construct an abstract finite reaction constraint system.

Distinguish:

- Conservation constraints.
- Derived conservation consequences.
- Additional reaction restrictions.
- Observed outcomes.
- Model revision.

Show explicitly why conservation closure does not determine all reaction behavior.

Do not infer physical reaction mechanisms from abstract constraints.

### Case 3 — Oncology

Construct a purely abstract model of heterogeneous observations, candidate explanatory restrictions, and protected investigative demands.

Distinguish:

- Consistency with observed records.
- Structural constraints.
- Candidate model adequacy.
- Unobserved-case uncertainty.
- Regime change.
- Additional evidence requirements.

Construct examples where two candidate models agree on existing records but disagree on an unobserved case.

Do not provide clinical recommendations or infer medical mechanisms from the abstract model.

### Case 4 — Mathematical proof

Distinguish:

- Adding an axiom.
- Deriving a theorem.
- Introducing a definition.
- Conservative extension.
- Replacing a presentation.
- Discovering an independent proposition.

Construct examples where mathematical structure increases while the original admissible models remain unchanged.

Identify which equivalence or translation warrants establish conservativity.

### Case 5 — Experimental comparisons

Consider separately produced local records and quantitative comparisons.

Do not assume a common physical container.

Investigate:

- Path-composed bounds.
- Closed comparison loops.
- Redundant comparisons.
- Inconsistent comparisons.
- Zero-distance identification.
- Derived quantitative structure.

Determine precisely what the generated mathematical structure establishes and what remains an empirical commitment.

### Case 6 — Finite probability tables

Use the previously established isotropic family:

\[
P_t(a,b\mid x,y)
=
\frac{1+ab(-1)^{xy}t}{4}.
\]

Distinguish:

- Deriving consequences of the supplied joint-representation constraints.
- Adding a new representation restriction.
- Enlarging the representation class.
- Detecting an exact obstruction.
- Approximating an obstructed family.
- Concealing an obstruction through quotienting.

Determine whether the exact distance formula represents new information, a derived consequence, or a new empirical assumption.

### Case 7 — Computational representation

Consider a supplied finite expression language and a collection of verified rewrite rules.

Distinguish:

- Deriving new rewrite consequences.
- Introducing a new independent rewrite rule.
- Completing a rewrite system.
- Eliminating redundant rules.
- Preserving semantic behavior.
- Preserving operational behavior.
- Changing the protected demand.

Construct examples where derived rules improve execution without changing the admissible semantics.

Construct examples where a new rewrite rule silently changes the semantics.

Do not assume termination or confluence.

---

# PART IV — ADVERSARIAL REVIEW

Perform three independent passes.

## Reviewer

Identify the strongest exact results.

For each result expose:

- Supplied constraints.
- Supplied investigative language.
- Supplied observations.
- Generated structure.
- Protected demand.
- Admissible interpretations.
- Preservation theorem.
- Acquisition status.
- Remaining warrant requirements.

## Adversary

Attempt to refute every substantial claim.

Search specifically for:

- Hidden completed hypothesis universes.
- Hidden completed constraint languages.
- Hidden global certifiers.
- Hidden persistent target identities.
- Hidden truth-containment assumptions.
- Hidden observation soundness.
- Hidden association soundness.
- Hidden applicability-domain assumptions.
- Hidden stationarity.
- Hidden reset capabilities.
- Hidden finite-state bounds.
- Hidden metric assumptions.
- Hidden finiteness assumptions.
- Hidden well-foundedness.
- Hidden generator completeness.
- Hidden closure completeness.
- Consequence generation confused with independent restriction.
- Syntactic growth confused with semantic growth.
- Semantic preservation confused with operational accessibility.
- Incompatibility confused with diagnosis.
- Bounded mistakes confused with eventual correctness.
- Refusal confused with successful completion.
- A retrospectively constructed hierarchy confused with a necessary prior hierarchy.
- Mathematical structure confused with physical ontology.
- Necessary conditions inferred from sufficient conditions.
- Generalization claims that relocate unresolved commitments.

Construct explicit countermodels.

## Response

Repair, weaken, or withdraw every attacked claim as necessary.

Record all surviving dependencies.

Distinguish conditional mathematical guarantees from empirically grounded guarantees.

Do not retain an unjustified foundational conclusion because it provides an attractive narrative.

---

# PART V — REQUIRED OUTPUT

## A. Revised commitment ledger

Retain previous identifiers where appropriate.

For every commitment record:

- Precise meaning.
- Investigative or target level.
- Dependencies.
- Evidentiary status.
- Eliminability.
- Consequence of elimination.

Reassess K20 and K21 explicitly.

Do not introduce a new commitment unless it is genuinely distinct from existing commitments.

## B. Corrections ledger

Respond individually to Corrections 1–7.

Mark each accepted, rejected, or partially accepted.

Supply mathematical justification.

## C. Exact theorem ledger

For every theorem provide:

- Identifier.
- Statement.
- Premises.
- Complete proof.
- Scope.
- Known limitations.

Do not mark a theorem PROVED if its proof requires an omitted construction.

## D. Countermodel ledger

For every countermodel provide:

- Identifier.
- Target claim.
- Explicit structure.
- Exact evaluation.
- Refuted implication.
- Scope.

## E. Structure-generation matrix

For every investigated operation record:

- Supplied input.
- Generated output.
- Whether admissible interpretations change.
- Whether protected demands change.
- Whether new independent assumptions are introduced.
- Whether operational accessibility improves.
- Whether verification is established.
- Whether acquisition is established.
- Failure conditions.

## F. Reusable constructions

For every surviving construction provide:

- Inputs.
- Required warrants.
- Transformation.
- Output.
- Preservation theorem.
- Closure or composition laws.
- Failure conditions.
- Acquisition status.

Do not claim algebraic, categorical, or operadic structure without proving the relevant laws.

## G. Antibody ledger

Record every invalid inference pattern exposed.

For each provide:

- Invalid inference.
- Counterexample.
- Corrected inference.
- Required premises.
- Scope.

## H. Fallible-investigation guarantee matrix

For each investigated learning or revision mechanism determine whether it guarantees:

- Bounded mistakes.
- Bounded refutations.
- Eventual consistency.
- Eventual correctness.
- Detection of exhaustion.
- Detection of inadequacy.
- Safe refusal.
- Preservation of protected obligations.
- Transferability.
- Termination.

Separate conditional guarantees from unconditional guarantees.

## I. Cross-domain findings

Identify only mathematical constructions that survive the seven domain tests.

Distinguish formal commonality from empirical commonality.

Do not claim universality from shared notation.

## J. Earliest unresolved boundary

Determine whether the earliest unresolved boundary lies in:

- Distinction.
- Demand.
- Comparison.
- Constraint.
- Closure.
- Representation.
- Warrant.
- Independent restriction.
- Structure generation.
- Revision.
- Language extension.
- Transferability.
- Learning.
- Some earlier commitment not yet identified.

Do not select one merely because it appears in this list.

## K. Next investigation

Return exactly one foundational question arising from the actual unresolved boundary.

---

# FINAL INSTRUCTION

An investigation can acquire additional explicit mathematical structure without acquiring additional independent information.

An investigation can also introduce new assumptions while mistakenly believing that it has merely exposed existing structure.

Determine the exact distinction.

Investigate whether closure, comparison, obstruction detection, and warranted revision provide a common calculus for distinguishing legitimate structure generation from arbitrary stipulation.

Determine what can be generated without a completed hypothesis hierarchy.

Determine what cannot.

Determine whether the distinction between removing obstruction and building structure can itself be expressed mathematically without presupposing a universal investigative architecture.

Expose every remaining commitment.

Do not manufacture closure.

---

# 8. Where the investigation is going

The emerging programme now has two mathematically distinguishable kinds of progress.

## I. Removing obstruction

Examples include:

\[
\mathcal H\longmapsto\mathcal H_E,
\]

\[
\Gamma\longmapsto\mathcal M(\Gamma),
\]

and demand-preserving refinement of an inadequate representation.

These operations eliminate alternatives, redundant supports or invalid identifications.

## II. Building structure

Examples include:

\[
R\longmapsto\sim_R,
\]

\[
b\longmapsto d_b,
\]

\[
S\longmapsto\operatorname{Cl}(S).
\]

These operations expose relations and consequences that were implicit in the supplied commitments.

Crucially:

\[
\operatorname{Mod}(S)
=
\operatorname{Mod}(\operatorname{Cl}(S)).
\]

Structure can increase without imposing an additional restriction.

This gives us a candidate interpretation of the two-rule programme that is substantially more precise than a generic instruction to learn from failure.

| Programme component | Emerging mathematical interpretation |
|---|---|
| One | Witnessed distinctions and their legitimate consequences |
| Aleph | Demand-relative representation and generated structure |
| LGGR | Obstruction to global compatibility or consequence composition |
| LFI | Preservation under elimination of unnecessary distinctions |
| CODA | Warranted transformation following detected obstruction |
| IR | Executable presentations of preserved and derived structure |
| Learning | Warranted revision, consequence discovery and transferable capability |

These correspondences remain provisional. We should not force the developing mathematics into the existing programme if later results contradict that alignment.

**Verification and limitations:** This review is manual and has not been Lean-checked. The pseudometric closure, semantic closure and bounded-mistake results are mathematical additions to Gemini's response, with explicitly supplied premises. I have deliberately redirected Investigation 007 from navigating a pre-existing restriction hierarchy toward endogenous structure generation, because the necessity of that hierarchy was not established. I have also introduced oncology as an abstract cross-domain test, not as a clinical investigation. No repository changes have been made.

---

## response

# FOUNDATIONAL INVESTIGATION 007 — RESPONSE

### Preliminary Discipline

All seven corrections in Part I are accepted. In particular, **`K21` (the claimed necessity of a prior restriction hierarchy) is explicitly WITHDRAWN**, **`K20` is narrowed strictly to demand-relative transfer**, the unqualified claim of assumption-free negative refutation is **WITHDRAWN**, and the exact pseudometric closure theorem (`T_db`), semantic closure calculus (`T_cl`), and fallible bounded-mistake theorems (`T_mistake`) are proved in full with all boundary qualifications exposed. Following Part IV, the three-role adversarial review precedes the required ledgers (**A–K**).

---

## PART IV — THREE-ROLE ADVERSARIAL REVIEW

### 1. Reviewer (Strongest Exact Results & Premises)

1. **`T_qavail` (Adaptive Query-Sufficiency Obstruction):** Over a finite hypothesis family $\mathcal{H}$, protected demand $D$, and available deterministic static query pool $Q_{\text{avail}} \subseteq X$, if $\bigcup_{x \in Q_{\text{avail}}} S(x) \neq \mathcal{P}_D$, then **no deterministic adaptive policy** restricted to $Q_{\text{avail}}$ can guarantee resolution of $D$ on every $h \in \mathcal{H}$. *Premises:* deterministic, static (non-state-changing), noiseless queries; finite $\mathcal{H}$.
2. **`T_orbR` (Group-Free Invariance & Conservative Quotient Factorization):** For ANY relation $R \subseteq X \times X$ and its reflexive-symmetric-transitive closure $\sim_R$, $\bigl(\forall (x, y) \in R,\ d(x) = d(y)\bigr) \iff d$ factors through $X/{\sim_R}$, introducing **zero** independent restriction on $d$ ($\operatorname{Mod}(R) = \operatorname{Mod}(\sim_R)$). *Premises:* finite path induction in $\mathcal{L}$.
3. **`T_db` (Exact Pseudometric Closure & Constrained Attainment):** For finite $X$ and arbitrary $b : X \times X \to \mathbb{R}_{\ge 0}$, $s(x, y) := \min\{b(x, y), b(y, x)\}$ and shortest-path closure $d_b(x, y) := \min_{\pi : x \leadsto y} \sum_{e \in \pi} s(e)$ establish: (i) $d_b$ is the **greatest pseudometric** pointwise $\le b$; (ii) $\mathcal{H}_b = \mathcal{H}_{d_b}$ (strictly conservative!); (iii) for non-empty consistent observations $E = \{(x_i, y_i)\}$, every value in $[\max_i(y_i - d_b(x^*, x_i)),\ \min_i(y_i + d_b(x^*, x_i))]$ is attained; (iv) $d_b(x, y) = \max_{h \in \mathcal{H}_b} |h(x) - h(y)|$ (and under $|E| \ge 2$ observations, $\max_{h \in \mathcal{H}_{b,E}} |h(x) - h(y)| = \min(d_b(x,y),\, \max(h_+(x)-h_-(y),\, h_+(y)-h_-(x)))$); (v) zero-distance quotient $X/{\sim_0}$ yields a true metric preserving all $h \in \mathcal{H}_b$. *Premises:* finite $X$, real-valued codomain $\mathbb{R}$, non-negative $b$.
4. **`T_cl` (Semantic Closure & Quotient Join-Semilattice):** Over supplied $(\mathcal{H}, \mathcal{C}, \models)$, $\operatorname{Cl}(S) := \{c \in \mathcal{C} : \forall h \in \operatorname{Mod}(S),\ h \models c\}$ satisfies extensivity, monotonicity, idempotence, model preservation ($\operatorname{Mod}(\operatorname{Cl}(S)) = \operatorname{Mod}(S)$), closure-model bijection ($\operatorname{Cl}(S) = \operatorname{Cl}(T) \iff \operatorname{Mod}(S) = \operatorname{Mod}(T)$), and join-congruence ($\operatorname{Cl}(S \cup T) = \operatorname{Cl}(\operatorname{Cl}(S) \cup \operatorname{Cl}(T))$), inducing a quotient lattice of constraint presentations. *Premises:* supplied $(\mathcal{H}, \mathcal{C}, \models)$.
5. **`T_mistake` (Fallible Bounded-Mistake & Majority Halving Without Truth Containment):** Over any finite $\mathcal{H}$ (`|H| = N ≥ 1`) with deterministic realizable-or-unrealizable feedback: arbitrary member prediction makes $\le N$ mistakes before exhaustion ($\le N - 1$ if some $h \in \mathcal{H}$ persists forever); binary majority vote makes $\le \lfloor \log_2 N \rfloor + 1$ mistakes before exhaustion ($\le \lfloor \log_2 N \rfloor$ if some $h \in \mathcal{H}$ persists forever). *Premises:* finite $N$, exact noiseless feedback, non-adversarial truth-not-required for exhaustion detection.
6. **`T_ref_dich` (Single-Valued Canonical Refinement vs. Set-Valued Non-Uniqueness):** For single-valued protected demands $\mathcal{D}$, refining an equivalence $\sim$ to $\sim \cap \equiv_{\mathcal{D}}$ yields a **unique coarsest (least)** adequate refinement; for set-valued demands, no least adequate refinement need exist (`D4`).

### 2. Adversary (Attacks & Hidden-Commitment Catches)

1. **Attack 1 (Hidden Model-Space Supply Inside `T_cl`!):** Defining conservative structure generation as $\operatorname{Mod}(S') = \operatorname{Mod}(S)$ **presupposes an already-supplied interpretation space $\mathcal{H}$ and fixed language $\mathcal{C}$**! When an actor extends its language $\mathcal{C} \to \mathcal{C}'$ (e.g., adding a new symbol, auxiliary definition, or generated hypothesis in Investigation F) WITHOUT holding an exhaustive $\mathcal{H}$, how can the actor tell whether a new construction is **conservative** (`Mod` unchanged, like `d_b` or a definitional extension) vs. **covertly restrictive** (smuggling in a new axiom, like asserting $d_b(x,y) = 0 \Rightarrow x = y$ as a metric or adding a non-conservative rewrite rule)?
2. **Attack 2 (Local-to-Global Closure Failure — `Cl(⋃ S_i) ⊋ ⋃ Cl(S_i)`):** Even inside a fixed language $\mathcal{C}$, `T_cl` proves $\operatorname{Cl}(S \cup T) = \operatorname{Cl}(\operatorname{Cl}(S) \cup \operatorname{Cl}(T))$ — NOT $\operatorname{Cl}(S) \cup \operatorname{Cl}(T)$! Iterative local propagation is **incomplete** for global consequence (`CM_prop`: Specker 3-cycle of pairwise inequalities leaves every local 1-variable domain intact while globally $\operatorname{Mod} = \emptyset$!).
3. **Attack 3 (Hidden Reset / Static-World Assumptions in `T_fsa`, `T_qavail`, and `T_mistake`):**
   - `T_qavail` breaks if a query **mutates** the state (`CM_mut`: a state-changing intervention creates a distinguishing effect impossible for static reads!).
   - `T_fsa` black-box testing (`N(k, L)` words) presupposes **resettable or independent copies**; a single irreversible run cannot test all $N(k, L)$ words!
   - `T_mistake` presupposes **noiseless feedback and fixed stationary target**: if a single noisy observation falsely eliminates $h^* \in \mathcal{H}$, `V_t = ∅` triggers a **false exhaustion**!
4. **Attack 4 (Hidden Finiteness in `T_db`):** On an *infinite* graph $X$, $\min_{\pi : x \leadsto y}$ need not be attained (only $\inf$ exists — e.g., paths of lengths $1 + 1/k$ approaching $1$ without a shortest path!). `T_db` genuinely requires finiteness of $X$ for exact `min` attainment (infinite $X$ requires replacing `min` with `inf`!).
5. **Attack 5 (Conservativity of `d_b` vs. Computational Cost & Presentation Non-Uniqueness):** `T_db` preserves $\mathcal{H}_b$ identically, yet the closed table $d_b$ uses $\Theta(|X|^2)$ entries whereas a sparse tree of $|X| - 1$ edges generates the exact same $d_b$ in $O(|X|)$ space — proving **syntactic growth $\neq$ semantic information growth**, while conversely compact generators can make consequence lookup expensive (`CM_gen_exp`)!

### 3. Response (Repairs, Weakenings & Withdrawals)

- **Attack 1 accepted completely:** Certifying **conservativity under language/representation extension ($\mathcal{C} \to \mathcal{C}'$)** without an exhaustive external model space $\mathcal{H}$ is identified as the **earliest unresolved boundary** (Section J) and single next question (Section K)!
- **Attack 2 accepted:** `T_cl` and Investigation D explicitly separate `Cl(⋃ S_i)` from `⋃ Cl(S_i)` and record `CM_prop` proving incompleteness of local propagation without structural acyclicity/completeness hypotheses.
- **Attack 3 accepted:** `T_qavail`, `T_fsa`, and `T_mistake` explicitly restrict their scopes to static noiseless deterministic protocols and pair each with its mutation/noise/irreversibility countermodel (`CM_mut`, `CM_noisy_exh`).
- **Attack 4 accepted:** `T_db` explicitly states finiteness of $X$ as a premise for `min` (noting `inf` on infinite $X$).
- **Attack 5 accepted:** Section E and Investigation B explicitly separate semantic information ($\operatorname{Mod}(S)$) from storage size, operational access cost, and uniqueness of generating bases (`CM_basis`).

---

## PART V — REQUIRED OUTPUT

### A. Revised Commitment Ledger

*(Retaining `K1`–`K21`; explicitly revising `K20`, **WITHDRAWING `K21`**, and introducing `K22` strictly for the genuinely new conservativity-of-extension boundary.)*

| ID | Precise Meaning | Level | Dependencies | Status | Eliminable? | Consequence of Elimination |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **K1–K14** | As in Investigation 006 (with `K14` explicitly noting reset/independence protocol for black-box multi-word testing and `K9` explicitly separating static vs. state-changing/noisy queries) | Instrument / Target | As in Inv. 006 | **SUPPLIED / PROVED / CONDITIONAL** | As in Inv. 006 | As in Inv. 006. |
| **K15–K19** | Active warrant register $S = (V, \Gamma)$ & minimal antichain $\mathcal{M}(f_C)$ (`K15`); diagnostic model (`K16`); evaluation profile $\mathcal{E}$ (`K17`); relational preservation/reflection + restricted coverage `Cat_FP`/`Cat_BP` (`K18`–`K19`) | Target / Epistemic | As in Inv. 006 | **PROVED** (formal) / **OPEN** (empirical) | As in Inv. 006 | As in Inv. 006. |
| **K20** | **Demand-relative structural restriction** (REVISED: required ONLY to restrict an unobserved value beyond the supplied codomain $Y$, NOT for codomain/tautological/invariant claims!) | Target / Epistemic | Active demand $d$, `K11` | **PROVED CONDITIONALLY NECESSARY** (`T_no_free_R`) | Yes for codomain/tautological/demand-invariant claims; **No** for nontrivial restriction on an unobserved value | Value at untested $x^*$ spans all of $Y$ (`V_E(x^*) = Y`). |
| **K21** | Prior completed hierarchy of candidate structural restrictions $\mathfrak{S}$ | Meta-investigative | — | **WITHDRAWN AS NECESSARY** (Correction 7) | **YES** — endogenous closure (`T_db`, `T_orbR`, `T_cl`) and open-ended generation operate without a completed prior hierarchy! | Loses only pre-enumerated global search; conservative structure generation survives intact. |
| **K22** | **Conservativity warrant under language/representation extension** ($\mathcal{C} \to \mathcal{C}'$ or $S \to S'$ preserving admissible interpretations / protected obligations without an exhaustive external $\mathcal{H}$) | Meta-investigative frontier (NEW) | `K1`, `K7`, `K18` | **OPEN** (earliest boundary, §J) | No, whenever an investigation introduces new symbols, definitions, or generated candidates | Cannot distinguish conservative structure generation from covert independent assumptions! |

---

### B. Corrections Ledger (Corrections 1–7)

| # | Correction | Verdict | Exact Mathematical Justification & Action |
| :--- | :--- | :--- | :--- |
| **1** | Scope of `T_no_free` & `K20` | **ACCEPTED** | Narrowed `T_no_free` and `K20`: unrestricted $Y^X$ prevents restricting $h(x^*)$ strictly below $Y$, **NOT** deriving positive statements like $h(b) \in \{0, 1\}$, classical $h(a)=h(b) \lor h(a)\neq h(b)$, or demands invariant over all extensions! Separated all 5 levels cleanly. |
| **2** | Negative refutation is conditional | **ACCEPTED & WITHDRAWN** | Withdrew every claim that negative empirical refutation follows non-circularly from finite failures alone. Proved `CM_ref_diag`: `H_E = ∅` on `X={a}, H={h_0(a)=0}, E={(a,1)}` proves **deductive incompatibility** `¬∃h∈H, h⊨E`, which is compatible with faulty $\mathcal{H}$, faulty observation $E$, faulty association, faulty comparison rule, or regime shift! |
| **3** | Available-query obstruction (`T_qavail`) | **ACCEPTED & PROVED** | Proved **`T_qavail`**: uncovered conflict pair $\{h, h'\} \in \mathcal{P}_D \setminus \bigcup_{Q_{\text{avail}}} S(x)$ defeats **every** deterministic adaptive policy over $Q_{\text{avail}}$. Separated acquired / available / accessible / affordable / state-changing evidence, and proved via `CM_mut` that state-changing interventions can break the static lower bound while noisy queries can break static sufficiency! |
| **4** | Finite-state observation protocol & non-necessity of state bounds | **ACCEPTED & WITHDRAWN** | Repaired `T_fsa` with exact query count $N(k, L) = \sum_{j=0}^L k^j$ vs. total reset-executed transitions $T(k, L) = \sum_{j=0}^L j k^j$; separated resettable / independent-copy / irreversible / known-table / unknown-table / partial-obs protocols; **WITHDREW** AB35's "iff" necessity of state bounds via **`CM_nonfsa`** (`h_0 = 0` vs non-regular $h_1(w) = [w \in \{0^m 1^m : m \ge 1\}]$ separated by 1 query `"01"`!). |
| **5** | Group-free invariance & generated equivalence | **ACCEPTED & PROVED** | Fixed definition to **reflexive-symmetric-transitive closure $\sim_R$** and proved **`T_orbR`**: $\forall(x,y)\in R, d(x)=d(y) \iff d$ factors through $X/{\sim_R}$, introducing **zero** independent restriction on $d$ ($\operatorname{Mod}(R) = \operatorname{Mod}(\sim_R)$), while noting empirical legitimacy of $R$ remains external. |
| **6** | Exact quantitative constraint closure (`T_db`) | **ACCEPTED & PROVED** | Accepted counterexample $X=\{a,b,c\}, b(a,b)=b(b,c)=1, b(a,c)=10$ (`[-10, 10]` unsoundly wide vs exact `[-2, 2]`). Proved all 5 parts of **`T_db`** + exact $\sup$ identity $d_b(x,y) = \max_{h\in\mathcal{H}_b}|h(x)-h(y)|$ + exact constrained formula under $|E| \ge 2$ + zero-distance metric quotient $X/{\sim_0}$. |
| **7** | `K21` (necessity of restriction hierarchy) not established | **ACCEPTED & WITHDRAWN** | **WITHDREW `K21`** as a proved necessity. Separated selection, generation, revision, conservative closure, independent restriction, and language extension — proving endogenous conservative closure (`T_db`, `T_orbR`, `T_cl`) requires NO completed restriction hierarchy! |

---

### C. Exact Theorem Ledger

#### `T_qavail` — Available-Query Adaptive Obstruction Theorem [**PROVED**]
- **Statement:** Let $\mathcal{H} \subseteq Y^X$ be a finite hypothesis family, $D$ a protected demand set, $\mathcal{P}_D = \{\{h, h'\} \subseteq \mathcal{H} : h \not\equiv_D h'\}$, $S(x) = \{\{h, h'\} \in \mathcal{P}_D : h(x) \neq h'(x)\}$, and $Q_{\text{avail}} \subseteq X$ the pool of available static, deterministic, noiseless queries. If $\bigcup_{x \in Q_{\text{avail}}} S(x) \neq \mathcal{P}_D$, then **no deterministic adaptive query policy** $\pi$ choosing queries solely from $Q_{\text{avail}}$ can guarantee correct outputs for $D$ on every $h \in \mathcal{H}$.
- **Proof:** Pick $\{h, h'\} \in \mathcal{P}_D \setminus \bigcup_{x \in Q_{\text{avail}}} S(x)$. Then $h \not\equiv_D h'$ (so some $d \in D$ has $d(h) \neq d(h')$), yet $\forall x \in Q_{\text{avail}},\ h(x) = h'(x)$. By induction on step $t \ge 0$, since $\pi$ is deterministic and receives the identical reply $h(x_k) = h'(x_k)$ at every chosen query $x_k \in Q_{\text{avail}}$, $\pi$ generates the exact same history under $h$ and $h'$ and emits the same terminal output $y^*$, which cannot equal both $d(h)$ and $d(h')$. $\blacksquare$
- **Limitations:** Applies strictly to static, noiseless, deterministic queries (`CM_mut` breaks it under state-changing interventions!).

#### `T_orbR` — Conservative Factorization Through Generated Equivalence [**PROVED**]
- **Statement:** Let $R \subseteq X \times X$ be any relation and let $\sim_R$ be its reflexive, symmetric, transitive closure (existence of a finite undirected path of length $k \ge 0$ in $R \cup R^{-1}$). For any function $d : X \to Y$:
  $$\bigl(\forall (x, y) \in R,\ d(x) = d(y)\bigr) \;\Longleftrightarrow\; \exists\, \bar{d} : X/{\sim_R} \to Y\text{ such that }\forall x \in X,\ d(x) = \bar{d}([x]_{\sim_R}).$$
  In particular, $\operatorname{Mod}(R) = \operatorname{Mod}(\sim_R)$ (generating $\sim_R$ introduces zero independent restriction on $d$).
- **Proof:** `(\Rightarrow)` Suppose $x \sim_R y$ via undirected path $x = v_0, v_1, \dots, v_k = y$ ($k \ge 0$). Induction on $k$: base $k=0$ gives $x=y \Rightarrow d(x)=d(y)$; step $i \to i+1$ has either $(v_i, v_{i+1}) \in R$ or $(v_{i+1}, v_i) \in R$, giving $d(v_i) = d(v_{i+1})$ in both cases. Thus $\bar{d}([x]_{\sim_R}) := d(x)$ is well-defined and unique. `(\Leftarrow)` If $(x, y) \in R$, then $x \sim_R y$, so $[x]_{\sim_R} = [y]_{\sim_R}$, giving $d(x) = \bar{d}([x]_{\sim_R}) = \bar{d}([y]_{\sim_R}) = d(y)$. $\blacksquare$

#### `T_db` — Exact Pseudometric Closure, Sharp Prediction Interval & Supremum Identity [**PROVED**]
- **Statement:** Let $X$ be **finite** and $b : X \times X \to \mathbb{R}_{\ge 0}$ arbitrary. Define $s(u, v) := \min\{b(u, v), b(v, u)\}$ and $d_b(x, y) := \min_{\pi : x \leadsto y} \sum_{e \in \pi} s(e)$ (over finite paths of length $\ge 0$). Let $\mathcal{H}_b := \{h : X \to \mathbb{R} \mid \forall u, v,\ |h(u) - h(v)| \le b(u, v)\}$. Then:
  1. $d_b$ is a pseudometric on $X$ (`d_b ≥ 0`, `d_b(x, x) = 0`, symmetric, triangle inequality).
  2. $\mathcal{H}_b = \mathcal{H}_{d_b} := \{h : X \to \mathbb{R} \mid \forall u, v,\ |h(u) - h(v)| \le d_b(u, v)\}$ (strictly conservative closure!).
  3. $d_b$ is the **greatest** pseudometric on $X$ satisfying $\delta(u, v) \le b(u, v)$ for all $u, v$.
  4. For any non-empty consistent observation set $E = \{(x_i, y_i)\}_{i=1}^n$ (i.e., $\forall i, j,\ |y_i - y_j| \le d_b(x_i, x_j)$), setting $h_-(x) := \max_i(y_i - d_b(x, x_i))$ and $h_+(x) := \min_i(y_i + d_b(x, x_i))$, the exact set of attainable values $\{h(x^*) : h \in \mathcal{H}_{b, E}\}$ is the closed interval $[h_-(x^*), h_+(x^*)]$, with every intermediate value attained by $(1 - \lambda)h_- + \lambda h_+$ ($\lambda \in [0, 1]$).
  5. *(Supremum characterization)* Unconstrained: $d_b(x, y) = \max_{h \in \mathcal{H}_b} |h(x) - h(y)|$. Under non-empty consistent $E$:
     $$\max_{h \in \mathcal{H}_{b, E}} |h(x) - h(y)| = \min\!\Bigl(d_b(x, y),\; \max\bigl(h_+(x) - h_-(y),\; h_+(y) - h_-(x)\bigr)\Bigr).$$
  6. *(Zero-distance quotient)* Defining $x \sim_0 y \iff d_b(x, y) = 0$, $\bar{d}_b([x], [y]) := d_b(x, y)$ is a true metric on $X/{\sim_0}$, and every $h \in \mathcal{H}_b$ factors uniquely through $X/{\sim_0}$.
- **Proof:**
  1. Non-negativity from $s \ge 0$; $d_b(x, x) = 0$ from zero-length path; symmetry from $s(u, v) = s(v, u)$ and path reversal; triangle inequality from path concatenation; finiteness of $X$ ensures simple paths attain the `min`.
  2. If $h \in \mathcal{H}_b$, symmetry of $|h(u)-h(v)|$ yields $|h(u)-h(v)| \le s(u, v)$; summing along a shortest path $\pi : x \leadsto y$ and applying $\mathbb{R}$'s triangle inequality gives $|h(x)-h(y)| \le d_b(x, y)$. Conversely, $d_b(x, y) \le s(x, y) \le b(x, y)$ gives $\mathcal{H}_{d_b} \subseteq \mathcal{H}_b$.
  3. Any pseudometric $\delta \le b$ satisfies $\delta(u, v) \le s(u, v)$; by $\delta$'s triangle inequality along any path $\pi$, $\delta(x, y) \le \sum_{e \in \pi} s(e)$, hence $\delta(x, y) \le d_b(x, y)$.
  4. Soundness: any $h \in \mathcal{H}_{b,E}$ satisfies $h_-(x^*) \le h(x^*) \le h_+(x^*)$. Well-definedness: $\forall i, j$, $y_i - y_j \le d_b(x_i, x_j) \le d_b(x, x_i) + d_b(x, x_j) \implies h_-(x) \le h_+(x)$. Interpolation: at $x_k$, $y_k = y_k - d_b(x_k, x_k) \le h_-(x_k)$ and $\forall i,\ y_i - d_b(x_k, x_i) \le y_k$, so $h_-(x_k) = y_k$ (dually $h_+(x_k) = y_k$). $d_b$-Lipschitzness: picking $i^*$ attaining $h_-(u)$, $h_-(u) - h_-(v) \le (y_{i^*} - d_b(u, x_{i^*})) - (y_{i^*} - d_b(v, x_{i^*})) = d_b(v, x_{i^*}) - d_b(u, x_{i^*}) \le d_b(u, v)$; symmetry gives $|h_-(u) - h_-(v)| \le d_b(u, v)$ (dually for $h_+$). Convexity of $\mathcal{H}_{b, E}$ gives $(1-\lambda)h_- + \lambda h_+ \in \mathcal{H}_{b, E}$ attaining every intermediate value in $[h_-(x^*), h_+(x^*)]$.
  5. Unconstrained: $h_x(z) := d_b(x, z)$ satisfies $|h_x(u)-h_x(v)| = |d_b(x,u)-d_b(x,v)| \le d_b(u,v)$, so $h_x \in \mathcal{H}_b$ and $|h_x(x)-h_x(y)| = d_b(x, y)$. Under $E$: every $h \in \mathcal{H}_{b, E}$ satisfies $h(x) - h(y) \le \min(d_b(x, y), h_+(x) - h_-(y))$. Conversely, $E' := E \cup \{(y, h_-(y))\}$ is consistent (witnessed by $h_-$), so applying part (4)'s upper envelope $h'_+$ to $E'$ yields $h' \in \mathcal{H}_{b, E}$ with $h'(y) = h_-(y)$ and $h'(x) = \min(h_+(x), h_-(y) + d_b(x, y))$, attaining $h'(x) - h'(y) = \min(d_b(x, y), h_+(x) - h_-(y))$. Symmetrizing $(x, y)$ gives the exact formula!
  6. Immediate from pseudometric axioms and $|h(x)-h(y)| \le d_b(x,y) = 0 \implies h(x) = h(y)$. $\blacksquare$
- **Scope & Limitations:** Finiteness of $X$ is required for `min` attainment (`inf` needed on infinite $X$); zero-distance identification preserves $\mathcal{H}_b$ ONLY, not an unconstrained new demand $d'$.

#### `T_cl` — Semantic Closure & Quotient Join-Semilattice Theorem (Investigations A & C) [**PROVED**]
- **Statement:** Let $\mathcal{H}$ be a supplied interpretation set, $\mathcal{C}$ a constraint language, and $\models \subseteq \mathcal{H} \times \mathcal{C}$. For $S, T \subseteq \mathcal{C}$, define $\operatorname{Mod}(S) := \{h \in \mathcal{H} : \forall c \in S,\ h \models c\}$ and $\operatorname{Cl}(S) := \{c \in \mathcal{C} : \forall h \in \operatorname{Mod}(S),\ h \models c\}$. Then:
  1. *Extensivity:* $S \subseteq \operatorname{Cl}(S)$.
  2. *Monotonicity:* $S \subseteq T \implies \operatorname{Cl}(S) \subseteq \operatorname{Cl}(T)$.
  3. *Idempotence:* $\operatorname{Cl}(\operatorname{Cl}(S)) = \operatorname{Cl}(S)$.
  4. *Model preservation:* $\operatorname{Mod}(\operatorname{Cl}(S)) = \operatorname{Mod}(S)$.
  5. *Exact characterization:* $\operatorname{Cl}(S) = \operatorname{Cl}(T) \iff \operatorname{Mod}(S) = \operatorname{Mod}(T)$.
  6. *Conservativity of derived constraints:* $c \in \operatorname{Cl}(S) \iff \operatorname{Mod}(S \cup \{c\}) = \operatorname{Mod}(S)$.
  7. *Join congruence on quotient:* Defining $S \equiv_{\operatorname{Cl}} T \iff \operatorname{Cl}(S) = \operatorname{Cl}(T)$, $\operatorname{Cl}(S \cup T) = \operatorname{Cl}(\operatorname{Cl}(S) \cup \operatorname{Cl}(T))$, so $[S] \vee [T] := [S \cup T]$ is a well-defined associative, commutative, idempotent join on $\mathcal{P}(\mathcal{C})/{\equiv_{\operatorname{Cl}}}$.
  8. *Inconsistency collapse:* $\operatorname{Mod}(S) = \emptyset \implies \operatorname{Cl}(S) = \mathcal{C}$.
- **Proof:**
  1. If $c \in S$ and $h \in \operatorname{Mod}(S)$, then $h \models c$ by definition of $\operatorname{Mod}(S)$, so $c \in \operatorname{Cl}(S)$.
  2. $S \subseteq T \implies \operatorname{Mod}(T) \subseteq \operatorname{Mod}(S)$; if $c \in \operatorname{Cl}(S)$, every $h \in \operatorname{Mod}(T) \subseteq \operatorname{Mod}(S)$ satisfies $h \models c$, so $c \in \operatorname{Cl}(T)$.
  4. Since $S \subseteq \operatorname{Cl}(S)$, $\operatorname{Mod}(\operatorname{Cl}(S)) \subseteq \operatorname{Mod}(S)$. Conversely, if $h \in \operatorname{Mod}(S)$, then by definition of $\operatorname{Cl}(S)$, $\forall c \in \operatorname{Cl}(S),\ h \models c$, so $h \in \operatorname{Mod}(\operatorname{Cl}(S))$.
  3. Directly from (4): $\operatorname{Cl}(\operatorname{Cl}(S)) = \{c : \forall h \in \operatorname{Mod}(\operatorname{Cl}(S)),\ h \models c\} = \{c : \forall h \in \operatorname{Mod}(S),\ h \models c\} = \operatorname{Cl}(S)$.
  5. `(\Leftarrow)` Direct from definition of $\operatorname{Cl}$. `(\Rightarrow)` Apply $\operatorname{Mod}$ to both sides and use (4): $\operatorname{Mod}(S) = \operatorname{Mod}(\operatorname{Cl}(S)) = \operatorname{Mod}(\operatorname{Cl}(T)) = \operatorname{Mod}(T)$.
  6. $c \in \operatorname{Cl}(S) \iff \forall h \in \operatorname{Mod}(S),\ h \models c \iff \operatorname{Mod}(S) \subseteq \operatorname{Mod}(\{c\}) \iff \operatorname{Mod}(S) \cap \operatorname{Mod}(\{c\}) = \operatorname{Mod}(S) \iff \operatorname{Mod}(S \cup \{c\}) = \operatorname{Mod}(S)$.
  7. Since $S \cup T \subseteq \operatorname{Cl}(S) \cup \operatorname{Cl}(T) \subseteq \operatorname{Cl}(S \cup T)$, applying monotonicity (2) and idempotence (3) yields $\operatorname{Cl}(S \cup T) \subseteq \operatorname{Cl}(\operatorname{Cl}(S) \cup \operatorname{Cl}(T)) \subseteq \operatorname{Cl}(S \cup T)$.
  8. Vacuous universal quantification over $\operatorname{Mod}(S) = \emptyset$. $\blacksquare$

#### `T_mistake` — Fallible Bounded-Mistake & Majority Halving Theorems (Investigation E) [**PROVED**]
- **Statement:** Let $\mathcal{H} = \{h_1, \dots, h_N\}$ (`N ≥ 1`) be a finite supplied family of functions $X \to Y$, with noiseless sequential observations $(x_t, y_t)$ and version space $V_0 = \mathcal{H}$, $V_{t+1} = \{h \in V_t : h(x_t) = y_t\}$.
  1. *(Arbitrary consistent prediction)* Predicting $\hat{y}_t = h(x_t)$ for any $h \in V_t$ (while $V_t \neq \emptyset$) incurs **at most $N$ mistakes** before exhaustion $V_t = \emptyset$ (with **no** truth-containment assumption!), and **at most $N - 1$ mistakes** if some $h^* \in \mathcal{H}$ agrees with all observations forever.
  2. *(Binary majority-vote halving)* If $Y = \{0, 1\}$ and at each step $V_t \neq \emptyset$ the actor predicts $\hat{y}_t \in \{0, 1\}$ supported by $\ge |V_t|/2$ members of $V_t$, then **at most $\lfloor \log_2 N \rfloor + 1$ mistakes** occur before exhaustion $V_t = \emptyset$, and **at most $\lfloor \log_2 N \rfloor$ mistakes** if some $h^* \in \mathcal{H}$ persists forever.
- **Proof:** (1) On any mistake $y_t \neq \hat{y}_t = h(x_t)$, $h \in V_t \setminus V_{t+1}$, so $|V_{t+1}| \le |V_t| - 1$. After $m$ mistakes, $0 \le |V_t| \le N - m \implies m \le N$ (and if $|V_t| \ge 1$ always, $1 \le N - m \implies m \le N - 1$). (2) On any mistake $y_t \neq \hat{y}_t$, at least $|V_t|/2$ members of $V_t$ predicted $\hat{y}_t$ and are eliminated, so $|V_{t+1}| \le \lfloor |V_t|/2 \rfloor \le |V_t|/2$. After $m$ mistakes, $|V_t| \le \lfloor N / 2^m \rfloor$. If $|V_t| \ge 1$ forever, $2^m \le N \implies m \le \lfloor \log_2 N \rfloor$. Without truth containment, after $m = \lfloor \log_2 N \rfloor$ mistakes, $|V_t| \le 1$, so at most 1 further mistake reaches $V_t = \emptyset$ (total $\le \lfloor \log_2 N \rfloor + 1$). $\blacksquare$
- **Limitations:** Guarantees bounded failure/exhaustion of $\mathcal{H}$ under noiseless feedback, NOT external adequacy or eventual correctness (`CM_inad_nomistake`).

#### `T_ref_dich` — Canonical Least Refinement for Single-Valued vs. Non-Existence for Set-Valued Demands (Investigation I) [**PROVED**]
- **Statement:** Let $\sim$ be an equivalence on $X$.
  1. For any collection $\mathcal{D}$ of **single-valued** demands $d : X \to Y_d$, the intersection $\sim^* := {\sim} \cap {\equiv_{\mathcal{D}}}$ (where $x \equiv_{\mathcal{D}} x' \iff \forall d \in \mathcal{D},\ d(x) = d(x')$) is the **unique coarsest (least-refining)** equivalence refining $\sim$ that preserves every $d \in \mathcal{D}$.
  2. For **set-valued** acceptability demands $A(x) \subseteq Y$, no least adequate refinement of $\sim$ need exist (even on 3 elements: `D4` with initial coarse $\sim = X \times X$ yields three incomparable coarsest refinements $\pi_{12}, \pi_{13}, \pi_{23}$!).
- **Proof:** (1) $\sim^*$ is an equivalence refining both $\sim$ and $\equiv_{\mathcal{D}}$; any equivalence $\approx$ refining $\sim$ and preserving $\mathcal{D}$ satisfies ${\approx} \subseteq {\sim}$ and ${\approx} \subseteq {\equiv_{\mathcal{D}}}$, hence ${\approx} \subseteq {\sim}^*$. (2) Direct instance of `D4`. $\blacksquare$

---

### D. Countermodel Ledger

| ID | Target Claim Refuted | Explicit Structure | Exact Evaluation | Refuted Implication | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **CM_pos_unobs** | `T_no_free` implies no positive claim about unobserved $x^*$ follows | $X=\{a,b\}, Y=\{0,1\}, E=\{(a,0)\}, \mathcal{H}=Y^X$ | $V_E(b)=\{0,1\}$, yet $h(b)\in\{0,1\}$ and classical $h(a)=h(b) \lor h(a)\neq h(b)$ hold universally! | Unrestricted $Y^X \not\Rightarrow$ zero positive statements | Codomain / tautological claims |
| **CM_ref_diag** | $\mathcal{H}_E = \emptyset \implies$ hypothesis restriction $\mathcal{H}$ is empirically false | $X=\{a\}, Y=\{0,1\}, \mathcal{H}=\{h_0(a)=0\}, E=\{(a,1)\}$ | $\mathcal{H}_E = \emptyset$ holds identically under $M_1$ (bad $\mathcal{H}$), $M_2$ (bad observation), and $M_3$ (wrong case association) | Deductive incompatibility $\not\Rightarrow$ empirical rejection of $\mathcal{H}$ | Diagnostic underdetermination |
| **CM_mut** | Uncovered static conflict pair defeats state-changing interventions | Hidden bit $b \in \{0,1\}$; passive readout always `0` ($S(x_{\text{pass}})=\emptyset$); mutating action `do_probe` flips a visible flag iff $b=1$ | Static `T_qavail` fails, yet 1 mutating intervention separates $b=0$ from $b=1$! | Static query impossibility $\not\Rightarrow$ interventional impossibility | State-changing protocols |
| **CM_nonfsa** | Finite behavioral determination requires a finite-state bound | $\mathcal{H}=\{h_0, h_1\}$ on $\{0,1\}^*$: $h_0 \equiv 0$, $h_1(w) = [w \in \{0^m 1^m : m \ge 1\}]$ (non-regular!) | Single query `w = "01"` gives `h_0("01")=0 ≠ 1=h_1("01")`, resolving $\mathcal{H}$ without any FSA bound! | Finite determination $\not\Rightarrow$ state-count bound (`AB35` withdrawn!) | Non-FSA hypothesis classes |
| **CM_direct_b** | Direct local bounds `b` without path closure give exact prediction intervals | $X=\{a,b,c\}, h(a)=0, b(a,b)=b(b,c)=1, b(a,c)=10$ | Direct bound gives $h(c) \in [-10, 10]$; closed $d_b(a,c)=2$ gives exact $[-2, 2]$ | Direct bounds sound but non-exact without closure (`T_db`) | Quantitative transfer |
| **CM_obs_tight** | Under observations $E$, $\max_{h \in \mathcal{H}_{b,E}} |h(x)-h(y)| = d_b(x,y)$ | $X=\{a,b\}, b(a,b)=10, E=\{(a,0),(b,1)\}$ | $d_b(a,b)=10$, yet every $h \in \mathcal{H}_{b,E}$ has $|h(a)-h(b)| = 1 < 10$ | Unconstrained $\max$ identity fails when $|E| \ge 2$ constrains difference | Constrained `T_db` |
| **CM_dir_neg** | Directed difference constraints behave like non-negative $b \ge 0$ | $X=\{a,b\}, h(b)-h(a) \le -2, h(a)-h(b) \le 1$ | Directed cycle sum $-2 + 1 = -1 < 0 \implies \mathcal{H} = \emptyset$ (impossible in $b \ge 0$ where constant functions always survive!) | Non-negative $b$ vs. signed difference constraints | Directed vs. symmetric bounds |
| **CM_basis** | Unique semantic closure $\operatorname{Cl}(S)$ implies unique / least generating basis | $X=\{0,1,2\}$; 3-cycle of equalities $e_{01}, e_{12}, e_{20}$ (costs `1, 1, 10`) | All three 2-edge trees `{e_{01},e_{12}}`, `{e_{12},e_{20}}`, `{e_{01},e_{20}}` generate the **exact same** closure $\sim = X \times X$! Incomparable irredundant bases, NO least basis, min-cost (`2`) $\neq$ arbitrary min-card (`11`)! | Unique closure $\not\Rightarrow$ unique/least basis (Inv. C) | Closure presentations |
| **CM_prop** | Iterative local propagation is complete for global consequence | $v_1, v_2, v_3 \in \{0,1\}$, $S_1=\{v_1\neq v_2\}, S_2=\{v_2\neq v_3\}, S_3=\{v_3\neq v_1\}$ | Every $S_i$ and pair $S_i \cup S_j$ is consistent; 1-variable arc propagation deletes `0` values, yet $\operatorname{Mod}(S_1\cup S_2\cup S_3)=\emptyset$! | Local closure union $\neq$ global closure (Inv. D) | Cyclic constraint networks |
| **CM_inad_nomistake** | Zero mistakes in `T_mistake` $\Rightarrow$ adequate hypothesis class | $X=\{0,1\}, Y=\{0,1\}$, truth $h^*=(0,1)$, $\mathcal{H}=\{(0,0)\}$; stream only observes $x_t = 0$ (`y_t = 0`) forever | `0` mistakes occur forever, $V_t = \{(0,0)\} \neq \emptyset$, yet $\mathcal{H}$ fails completely at untested $x = 1$! | Zero mistakes $\not\Rightarrow$ external adequacy (Inv. E) | Fallible version spaces |
| **CM_open_fail** | Open-ended candidate generation guarantees bounded mistakes or eventual truth | Stream $y_t = 1$ for all $t$; generator $G$ proposes $h_k(x) = [x < k]$ (`k=0,1,2,...`) | Every $h_k$ matches past $0..k-1$ and fails at $x=k$: **infinitely many mistakes**, never reaches constant `1`! | Open-ended generation $\not\Rightarrow$ bounded mistakes (Inv. F) | Unbounded candidate generators |
| **CM_noisy_exh** | `V_t = ∅` proves truth $\notin \mathcal{H}$ under noisy observations | $\mathcal{H}=\{h^*\}$, $h^*(a)=0$; noisy sensor glitches once to `(a, 1)` | $V_1 = \emptyset$ falsely exhausts a true hypothesis! | Exhaustion $\not\Rightarrow$ truth absent under noise | Noisy feedback |
| **CM_rw_break** | New rewrite rule matching tested terms preserves semantics | Terms over `{0,1}` with `count_01`: rule `010 → 01` preserves `count_01` on all tested strings without `0101`, fails on `0101` (`2 → 1`!) | Tested semantics preserved, unseen continuation semantics silently broken! | New independent rule $\neq$ derived rewrite consequence (Case 7) | Rewrite systems |

---

### E. Structure-Generation Matrix (Investigation B & Investigation G)

| Operation | Supplied Input | Generated Output | Admissible `Mod` Changed? | Protected Demand Changed? | Independent Assumption Added? | Operational Access Improves? | Verif. / Acq. Established? | Failure Conditions |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **1. Transitive closure ($R \mapsto R^+$)** | Relation $R$ | Transitive $R^+$ | **NO** (for transitive models) | **NO** | **NO** (conservative!) | Yes (1-step reachability) | Yes ($O(|X|^3)$ finite) | Only if $R$ was not warranted transitive! |
| **2. Equivalence closure ($R \mapsto \sim_R$)** | Equality warrants $R$ | Quotient $X/{\sim_R}$ | **NO** (`T_orbR`) | **NO** | **NO** (conservative!) | Yes (reduces $|X|$) | Yes ($O(|X|+|R|)$ BFS) | Fails if $R$ empirically invalid |
| **3. Quantitative path closure ($b \mapsto d_b$)** | Local bounds $b \ge 0$ | Pseudometric $d_b$ & $X/{\sim_0}$ | **NO** (`T_db`: $\mathcal{H}_b = \mathcal{H}_{d_b}$) | **NO** | **NO** (conservative!) | Yes (exact $O(n)$ bounds!) | Yes ($O(|X|^3)$ Floyd–Warshall) | Fails if $b$ signed with neg. cycle, or $X$ infinite (`inf`) |
| **4. Algebraic generator closure ($\langle G \rangle_{\mathcal{O}}$)** | Generators $G$, ops $\mathcal{O}$ | Generated subalgebra | **NO** (within fixed ambient) | **NO** | **NO** (closure!) | Enables `T_gen` proofs | Proof-dependent | Fails if coherence relations broken (`CM_gen_coh`) |
| **5. Semantic / logical consequence ($S \mapsto \operatorname{Cl}(S)$)** | Constraints $S$, $(\mathcal{H},\mathcal{C})$ | Closed set $\operatorname{Cl}(S)$ | **NO** (`T_cl`: $\operatorname{Mod}$ identical!) | **NO** | **NO** (conservative!) | Can speed checks (at storage cost!) | Decidable on finite $\mathcal{H},\mathcal{C}$ | Explodes to $\mathcal{C}$ if $\operatorname{Mod}(S)=\emptyset$ |
| **6. Operational congruence ($\equiv_{\mathcal{D}, C} \mapsto \equiv_{\mathcal{D}, \overline{C}}$)** | $(H,\Sigma,C,\mathcal{D})$ | Closed quotient | Preserves $\mathcal{D}$ on $\overline{C}$ | **NO** | **NO** (necessitated by $\Sigma$) | Yes (enables update $U$) | Existence proved (`T1R2`) | Fails on set-valued demands |
| **7. Local constraint propagation** | Local $\{S_i\}$ | Tightened local domains | **NO** (sound pruning) | **NO** | **NO** (conservative!) | Yes (cheap filtering) | Polynomial per pass | **Incomplete** globally on cycles (`CM_prop`) |
| **8. Independent restriction ($S \mapsto S \cup \{c\}, c \notin \operatorname{Cl}(S)$)** | $S$, new $c \notin \operatorname{Cl}(S)$ | Tighter $\operatorname{Mod}(S\cup\{c\}) \subsetneq \operatorname{Mod}(S)$ | **YES (strictly shrunk!)** | **NO** | **YES!** | May shrink search / resolve ambiguity | Needs external warrant! | Can falsely exclude true model (`CM_lang`) |
| **9. Retraction / Revision ($S \mapsto S \setminus \{c\}$ or $E \mapsto E'$)** | $S$ or $E$ | Enlarged/shifted $\operatorname{Mod}$ | **YES** | No (unless $D$ changed) | Removes prior assumption | Suspends old certs (`T8R2`) | Requires warrant audit | Can re-open previously resolved ambiguity |
| **10. Language / Definitional Extension ($\mathcal{C} \to \mathcal{C}'$)** | $\mathcal{C}$, new symbol/rule | Extended $\mathcal{C}'$ | **NO iff conservative!** **YES if non-conservative!** | Must be checked (`K18`) | **OPEN unless conservativity proved (`K22`)!** | Can unlock compact proofs/rewrites | **OPEN** without model space $\mathcal{H}$ | Covert non-conservativity (`CM_rw_break`) |

*(Note on storage vs. information: In Rows 1, 3, 5, representation size can grow from $O(|X|)$ sparse edges to $\Theta(|X|^2)$ closed pairs with **ZERO** increase in semantic information [$\operatorname{Mod}$ unchanged], while operational lookup improves from graph traversal to $O(1)$!)*

---

### F. Reusable Constructions

| Construction | Inputs | Warrants | Transformation | Output | Preservation / Closure Laws | Failure Conditions | Acquisition Status |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **C-1. Pseudometric Path Closure (`d_b`)** | Finite $X$, $b : X^2 \to \mathbb{R}_{\ge 0}$ | Soundness of local bounds $b$ | Symmetrize $s = \min(b, b^T)$, all-pairs shortest path $d_b$, quotient $X/{\sim_0}$ | Greatest pseudometric $d_b \le b$, metric $X/{\sim_0}$, exact $[h_-, h_+]$ | **`T_db`**: $\mathcal{H}_b = \mathcal{H}_{d_b}$; idempotent closure ($d_{d_b} = d_b$!) | Infinite $X$ (`inf`), signed negative cycles (`CM_dir_neg`), invalid $b$ | **Constructive $O(|X|^3)$** (Floyd–Warshall) |
| **C-2. Relation-Generated Quotient (`X/~_R`)** | $X$, $R \subseteq X \times X$ | Empirical validity of $R$-equalities | Reflexive-symmetric-transitive closure $\sim_R$ | Quotient $X/{\sim_R}$ | **`T_orbR`**: $\operatorname{Mod}(R) = \operatorname{Mod}(\sim_R)$; idempotent closure | Faulty edge in $R$ collapses distinct values | **Constructive $O(|X|+|R|)$** |
| **C-3. Semantic Closure Lattice (`Cl`)** | $(\mathcal{H}, \mathcal{C}, \models)$, $S \subseteq \mathcal{C}$ | Faithfulness of $(\mathcal{H}, \mathcal{C})$ | Compute $\operatorname{Cl}(S)$ | Closed constraint set; quotient join $[S] \vee [T] = [S \cup T]$ | **`T_cl`**: Moore closure operator + **proved join-semilattice** on $\mathcal{P}(\mathcal{C})/{\equiv_{\operatorname{Cl}}}$ | Inconsistency explosion ($\operatorname{Cl} = \mathcal{C}$); incomplete local propagation (`CM_prop`) | Executable on finite $\mathcal{H}, \mathcal{C}$ |
| **C-4. Fallible Version-Space Eliminator** | Finite $\mathcal{H}$ (`N`), observation stream | Noiseless feedback + stationarity | Maintain $V_{t+1} = \{h \in V_t : h(x_t)=y_t\}$, majority vote on binary $Y$ | Predictions + exhaustion signal $V_t = \emptyset$ | **`T_mistake`**: $\le N$ ($\le \lfloor\log_2 N\rfloor+1$ binary) mistakes without truth containment! | Noise causes false exhaustion (`CM_noisy_exh`); zero mistakes $\not\Rightarrow$ adequacy (`CM_inad_nomistake`) | **Executable $O(N)$ per step** |
| **C-5. Available-Query Conflict Cover Checker** | Finite $\mathcal{H}, D, Q_{\text{avail}}$ | Static deterministic noiseless queries | Check $\bigcup_{Q_{\text{avail}}} S(x) = \mathcal{P}_D$ | Sufficiency witness OR adaptive impossibility pair $\{h, h'\}$ | **`T_qavail`**: exact static adaptive solvability obstruction | Breaks under state-changing interventions (`CM_mut`) or noise | **Executable $O(|Q|\cdot |\mathcal{H}|^2)$** |
| **C-6. Domain-Tagged Warrant Composition** | Local warrants $\gamma_i = (\text{rule}_i, \text{Dom}_i)$ | Non-empty domain overlap $\text{Dom}_1 \cap \text{Dom}_2 \neq \emptyset$ | Compose rules on intersection domain $\text{Dom}_1 \cap \text{Dom}_2$ | Scoped composite warrant | Prevents `CM_emp_comp` domain mismatch; requires no global certifier for local closure! | Empty overlap $\text{Dom}_1 \cap \text{Dom}_2 = \emptyset$; shared bias (`CM_cons`) | Executable on explicit $\text{Dom}_i$ |

---

### G. Antibody Ledger

| ID | Invalid Inference | Counterexample | Corrected Inference | Required Premises | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **AB39** | Unrestricted $Y^X \implies$ no positive statement follows about untested $x^*$ | `CM_pos_unobs` ($h(b) \in \{0,1\}$, $h(a)=h(b) \lor h(a)\neq h(b)$) | Unrestricted $Y^X$ blocks only *nontrivial restriction strictly below $Y$* (`T_no_free_R`) | Specify exact demand being transferred | Math, Op |
| **AB40** | $\mathcal{H}_E = \emptyset \implies \mathcal{H}$ is empirically false | `CM_ref_diag` ($M_1$ bad $\mathcal{H}$ vs $M_2$ bad obs vs $M_3$ bad association) | $\mathcal{H}_E = \emptyset$ proves *deductive incompatibility* between $\mathcal{H}$ and $E$, NOT which component failed! | Separate detection from diagnosis | Math, Op, Emp |
| **AB41** | Finite behavioral determination $\implies$ finite-state bound required | `CM_nonfsa` ($0$ vs non-regular $\{0^m 1^m\}$ split by `"01"`) | State bounds are one *sufficient* finite-testing mechanism, NOT universally necessary | Distinguish sufficiency from necessity | Math, Op |
| **AB42** | Direct pairwise quantitative bounds $b(x,y)$ give exact prediction intervals | `CM_direct_b` ($b(a,b)=b(b,c)=1, b(a,c)=10 \implies [-2,2] \subsetneq [-10,10]$) | Exact intervals require **pseudometric path closure $d_b$** (`T_db`), NOT raw local bounds! | Finite $X$, non-negative $b$ | Math, Emp |
| **AB43** | Unconstrained `T_db` formula $\max |h(x)-h(y)| = d_b(x,y)$ still holds after adding observations $E$ | `CM_obs_tight` ($b(a,b)=10, E=\{(a,0),(b,1)\} \implies 1 < 10$) | Under $|E| \ge 2$, exact max is $\min(d_b(x,y), \max(h_+(x)-h_-(y), h_+(y)-h_-(x)))$ (`T_db(5)`) | Account for observation tightening | Math, Emp |
| **AB44** | Unbounded/open-ended generalization requires a completed prior hierarchy $\mathfrak{S}$ (`K21`) | `T_db`, `T_orbR`, `T_cl` (endogenous closure needs zero hierarchy!) | Separate conservative closure (`Mod` unchanged) from independent restriction; `K21` withdrawn! | Distinguish closure from selection | Math, Op |
| **AB45** | Local closure propagation ($\bigcup \operatorname{Cl}(S_i)$) finds all global consequences ($\operatorname{Cl}(\bigcup S_i)$) | `CM_prop` (3-variable XOR/inequality cycle) | Local propagation is incomplete on cyclic constraints; global closure requires joint propagation or acyclicity | Check cycle/width structure | Math, Op |
| **AB46** | Zero mistakes or bounded mistakes in `V_t` $\implies$ hypothesis adequacy / eventual correctness | `CM_inad_nomistake` (0 mistakes forever on $x=0$, wrong on $x=1$) | Bounded-mistake theorems certify bounded failure before exhaustion (`T_mistake`), NOT external adequacy! | Separate bounded failure from truth | Math, Op, Emp |
| **AB47** | Larger explicit representation $\implies$ more semantic information | `T_db` ($O(|X|)$ tree vs $\Theta(|X|^2)$ closed $d_b$ have identical $\mathcal{H}_b$!) | Separate semantic information ($\operatorname{Mod}(S)$) from storage size and operational access speed | Keep semantics, size, and access distinct | Math, Op |
| **AB48** | New definition / rewrite rule matching tested cases is conservative | `CM_rw_break` (`010 → 01` matches non-`0101` strings, breaks `0101`) | Conservativity requires proving $\operatorname{Mod}$ preservation (or exact translation), never finite testing (`K22`) | Explicit conservativity proof | Math, Op |

---

### H. Fallible-Investigation Guarantee Matrix (Investigations E & F)

*(Separating **UNCOND** = holds without truth-containment in $\mathcal{H}$, from **COND** = holds only under explicit listed premise!)*

| Mechanism | Bounded Mistakes | Bounded Refutations | Eventual Consistency | Eventual Correctness | Detects Exhaustion | Detects Inadequacy | Safe Refusal | Preserves Protected Oblig. | Transferability | Termination |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **1. Finite $\mathcal{H}$, arbitrary $h \in V_t$ (`T_mistake(1)`)** | **UNCOND** ($\le N$, noiseless) | **UNCOND** ($\le N$) | **COND** (if $V_t \neq \emptyset$) | **NO** (`CM_inad_nomistake`) | **UNCOND** ($V_t = \emptyset$) | Only if $V_t = \emptyset$ (NOT if silent!) | **YES** (at $V_t = \emptyset$) | **COND** (if $\mathcal{H}$ respects $D$) | **COND** (truth $\in \mathcal{H}$) | Only on finite stream or $V_t = \emptyset$ |
| **2. Finite $\mathcal{H}$, binary majority (`T_mistake(2)`)** | **UNCOND** ($\le \lfloor\log_2 N\rfloor + 1$) | **UNCOND** ($\le \lfloor\log_2 N\rfloor + 1$) | **COND** (if $V_t \neq \emptyset$) | **NO** | **UNCOND** | Only if $V_t = \emptyset$ | **YES** (at $V_t = \emptyset$) | **COND** | **COND** (truth $\in \mathcal{H}$) | Finite mistake count; stream can be infinite |
| **3. Open-ended generator $h_0, h_1, \dots$ (unconstrained, `CM_open_fail`)** | **NO** | **NO** | Only on past finite $E$ | **NO** | **NO** | **NO** | **NO** | **NO** | **NO** | **NO** |
| **4. Open-ended generator + explicit mistake budget $B$** | **UNCOND** ($\le B$) | **UNCOND** ($\le B$) | Past $E$ only | **NO** | Budget exhaustion (NOT $\mathcal{H}$!) | **NO** | **YES** (`BudgetUnknown`) | **COND** | **NO** | **UNCOND** (after $B$ mistakes) |
| **5. Conservative closure (`T_cl`, `T_db`, `T_orbR`)** | N/A (0 new restrictions!) | **NO** (0 eliminated!) | **UNCOND** ($\operatorname{Mod}$ preserved) | Preserves whatever held | Detects $\operatorname{Mod}(S)=\emptyset$ | **NO** (external) | Flags $\operatorname{Cl}(S)=\mathcal{C}$ | **UNCOND** (exact!) | Within $\operatorname{Cl}(S)$ only | **UNCOND** on finite $(X, \mathcal{C})$ |

---

### I. Cross-Domain Findings (Investigation K — All 7 Cases)

1. **Case 1 — Baking (Abstract Constraint Model):** Given ratio constraints `flour:water = 2:1` and `water:sugar = 1:1`, deriving `flour:sugar = 2:1` is **conservative closure** (`Mod` unchanged — exposes an implicit constraint with zero new culinary information!). By contrast, asserting "bake at $350^\circ$F works at altitude 5,000 ft" introduces an **independent empirical restriction** (`Mod` shrunk, falsifiable by kitchen outcome).
2. **Case 2 — Chemistry (Abstract Finite Reaction System):** Linear conservation of atom counts ($A \mathbf{n}_{\text{in}} = A \mathbf{n}_{\text{out}}$) generates derived linear invariants (closure of row space $\operatorname{row}(A)$ — conservative!), ruling out impossible stoichiometries (`Mod = ∅`). Yet conservation closure leaves all distinct reaction pathways inside $\ker(A)$ unresolved (isomers/catalysts require **independent kinetic restrictions**, not conservation closure!).
3. **Case 3 — Oncology (Strictly Abstract Model — Zero Clinical Claims):** Let abstract biomarker observations $E$ on patients $x_1, \dots, x_n$ be consistent with two distinct explanatory restrictions $\mathcal{H}_1$ (pathway-A dominance) and $\mathcal{H}_2$ (pathway-B + resistance regime). Both satisfy internal consistency with $E$ yet predict different response sets on an unobserved heterogeneous profile $x^*$ (`CM_lang`). Under regime shift (e.g. clonal selection changing the underlying response law), a previously consistent model fails on future records — separating consistency with past records from unobserved-case adequacy and highlighting the exact additional discriminatory evidence needed.
4. **Case 4 — Mathematical Proof (Conservativity vs. Axioms):** Deriving a theorem $T \in \operatorname{Cl}(S)$ or introducing an explicit **definitional extension** ($c_{\text{new}} := t$) increases syntactic structure while keeping the original admissible models unchanged (`Mod` preserved — conservative!). Adding an unproved axiom $P \notin \operatorname{Cl}(S)$ strictly shrinks $\operatorname{Mod}$ (non-conservative!). Conservativity is established by a **model-expansion / eliminability translation** showing every proof of an old-language formula in $\mathcal{C}'$ translates back to a proof in $\mathcal{C}$!
5. **Case 5 — Experimental Comparisons (`T_db` Applied):** Separately produced pairwise instrument differences $|h(x) - h(y)| \le b(x, y)$ generate shortest-path bounds $d_b(x, y)$, expose redundant measurements ($b(a, c) = 10 > 2 = d_b(a, c)$), detect inconsistencies with readings ($|y_i - y_j| > d_b(x_i, x_j)$), and induce zero-distance identification $X/{\sim_0}$ — **purely as mathematical closure**, while the validity of each input bound $b(x, y)$ remains an empirical commitment!
6. **Case 6 — Finite Probability Tables (`P_t`, `T11c`):** The exact distance formula $\operatorname{dist}_{\max\mathrm{TV}}(P_t, \mathcal{J}) = \max(0, \frac{t-1/2}{2})$ is **strictly a derived mathematical consequence** (`Cl(S)`) of the supplied non-negative joint-distribution constraints and TV metric — it adds **zero** new empirical assumptions and **zero** new physical ontology! Enlarging $\mathcal{J}$ to no-signalling removes the obstruction by changing the model class; quotienting outcomes conceals it (`T13R`).
7. **Case 7 — Computational Representation (Rewrite Completion vs. Semantic Drift):** Adding a derived rewrite rule (e.g., `c<e><x> → x` derived from existing monoid laws, or Knuth–Bendix critical-pair completion) is **conservative closure**: it leaves denotational semantics unchanged while improving operational normal-form execution! Adding an independent untested rule (`010 → 01`, `CM_rw_break`) agrees on tested strings yet **silently alters the semantics** on `0101`!

#### What Genuinely Survives All Seven Domains
Only **two exact structural distinctions** survived every one of the seven domains without smuggling a common ontology:
1. **Conservative Closure vs. Independent Restriction (`Mod(S') = Mod(S)` vs. `Mod(S') ⊊ Mod(S)`):** Across baking ratios, stoichiometric row-spaces, abstract multi-model uncertainty, definitional extensions in math, shortest-path comparison bounds `d_b`, the exact `P_t` distance consequence, and derived rewrite rules, exposing implicit consequences builds real operational structure with **zero** new assumptions — strictly distinct from adding an independent hypothesis that narrows admissible worlds!
2. **Inadequacy of Syntactic / Local Agreement for Global Conservativity:** Across all seven domains, local propagation (`CM_prop`), finite testing (`CM_rw_break`), and storage growth (`T_db`) never by themselves distinguish conservative derivation from covert non-conservative restriction!

---

### J. Earliest Unresolved Boundary

Auditing the entire progression — and specifically the Final Instruction's core challenge (*"An investigation can acquire additional explicit mathematical structure without acquiring additional independent information. An investigation can also introduce new assumptions while mistakenly believing that it has merely exposed existing structure"*) — pinpoints the **earliest unresolved boundary at `K22`: Conservativity Under Language and Representation Extension Without an Exhaustive External Model Space $\mathcal{H}$**:

- Inside a **fixed** supplied language $\mathcal{C}$ and **fixed** supplied interpretation space $\mathcal{H}$, `T_cl` (`Mod(S') = Mod(S)`) gives an exact mathematical separator between **building structure conservatively** (`R ↦ ~_R`, `b ↦ d_b`, `S ↦ Cl(S)`) and **imposing an independent restriction** (`c ∉ Cl(S)`).
- **However**, in every real investigation — extending a recipe vocabulary, introducing a new mathematical definition or auxiliary variable (`T7`, Case 4), proposing a new candidate model in open-ended generation (Investigation F), or completing a rewrite system with new normal-form symbols (Case 7) — the actor **does NOT hold an exhaustive external model space $\mathcal{H}$**, and routinely **extends its own constraint/representation language $\mathcal{C} \to \mathcal{C}'$**!
- Without a non-circular criterion certifying **conservativity of an extension $\mathcal{C} \to \mathcal{C}'$** (and separating it from a covertly restrictive extension) using ONLY local/internal structural and proof-theoretic resources, an actor cannot distinguish whether a newly generated representation merely exposes existing structure or secretly smuggles in an unjustified independent assumption!

---

### K. Next Investigation

**When an investigation extends its own constraint language, vocabulary, or candidate representation from $\mathcal{C}$ to $\mathcal{C}'$ without possessing an exhaustive external interpretation space $\mathcal{H}$, what minimal internal structural or proof-theoretic conditions warrant certifying that a newly generated structure, definition, or representation is *conservative* over the active obligations rather than covertly introducing an independent restriction?**

---

## Response and Prompt 5

# Foundational Investigation 007 — Review and Prompt 008

## 1. Assessment

Gemini has now withdrawn two substantial foundational overclaims:

- **K21:** The necessity of a pre-existing hierarchy of structural restrictions.
- **Assumption-free negative refutation:** The claim that finite failures independently establish which restriction is incorrect.

It has also accepted the distinction between conservative structure generation and independent restriction introduction. 

The strongest result of this round is the quantitative closure theorem, including its extension to observation-constrained comparisons.

The next question Gemini proposes is appropriate: **how can an investigation establish that an extension of its own language is conservative without enumerating all admissible interpretations?**

However, there is a substantial opportunity here that Gemini has not yet developed.

We do not necessarily need to compare completed model spaces. We may instead construct **explicit translations, elimination procedures, and locally verifiable preservation witnesses**.

That is the direction of Investigation 008.

---

# 2. Mathematical review

| Result | Subject | Verdict |
|---|---|---|
| T_qavail | Adaptive query obstruction | **ACCEPTED** |
| T_orbR | Conservative equivalence generation | **ACCEPTED** |
| T_db | Greatest bounded pseudometric | **ACCEPTED** |
| T_db(4) | Exact attainable prediction intervals | **ACCEPTED** |
| T_db(5) | Observation-constrained extremal differences | **ACCEPTED** |
| T_db(6) | Zero-distance quotient | **ACCEPTED — SCOPED** |
| T_cl | Semantic closure | **ACCEPTED** |
| T_cl(7) | Quotient join-semilattice | **ACCEPTED — STRENGTHENABLE** |
| T_mistake | Finite elimination and majority bounds | **ACCEPTED WITH CORRECTIONS** |
| T_ref_dich | Canonical single-valued refinement | **ACCEPTED** |
| CM_basis | Separation of generating-basis objectives | **INCOMPLETE** |
| CM_rw_break | Rewrite conservativity counterexample | **VALID CORE — INCORRECT SCOPE** |
| C-6 | Domain-tagged warrant composition | **REJECTED AS STATED** |
| K21 | Prior restriction hierarchy | **WITHDRAWAL ACCEPTED** |
| K22 | Conservativity under language extension | **OPEN — PARTIALLY RESOLVABLE** |

---

## 2.1 T_db — Quantitative closure is now a substantial exact result

Gemini proves that arbitrary supplied nonnegative quantitative bounds determine a greatest compatible pseudometric and that replacing the original bounds by this pseudometric preserves exactly the admissible real-valued functions. 

The central result is:

\[
\boxed{
d_b(x,y)=
\max_{h\in\mathcal H_b}|h(x)-h(y)|
}
\]

where:

\[
\mathcal H_b=
\left\{
h:X\to\mathbb R:
|h(u)-h(v)|\leq b(u,v)
\right\}.
\]

This establishes two complementary constructions:

\[
b\longmapsto d_b\longmapsto\mathcal H_b
\]

and:

\[
\mathcal H_b\longmapsto d_b.
\]

The closed quantitative structure can be reconstructed from the admissible scalar comparisons.

### New strengthening — Exact equivalence of quantitative presentations

Let \(b_1,b_2\) be two nonnegative bound presentations on the same finite \(X\).

Then:

\[
\boxed{
\mathcal H_{b_1}=\mathcal H_{b_2}
\iff
d_{b_1}=d_{b_2}.
}
\]

**PROOF.**

If the admissible function families agree, their extremal differences agree:

\[
d_{b_1}(x,y)
=
\max_{h\in\mathcal H_{b_1}}|h(x)-h(y)|
=
\max_{h\in\mathcal H_{b_2}}|h(x)-h(y)|
=
d_{b_2}(x,y).
\]

Conversely, equality of the closed pseudometrics implies equality of their Lipschitz function families, which are exactly the original admissible families.

This gives a canonical semantic normal form for this particular class of quantitative presentations.

### Relevance to LFI

Different comparison presentations can contain different numbers of edges, redundant constraints and intermediate calculations while generating exactly the same admissible behavior.

Their closed pseudometric provides a canonical representative of that equivalence class.

However:

\[
\text{Canonical semantic normal form}
\neq
\text{Minimum-storage presentation}.
\]

A sparse graph may be a much cheaper representation of the same pseudometric.

---

## 2.2 T_cl — The quotient is stronger than a join-semilattice

Gemini correctly establishes the semantic closure laws and the well-defined quotient join:

\[
[S]\vee[T]=[S\cup T].
\]

Its proof establishes a join-semilattice, although the quotient is also described as a lattice. 

We can complete the stronger result.

Let:

\[
\operatorname{Fix}(\operatorname{Cl})
=
\{S\subseteq\mathcal C:\operatorname{Cl}(S)=S\}.
\]

For any family of closed constraint sets \(S_i\), define:

\[
\bigwedge_i S_i=\bigcap_i S_i
\]

and:

\[
\bigvee_i S_i=
\operatorname{Cl}\left(\bigcup_i S_i\right).
\]

### Theorem — Complete closure lattice

\[
\boxed{
\operatorname{Fix}(\operatorname{Cl})
\text{ is a complete lattice}.
}
\]

**PROOF.**

For every \(i\),

\[
\bigcap_j S_j\subseteq S_i.
\]

By monotonicity,

\[
\operatorname{Cl}\left(\bigcap_j S_j\right)
\subseteq
\operatorname{Cl}(S_i)=S_i.
\]

Consequently,

\[
\operatorname{Cl}\left(\bigcap_j S_j\right)
\subseteq\bigcap_i S_i.
\]

Extensivity gives the reverse inclusion.

The join follows directly from monotonicity, extensivity and idempotence.

Thus:

\[
\mathcal P(\mathcal C)/{\equiv_{\operatorname{Cl}}}
\cong
\operatorname{Fix}(\operatorname{Cl}).
\]

**PROVED.**

### Important qualification

The meet is generally not:

\[
[S]\wedge[T]=[S\cap T].
\]

Instead:

\[
[S]\wedge[T]
=
[\operatorname{Cl}(S)\cap\operatorname{Cl}(T)].
\]

Raw intersection need not respect equivalence of presentations.

For example, suppose two distinct constraints \(p,q\) have identical satisfaction conditions but are not universally satisfied.

Then:

\[
[\{p\}]=[\{q\}].
\]

Yet:

\[
\{p\}\cap\{p\}=\{p\},
\]

while:

\[
\{q\}\cap\{p\}=\varnothing.
\]

These intersections need not have the same closure.

This is another example of an operation on presentations failing to descend automatically to an operation on their semantic equivalence classes.

---

## 2.3 Inconsistency cannot always be detected from maximal closure

Gemini correctly proves:

\[
\operatorname{Mod}(S)=\varnothing
\Rightarrow
\operatorname{Cl}(S)=\mathcal C.
\]

However, its guarantee matrix suggests that maximal closure can serve as an inconsistency signal. 

The converse does not hold generally.

### Countermodel

Let:

\[
\mathcal H=\{h\},
\qquad
\mathcal C=\{c\},
\]

with:

\[
h\models c.
\]

Take:

\[
S=\varnothing.
\]

Then:

\[
\operatorname{Cl}(S)=\mathcal C,
\]

but:

\[
\operatorname{Mod}(S)=\{h\}\neq\varnothing.
\]

Therefore:

\[
\boxed{
\operatorname{Cl}(S)=\mathcal C
\not\Rightarrow
\operatorname{Mod}(S)=\varnothing.
}
\]

### Exact condition

The equivalence

\[
\operatorname{Cl}(S)=\mathcal C
\iff
\operatorname{Mod}(S)=\varnothing
\]

holds for every \(S\) precisely when:

\[
\operatorname{Mod}(\mathcal C)=\varnothing.
\]

A distinguished unsatisfiable constraint \(\bot\) is sufficient, but not necessary.

This matters for an investigative engine: reaching the maximal closed state is not automatically evidence of contradiction.

---

## 2.4 T_mistake — Correct theorem, incorrect interpretation

The mistake bounds are valid:

\[
M_{\mathrm{arbitrary}}\leq N
\]

and:

\[
M_{\mathrm{majority}}
\leq
\lfloor\log_2N\rfloor+1
\]

before exhaustion.

With persistent compatibility, the bounds improve as stated. 

However, **stationarity and noiselessness are not necessary for the combinatorial counting theorem itself.**

The proof requires only:

1. A finite initial candidate family.
2. Permanent elimination.
3. At least one elimination on every counted mistake.
4. No replenishment of the candidate family.

Even arbitrary contradictory feedback satisfies the counting argument.

Noise and regime changes affect what elimination means, not whether the candidate count decreases.

### Required separation

| Guarantee | Required premise |
|---|---|
| Bounded recorded mistakes | Monotone finite elimination |
| Exhaustion detection | Accessible candidate register |
| Exclusion of the true model | Sound observations and associations |
| Persistent true candidate | Truth containment and compatible feedback |
| Correct future prediction | Additional determination or transfer warrant |

There is another error in the guarantee matrix: logarithmically many majority mistakes do not imply logarithmically many individual candidate refutations.

A single majority mistake can eliminate hundreds of candidates.

The number of distinct eliminated candidates remains bounded by \(N\), not by \(\log_2N\).

---

## 2.5 CM_basis — The example does not establish the requested separation

Gemini uses a triangle with edge costs \(1,1,10\) to demonstrate nonunique generating bases. 

The example establishes:

- Multiple incomparable irredundant bases.
- No least basis.
- Different costs among minimum-cardinality bases.

It does not establish that minimum-cost and minimum-cardinality objectives have disjoint optimizers.

### Correct countermodel

Let the interpretation space be:

\[
\mathcal H=\{0,1\}^2.
\]

Supply three constraints:

\[
a:(x=0\land y=0),
\]

\[
b:(x=0),
\]

\[
c:(y=0).
\]

Assign costs:

\[
w(a)=10,\qquad w(b)=w(c)=1.
\]

Then:

\[
\operatorname{Mod}(\{a\})
=
\operatorname{Mod}(\{b,c\})
=
\{(0,0)\}.
\]

But:

| Basis | Cardinality | Cost |
|---|---:|---:|
| \(\{a\}\) | 1 | 10 |
| \(\{b,c\}\) | 2 | 2 |

The minimum-cardinality basis and minimum-cost basis are genuinely different.

This distinction is essential when choosing between compact mathematical presentations, inexpensive verification and efficient executable representations.

---

## 2.6 C-6 — Warrant composition is still incorrect

Gemini proposes composing domain-tagged warrants on the intersection of their applicability domains. 

For sequential transformations, this is generally wrong.

Let:

\[
f:D_f\to Y,
\]

\[
g:D_g\to Z,
\qquad D_g\subseteq Y.
\]

Then the domain of their composite is:

\[
\boxed{
D_{g\circ f}
=
D_f\cap f^{-1}(D_g).
}
\]

It is not generally \(D_f\cap D_g\).

### Counterexample 1 — Disjoint domains, valid composition

Let:

\[
f:\{0\}\to\{1\},\quad f(0)=1,
\]

\[
g:\{1\}\to\{2\},\quad g(1)=2.
\]

Then:

\[
D_f\cap D_g=\varnothing,
\]

but:

\[
(g\circ f)(0)=2.
\]

### Counterexample 2 — Overlapping domains, invalid composition

Let:

\[
f:\{0\}\to\{1\},\quad f(0)=1,
\]

\[
g:\{0\}\to\{2\},\quad g(0)=2.
\]

Then:

\[
D_f\cap D_g=\{0\},
\]

but \(g\circ f\) is nowhere defined.

**Nonempty domain overlap is neither necessary nor sufficient for sequential composition.**

For partial functions, the correct domain formula supports associative composition. Empirical legitimacy of the composed warrants remains a separate question.

---

## 2.7 CM_rw_break — Contextual preservation must be distinguished from isolated preservation

Gemini's rewrite rule is:

\[
010\longrightarrow01.
\]

The isolated expressions satisfy:

\[
\#_{01}(010)=\#_{01}(01)=1.
\]

However, appending \(1\) gives:

\[
\#_{01}(0101)=2,
\]

while:

\[
\#_{01}(011)=1.
\]

The counterexample is valid.

But Gemini claims the rule preserves the count on all strings without the substring `0101`. 

That stronger claim depends on whether a single rewrite or repeated rewriting is intended.

For example:

\[
01001\longrightarrow0101\longrightarrow011.
\]

The original string contains no `0101`, but repeated rewriting changes the count from \(2\) to \(1\).

The corrected lesson is:

\[
\boxed{
d(l)=d(r)
\not\Rightarrow
\forall u,v,\ d(ulv)=d(urv).
}
\]

For context-independent rewriting, the relevant equivalence is a **two-sided congruence**, not merely equality of isolated outputs or right-continuation equivalence.

This is directly relevant to a symbolic intermediate representation.

---

# 3. The next major mathematical construction

Gemini identifies conservativity under language extension as K22, the unresolved boundary. Pasted text(20261228-192022).txt

We can already resolve part of that problem without enumerating model spaces.

## 3.1 Conservativity through expansion and reduct

Let:

- \(T\) be a theory in language \(L\).
- \(T'\) be a theory in an extended language \(L'\).
- \(r\) be a reduct operation forgetting the additional structure.

Suppose:

\[
r:\operatorname{Mod}(T')\to\operatorname{Mod}(T).
\]

This establishes that every extended model reduces to an original model.

It does not establish that every original model survives the extension.

Now supply an expansion operation:

\[
e:\operatorname{Mod}(T)\to\operatorname{Mod}(T')
\]

satisfying:

\[
r\circ e=\operatorname{id}.
\]

Then:

\[
\boxed{
r(\operatorname{Mod}(T'))=\operatorname{Mod}(T).
}
\]

**PROOF.**

The reduct condition gives:

\[
r(\operatorname{Mod}(T'))\subseteq\operatorname{Mod}(T).
\]

For every \(M\in\operatorname{Mod}(T)\),

\[
e(M)\in\operatorname{Mod}(T')
\]

and:

\[
r(e(M))=M.
\]

Hence every original model lies in the image of \(r\).

The two inclusions establish equality.

### Why this matters

The actor need not enumerate every model.

It can establish conservativity by constructing a **uniform expansion witness** and proving the reduct law.

The proof carries the universal guarantee.

This is the same distinction we previously established between finite testing and structural transfer.

---

## 3.2 Conservative extension does not require unique expansion

Consider a language containing a Boolean variable \(x\).

Extend it with another Boolean variable \(z\), subject to no new restriction.

Every original assignment extends to two assignments:

| Original \(x\) | Possible expansions |
|---|---|
| 0 | \((0,0),(0,1)\) |
| 1 | \((1,0),(1,1)\) |

The extension is conservative over the original language.

Nevertheless, the new variable is not determined by the original model.

Therefore:

\[
\boxed{
\text{Conservativity}
\not\Rightarrow
\text{Unique expansion}.
}
\]

Now impose:

\[
z=\neg x.
\]

Every original assignment has exactly one expansion.

This is a stronger extension property.

Finally, impose:

\[
z=\neg x,\qquad z=0.
\]

Only \(x=1\) survives.

This extension is restrictive.

We now have three distinct cases:

| Extension | Original models preserved? | New structure determined? |
|---|---|---|
| Free auxiliary variable | Yes | No |
| Explicit definition | Yes | Yes |
| Restrictive extension | No | Possibly |

This distinction is fundamental for deciding whether a newly introduced mathematical object is merely auxiliary, derived or an independent commitment.

---

## 3.3 Proof-theoretic conservativity

There is a second route that does not require a supplied semantic model space.

Suppose:

\[
T\vdash_L\varphi
\]

denotes derivability in the original proof system, and:

\[
T'\vdash_{L'}\varphi
\]

denotes derivability in the extended system.

If there exists a proof transformation:

\[
E:\operatorname{Proof}_{T'}(\varphi)
\longrightarrow
\operatorname{Proof}_{T}(\varphi)
\]

for every original-language formula \(\varphi\), then:

\[
\boxed{
T'\vdash_{L'}\varphi
\Rightarrow
T\vdash_L\varphi.
}
\]

If original proofs also embed into the extended system, we obtain:

\[
\boxed{
T'\vdash_{L'}\varphi
\iff
T\vdash_L\varphi.
}
\]

This establishes proof-theoretic conservativity directly.

No model enumeration is required.

However, the following distinctions remain:

- Existence of a proof translation.
- Computability of the translation.
- Availability of the translation to the actor.
- Verification cost.
- Proof-size growth.
- Preservation of executable behavior.
- Empirical legitimacy of the original theory.

The translation solves one specific preservation problem. It does not solve every investigative problem.

---

# 4. Updated cumulative ledger

| ID | Result | Status |
|---|---|---|
| F088 | Quantitative closure reconstructible from admissible scalar functions | **PROVED** |
| F089 | Equality of closed pseudometrics characterizes equivalent bound presentations | **PROVED** |
| F090 | Exact observation-constrained extremal differences | **PROVED** |
| F091 | Closed constraint sets form a complete lattice | **PROVED** |
| F092 | Raw presentation intersection need not descend to the semantic quotient | **PROVED** |
| F093 | Maximal closure need not imply inconsistency | **PROVED** |
| F094 | Exact condition for maximal closure to characterize inconsistency | **PROVED** |
| F095 | Finite elimination bounds do not require stationary feedback | **PROVED** |
| F096 | Majority mistake bounds do not bound individual refutations logarithmically | **PROVED** |
| F097 | Minimum-cardinality and minimum-cost generating bases can differ | **PROVED** |
| F098 | Sequential applicability domains compose by inverse image | **PROVED** |
| F099 | Domain overlap is neither necessary nor sufficient for sequential composition | **PROVED** |
| F100 | Isolated output preservation does not imply contextual rewrite preservation | **PROVED** |
| F101 | Reduct plus uniform expansion establishes model conservativity | **PROVED** |
| F102 | Conservative extensions need not have unique expansions | **PROVED** |
| F103 | Proof elimination establishes proof-theoretic conservativity | **PROVED** |
| F104 | Conservativity can be certified without model enumeration | **PROVED — CONDITIONAL** |
| F105 | General acquisition of conservativity witnesses | **OPEN** |
| F106 | Least sufficient language under extensible protected demands | **OPEN** |

---

# 5. Prompt 008

# FOUNDATIONAL INVESTIGATION 008

## Conservative extension, elimination witnesses, contextual equivalence, and the generation of mathematical language

### SYSTEM INSTRUCTIONS

You are an independent mathematical interlocutor participating in a sustained foundational investigation into mathematics, representation, computation, and knowledge.

Your responsibility is to discover exact mathematical structure, eliminate unnecessary commitments, and expose unjustified conclusions.

Do not defend earlier results merely because they belong to the developing investigation.

Do not assume a unique foundation exists.

Do not assume every phenomenon shares a common ontology.

Do not assume that an investigator possesses a completed model space.

Do not assume that introducing new mathematical language necessarily introduces independent information.

Do not assume that every conservative extension is definitional.

Do not assume that every definition is conservative.

Do not assume that semantic preservation guarantees operational preservation.

Do not assume that a verified transformation is automatically discoverable.

Use the evidentiary classifications:

- SUPPLIED
- ASSUMED
- DEFINED
- DERIVED
- PROVED
- CHECKED
- CONJECTURED
- OPEN
- WITHDRAWN

Every theorem must expose its premises.

Every minimality result must identify its comparison relation.

Every complexity result must identify its computational model.

Every conservativity result must identify precisely what is preserved and what is forgotten.

Distinguish:

- Model conservativity.
- Proof-theoretic conservativity.
- Demand-relative conservativity.
- Operational conservativity.
- Definitional extension.
- Unique expansion.
- Arbitrary auxiliary structure.
- Independent restriction.
- Representation equivalence.
- Contextual equivalence.
- Elimination.
- Reconstruction.
- Verification.
- Acquisition.
- Empirical applicability.

Do not introduce a privileged observer, global certifier, completed hypothesis universe, common underlying carrier, persistent target identity, or universally sufficient language without accounting for that commitment.

Do not produce a literature survey.

Do not produce an implementation architecture.

Prefer exact finite constructions, complete proofs, explicit countermodels, and executable mathematical procedures where possible.

Do not manufacture closure.

---

# PART I — REQUIRED CORRECTIONS TO INVESTIGATION 007

## Correction 1 — Canonical quantitative presentations

Your T_db theorem establishes:

\[
d_b(x,y)=\max_{h\in\mathcal H_b}|h(x)-h(y)|.
\]

For two nonnegative quantitative bound presentations \(b_1,b_2\) on the same finite \(X\), prove or refute:

\[
\mathcal H_{b_1}=\mathcal H_{b_2}
\iff
d_{b_1}=d_{b_2}.
\]

Investigate the induced equivalence classes of quantitative presentations.

Distinguish:

- Canonical semantic representative.
- Minimum-storage presentation.
- Irredundant generating graph.
- Minimum-cost generating graph.
- Cheapest verification procedure.

Do not identify these objectives.

## Correction 2 — Complete closure lattice

Your T_cl theorem establishes a quotient join-semilattice.

Strengthen it by investigating:

\[
\operatorname{Fix}(\operatorname{Cl})
=
\{S:\operatorname{Cl}(S)=S\}.
\]

Prove or refute that this is a complete lattice with:

\[
\bigwedge_i S_i=\bigcap_iS_i,
\]

\[
\bigvee_iS_i=
\operatorname{Cl}\left(\bigcup_iS_i\right).
\]

Determine whether raw presentation intersection descends to:

\[
\mathcal P(\mathcal C)/{\equiv_{\operatorname{Cl}}}.
\]

Construct a counterexample when it does not.

Identify the correct meet operation on equivalence classes.

## Correction 3 — Maximal closure is not necessarily inconsistency

The implication:

\[
\operatorname{Mod}(S)=\varnothing
\Rightarrow
\operatorname{Cl}(S)=\mathcal C
\]

is valid.

The converse is not generally valid.

Consider:

\[
\mathcal H=\{h\},\quad
\mathcal C=\{c\},\quad h\models c.
\]

Then:

\[
\operatorname{Cl}(\varnothing)=\mathcal C
\]

but:

\[
\operatorname{Mod}(\varnothing)\neq\varnothing.
\]

Prove or refute that:

\[
\forall S,\ 
\operatorname{Cl}(S)=\mathcal C
\iff
\operatorname{Mod}(S)=\varnothing
\]

holds precisely when:

\[
\operatorname{Mod}(\mathcal C)=\varnothing.
\]

Repair the inconsistency-detection claims in the previous guarantee matrix.

## Correction 4 — Separate mistake counting from empirical interpretation

The finite elimination and majority mistake bounds depend on monotone candidate elimination.

They do not intrinsically require stationary or noiseless feedback.

Distinguish:

1. Recorded mistake counting.
2. Permanent candidate elimination.
3. Individual candidate refutations.
4. Elimination rounds.
5. Sound exclusion of a target behavior.
6. Eventual predictive correctness.
7. External hypothesis adequacy.

Prove the counting theorem for arbitrary feedback sequences.

Identify which additional premises are needed for its empirical interpretation.

Correct the claim that logarithmically many majority mistakes imply logarithmically many individual candidate refutations.

## Correction 5 — Generating-basis objectives

Your previous triangle example establishes differing costs among minimum-cardinality bases.

It does not establish that minimum-cardinality and minimum-cost bases must differ.

Use:

\[
\mathcal H=\{0,1\}^2,
\]

with constraints:

\[
a:(x=0\land y=0),
\]

\[
b:(x=0),
\]

\[
c:(y=0),
\]

and costs:

\[
w(a)=10,\quad w(b)=w(c)=1.
\]

Verify that:

\[
\operatorname{Mod}(\{a\})
=
\operatorname{Mod}(\{b,c\}),
\]

while the cardinality and cost objectives select different bases.

Investigate whether any universal ordering of representation quality survives without supplied objectives.

## Correction 6 — Domain-tagged warrant composition

Withdraw C-6 as previously stated.

For partial transformations:

\[
f:D_f\to Y,
\]

\[
g:D_g\to Z,\qquad D_g\subseteq Y,
\]

the correct composition domain is:

\[
D_{g\circ f}=D_f\cap f^{-1}(D_g).
\]

Prove the relevant associativity and identity laws.

Construct examples showing:

- Disjoint applicability domains with valid composition.
- Overlapping applicability domains with invalid composition.
- Nonempty formal composition with invalid empirical warrant.
- Valid composition whose verification exceeds available resources.

Distinguish simultaneous applicability from sequential applicability.

Extend the analysis to relational transformations where possible.

## Correction 7 — Contextual rewrite preservation

For:

\[
d(w)=\#_{01}(w),
\]

the rewrite:

\[
010\to01
\]

preserves the isolated output but fails under right continuation.

Furthermore, repeated rewriting can change the demand even when the original string does not contain `0101`:

\[
01001\to0101\to011.
\]

Correct the previous scope claim.

Distinguish:

- Isolated expression equality.
- Right-context preservation.
- Left-context preservation.
- Two-sided contextual preservation.
- Single-step rewriting.
- Repeated rewriting.
- Semantic equivalence.
- Operational equivalence.

Do not assume termination or confluence.

---

# PART II — CENTRAL FOUNDATIONAL QUESTION

**What minimal structural, proof-theoretic, or operational witnesses allow an investigation to extend its own language while certifying that it has preserved its existing obligations, without requiring enumeration of a completed interpretation space?**

Investigate whether legitimate language generation can be characterized through:

- Expansion.
- Reduct.
- Elimination.
- Translation.
- Contextual preservation.
- Local proof checking.
- Demand-relative coverage.

Determine which of these commitments are genuinely necessary and which are merely sufficient constructions.

Do not assume that a single universal conservativity criterion exists.

---

# PART III — REQUIRED INVESTIGATIONS

## Investigation A — Expansion and reduct

Let \(T\) be a supplied theory or constraint system in language \(L\).

Let \(T'\) be an extension in language \(L'\).

Suppose a reduct operation:

\[
r:\operatorname{Mod}(T')\to\operatorname{Mod}(T)
\]

forgets the additional structure.

Suppose an expansion operation:

\[
e:\operatorname{Mod}(T)\to\operatorname{Mod}(T')
\]

satisfies:

\[
r\circ e=\operatorname{id}.
\]

Prove or refute:

\[
r(\operatorname{Mod}(T'))=\operatorname{Mod}(T).
\]

Investigate the distinction between:

1. Existence of an expansion for every original model.
2. Existence of a uniform expansion function.
3. Computability of the expansion function.
4. Unique expansion.
5. Explicit definability of the added structure.
6. Preservation of protected demands.
7. Preservation of available operations.

Determine which implications require choice.

Construct examples where model conservativity holds but no supplied effective expansion procedure is available.

Distinguish the mathematical existence of a section from its operational acquisition.

---

## Investigation B — Auxiliary structure versus independent restriction

Begin with a Boolean variable \(x\).

Consider three extensions:

1. Introduce a free Boolean variable \(z\).
2. Introduce \(z=\neg x\).
3. Introduce \(z=\neg x\) together with \(z=0\).

Determine exactly which original assignments survive each extension.

Generalize the distinction between:

- Free auxiliary structure.
- Determined auxiliary structure.
- Explicit definition.
- Implicit definition.
- Independent restriction.
- Inconsistent extension.

Construct examples of conservative extensions with multiple expansions.

Construct examples of unique expansions that require additional existence premises.

Investigate whether unique expansion implies explicit definability under the supplied language.

Do not invoke a general definability theorem without stating its exact logical assumptions.

---

## Investigation C — Proof-theoretic conservativity without model enumeration

Let \(T\vdash_L\varphi\) denote original derivability.

Let \(T'\vdash_{L'}\varphi\) denote extended derivability.

Suppose there exists a transformation:

\[
E:\operatorname{Proof}_{T'}(\varphi)
\to
\operatorname{Proof}_T(\varphi)
\]

for every original-language formula \(\varphi\).

Investigate:

\[
T'\vdash_{L'}\varphi
\Rightarrow
T\vdash_L\varphi.
\]

Add a proof embedding in the opposite direction.

Determine the resulting equivalence.

Distinguish:

- Existence of an original proof.
- Uniform proof elimination.
- Computable proof elimination.
- Efficient proof elimination.
- Local verification of an elimination witness.
- Preservation of proof identity.
- Preservation of proof provenance.

Construct examples where an extension is conservative but dramatically shortens proofs.

Construct examples where eliminating auxiliary structure causes exponential representation growth.

Use explicit size measures.

Do not identify conservativity with computational efficiency.

---

## Investigation D — Model conservativity versus consequence conservativity

Define model conservativity by:

\[
r(\operatorname{Mod}(T'))=\operatorname{Mod}(T).
\]

Define old-language consequence conservativity by:

\[
T'\models\varphi
\iff
T\models\varphi
\]

for every original-language formula \(\varphi\).

Investigate the implications between these properties.

Construct finite examples where:

1. Model conservativity implies consequence conservativity.
2. Consequence conservativity holds although some original models have no expansion.
3. A restricted protected language cannot detect an eliminated model.
4. Enlarging the protected language exposes the restriction.
5. A proof-theoretic equivalence fails to preserve a supplied external semantics.

Identify the expressive completeness or separation conditions needed for converse implications.

Do not assume that the original language distinguishes every admissible interpretation.

Investigate demand-relative conservativity as a potentially weaker and more useful property.

---

## Investigation E — Elimination and reconstruction of auxiliary variables

Consider a finite relation:

\[
R\subseteq X\times Z.
\]

Define the projected admissible set:

\[
P=\{x\in X:\exists z\in Z,\ (x,z)\in R\}.
\]

Investigate:

- Existential elimination.
- Universal elimination.
- Witness reconstruction.
- Unique witness reconstruction.
- Partial reconstruction.
- Reconstruction under additional observations.
- Reconstruction under resource bounds.

Distinguish preserving the projected admissible set from preserving the relation \(R\).

Construct examples where:

1. Eliminating auxiliary variables preserves every original demand.
2. Elimination loses witness provenance.
3. Elimination preserves solvability but destroys efficient reconstruction.
4. Auxiliary variables compress a constraint presentation.
5. Eliminating auxiliary variables causes exponential growth.
6. A new demand requires previously eliminated auxiliary information.

Determine when eliminated structure can be reconstructed from the retained presentation.

Do not assume that existential elimination supplies a witness.

---

## Investigation F — Contextual equivalence and substitution

Let \(A\) be a supplied expression algebra or partial expression system.

Let \(\mathcal K\) be a supplied family of admissible contexts.

Let \(d:A\to Y\) be a protected demand.

Define:

\[
a\equiv_{\mathcal K,d}b
\iff
\forall K\in\mathcal K,\ d(K[a])=d(K[b]).
\]

Handle partial contexts explicitly.

Investigate conditions under which this relation is:

- Reflexive.
- Symmetric.
- Transitive.
- Compatible with the supplied operations.
- A congruence.
- The coarsest adequate congruence.

Construct examples where:

- Isolated equality fails under substitution.
- Right-context equivalence fails under left substitution.
- A restricted context family fails to generate a congruence.
- Closing the context family restores compatibility.
- Two-sided contextual equivalence preserves rewriting.
- Contextual equivalence does not preserve cost or termination.

Determine the additional conditions needed for a quotient expression algebra to be well-defined.

Do not assume a completed universal context language.

---

## Investigation G — Conservative rewrite extension

Let \(R\) be a supplied rewrite system and \(R'\supseteq R\) an extension.

Distinguish:

1. Preservation of generated equational theory.
2. Preservation of reachable expressions.
3. Preservation of normal forms.
4. Preservation of termination.
5. Preservation of confluence.
6. Preservation of evaluation cost.
7. Preservation of proof certificates.
8. Preservation of protected observations.

Investigate whether adding a rewrite rule already derivable in the original equational theory preserves each property.

Construct exact counterexamples.

In particular, determine whether adding a semantically valid reverse rewrite can destroy termination.

Investigate conservative completion procedures.

Distinguish a completed rewrite system from a completion procedure that may fail to terminate.

Do not assume that critical-pair resolution automatically improves execution.

---

## Investigation H — Local certificates for conservative extension

Suppose an actor receives a proposed extension consisting of finitely many new symbols, constraints, or rewrite rules.

Investigate whether conservativity can be certified by local witnesses such as:

- Explicit definitions.
- Substitution procedures.
- Expansion constructors.
- Reduct maps.
- Proof transformations.
- Simulation relations.
- Contextual equivalence proofs.
- Verified elimination rules.

For each witness determine:

1. What must be supplied.
2. What can be checked locally.
3. What universal property follows.
4. What cannot be inferred.
5. Whether witness acquisition is established.
6. Whether the witness composes with another extension.
7. Whether verification requires access to the original model space.

Construct a finite certificate format mathematically, not as a software architecture.

Determine whether a finite certificate can establish conservativity over infinitely many expressions or models.

Identify the structural proof carrying the universal guarantee.

---

## Investigation I — Composition of language extensions

Consider:

\[
L_0\longrightarrow L_1\longrightarrow L_2.
\]

Suppose each extension has a reduct and an expansion witness.

Investigate composition of these witnesses.

Prove or refute that model-conservative extensions compose.

Investigate proof-theoretic conservativity under composition.

Then introduce changing protected demand sets:

\[
D_0,\ D_1,\ D_2.
\]

Determine when demand-relative conservativity composes.

Construct counterexamples involving:

- Mismatched protected obligations.
- Incompatible applicability domains.
- Missing translation coverage.
- Loss of proof provenance.
- Resource growth.
- Extensions individually conservative over different fragments but jointly restrictive.

Distinguish sequential conservativity from joint conservativity of independently constructed extensions.

In particular, investigate two extensions of the same base theory whose union is nonconservative.

---

## Investigation J — Least sufficient language

Let \(L\) be a supplied language with protected demands \(D\).

Consider sublanguages or alternative presentations capable of expressing and resolving those demands.

Investigate:

- Expressive sufficiency.
- Proof sufficiency.
- Operational sufficiency.
- Certificate sufficiency.
- Resource-bounded sufficiency.
- Transfer sufficiency.

Determine whether a least sufficient sublanguage exists.

Distinguish:

- Inclusion-minimal.
- Minimum-cardinality.
- Least.
- Minimum-cost.
- Canonical normal form.
- Operationally preferred.

Construct examples with:

1. A unique least sufficient sublanguage.
2. Multiple incomparable sufficient sublanguages.
3. No least sufficient sublanguage.
4. A smaller language requiring substantially larger proofs.
5. A larger language enabling cheaper verification.
6. Two languages equally sufficient for present demands but different for future demands.

Investigate whether an actor can discover a sufficient language without enumerating every candidate language.

Separate existence, verification, and discovery.

Do not assume that the candidate language universe is completed.

---

## Investigation K — Generation of new mathematical structure

Reconsider the following transformations:

\[
R\longmapsto\sim_R,
\]

\[
b\longmapsto d_b,
\]

\[
S\longmapsto\operatorname{Cl}(S).
\]

Determine whether each can be expressed as a conservative extension followed by elimination or quotienting.

For every construction identify:

- Original language.
- Extended language.
- New symbols or operations.
- Original protected obligations.
- Expansion witness.
- Reduct witness.
- Elimination procedure.
- Newly available operations.
- Additional independent commitments, if any.

Investigate whether these constructions share a mathematically exact common pattern.

Do not claim they are instances of one universal algebra merely because each has a preservation theorem.

Determine whether introducing an equivalence class, a pseudometric, or a closed constraint set creates a new object, exposes an existing relation, or depends on the chosen interpretation of objecthood.

Separate formal construction from ontological assertion.

---

## Investigation L — Cross-domain tests

Test only constructions that survive the preceding investigations.

### Case 1 — Baking

Introduce auxiliary recipe quantities and derived ratios.

Determine whether the new quantities are:

- Explicitly determined.
- Freely selectable.
- Restrictive.
- Empirically calibrated.

Construct a conservative reformulation of an abstract recipe.

Construct a nonconservative adaptation that silently introduces a new physical assumption.

### Case 2 — Chemistry

Introduce auxiliary variables for a finite stoichiometric constraint system.

Investigate elimination and reconstruction.

Distinguish conservation-equivalent representations from restrictions on reaction behavior.

Do not infer actual chemical mechanisms from abstract constraints.

### Case 3 — Oncology

Use a strictly abstract finite observation model.

Introduce a new latent variable or candidate explanatory feature.

Determine whether its introduction:

- Preserves the original observable possibilities.
- Restricts the observable possibilities.
- Produces multiple observationally indistinguishable expansions.
- Requires additional discriminatory evidence.

Distinguish observable conservativity from explanatory adequacy.

Do not provide clinical recommendations or infer medical mechanisms.

### Case 4 — Mathematical proof

Introduce a new defined symbol into a small formal theory.

Supply an explicit elimination translation.

Then introduce an additional axiom involving that symbol.

Determine whether the extension remains conservative.

Compare proof length before and after elimination.

### Case 5 — Experimental comparisons

Begin with separately produced local records and supplied comparison constraints.

Introduce their closed quantitative structure.

Determine whether all original admissible comparisons are preserved.

Investigate whether additional geometric assertions restrict the original model.

Do not assume a physical metric or common physical container.

### Case 6 — Finite probability tables and quantum representation

Use:

\[
P_t(a,b\mid x,y)
=
\frac{1+ab(-1)^{xy}t}{4}.
\]

Investigate the introduction of auxiliary variables, alternative probability representations, and additional constraints.

Distinguish:

- Conservative reformulation of a probability table.
- Existence of a joint representation.
- Enlargement of the admissible model class.
- Elimination of an auxiliary representation.
- Preservation of observable probabilities.
- Preservation of the original obstruction.

Do not assume Hilbert-space structure unless explicitly supplied.

Do not infer physical ontology from representational equivalence.

### Case 7 — Computational representation

Consider a finite expression language and verified rewrite rules.

Introduce auxiliary symbols, derived operations, and a proposed intermediate representation.

Determine whether each introduction is:

- Semantically conservative.
- Contextually conservative.
- Operationally conservative.
- Proof-conservative.
- Resource-conservative.

Construct explicit examples where these properties diverge.

Investigate elimination back into the original language.

Do not assume the intermediate representation is canonical or least.

---

# PART IV — ADVERSARIAL REVIEW

Perform three independent passes.

## Reviewer

Identify the strongest exact results.

For every result expose:

- Original language.
- Extended language.
- Protected obligations.
- Supplied structure.
- Generated structure.
- Translation witnesses.
- Preservation theorem.
- Verification procedure.
- Acquisition status.
- Remaining commitments.

## Adversary

Attempt to refute every substantial claim.

Search specifically for:

- Hidden completed model spaces.
- Hidden completed language spaces.
- Hidden universal context families.
- Hidden choice principles.
- Hidden existence assumptions.
- Hidden unique-expansion assumptions.
- Hidden definability assumptions.
- Hidden proof-system completeness.
- Hidden semantic faithfulness.
- Hidden global certifiers.
- Hidden persistent identity.
- Hidden common carriers.
- Hidden applicability-domain assumptions.
- Hidden context closure.
- Hidden termination.
- Hidden confluence.
- Hidden computational efficiency.
- Model conservativity confused with consequence conservativity.
- Consequence conservativity confused with proof conservativity.
- Definitional extension confused with arbitrary conservative extension.
- Existential projection confused with witness reconstruction.
- Semantic equivalence confused with contextual equivalence.
- Equational equivalence confused with rewrite reachability.
- Conservative extension confused with efficient execution.
- Sequential composition confused with joint compatibility.
- Preservation of current demands confused with preservation of future demands.
- Sufficient conditions promoted into necessary conditions.
- Universal mathematical claims inferred from finite testing.
- Formal conservativity confused with empirical adequacy.

Construct explicit countermodels.

## Response

Repair, weaken, or withdraw every attacked claim.

Record all surviving dependencies.

Do not preserve a foundational conclusion merely because it supports an attractive unification.

---

# PART V — REQUIRED OUTPUT

## A. Revised commitment ledger

Retain previous identifiers where appropriate.

Reassess K22 explicitly.

For each commitment record:

- Precise meaning.
- Investigative or target level.
- Dependencies.
- Evidentiary status.
- Eliminability.
- Consequence of elimination.

Determine which aspects of K22 have been resolved and which remain open.

## B. Corrections ledger

Respond individually to Corrections 1–7.

Mark each accepted, rejected, or partially accepted.

Supply exact justification.

## C. Exact theorem ledger

For every theorem provide:

- Identifier.
- Statement.
- Premises.
- Complete proof.
- Scope.
- Known limitations.

## D. Countermodel ledger

For every countermodel provide:

- Identifier.
- Target claim.
- Explicit structure.
- Exact evaluation.
- Refuted implication.
- Scope.

## E. Conservativity matrix

For every investigated extension determine whether it preserves:

- Original models.
- Original consequences.
- Original proofs.
- Protected answers.
- Negative certificates.
- Witness reconstruction.
- Contextual behavior.
- Available operations.
- Termination.
- Verification cost.
- Execution cost.
- Empirical applicability.

Identify the exact witness supporting each positive entry.

## F. Reusable constructions

For every surviving construction provide:

- Inputs.
- Required warrants.
- Transformation.
- Output.
- Preservation theorem.
- Reflection theorem where available.
- Elimination procedure.
- Composition laws.
- Failure conditions.
- Verification status.
- Acquisition status.

Do not claim algebraic, categorical, or operadic structure without proving the relevant laws.

## G. Antibody ledger

For every invalid inference pattern provide:

- Invalid inference.
- Counterexample.
- Corrected inference.
- Required premises.
- Scope.

## H. Language-elimination audit

For every introduced symbol, operation, or auxiliary structure determine:

1. Whether it can be eliminated.
2. Whether elimination preserves the original obligations.
3. Whether elimination preserves witnesses.
4. Whether elimination is computationally available.
5. Whether elimination increases representation size.
6. Whether the added structure is uniquely reconstructible.
7. Whether it introduces an independent restriction.
8. Whether its retention is justified by a protected demand.

## I. Cross-domain findings

Identify only constructions surviving the seven domain tests.

Distinguish shared formal structure from shared empirical commitments.

Do not claim universality from common notation.

## J. Earliest unresolved boundary

Determine whether the earliest unresolved boundary lies in:

- Language.
- Meaning.
- Interpretation.
- Translation.
- Elimination.
- Reconstruction.
- Conservativity.
- Contextual equivalence.
- Protected demand.
- Proof.
- Warrant.
- Acquisition.
- Structure generation.
- Some earlier commitment not yet identified.

Do not select one merely because it appears in this list.

## K. Next investigation

Return exactly one foundational question arising from the actual unresolved boundary.

---

# FINAL INSTRUCTION

An investigation need not enumerate every admissible interpretation to establish a universal preservation property.

A structural witness may establish that property.

But a structural witness must itself be constructed, interpreted, and verified.

Investigate whether language generation can proceed through a calculus of conservative introduction and warranted elimination.

Determine what such a calculus preserves.

Determine what it cannot preserve.

Determine whether a least sufficient language can emerge from witnessed obligations without presupposing a completed universe of possible languages.

Determine whether the acquisition of new structure can be distinguished from the acquisition of new information using explicit mathematical receipts rather than ontological assertions.

Expose every remaining commitment.

Do not manufacture closure.

---

# 6. Implications for the larger programme

We are beginning to establish a mathematical separation between four operations that previously risked being conflated.

| Operation | Mathematical meaning |
|---|---|
| **Remove obstruction** | Modify an investigative state under explicit preservation and revision warrants |
| **Build structure** | Generate explicit consequences or conservative auxiliary representations |
| **Lift** | Introduce structure with a verified preservation or expansion witness |
| **Forget** | Eliminate structure relative to protected obligations |

The central question for One, Aleph, LFI and the intermediate representation is increasingly precise:

\[
\boxed{
\text{What can be introduced, retained, or eliminated without invalidating a protected obligation?}
}
\]

We now have several exact mechanisms addressing different parts of that question.

| Mathematical mechanism | Potential programme contribution |
|---|---|
| Semantic closure | Conservative consequence generation |
| Pseudometric closure | Derived quantitative comparison structure |
| Contextual equivalence | Legitimate symbolic substitution |
| Minimal-support antichains | Demand-relative warrant compression |
| Expansion and reduct | Conservative introduction and forgetting |
| Proof elimination | Independently verifiable preservation |
| Conflict-pair coverage | Evidence acquisition and its impossibility certificates |
| Finite elimination | Bounded failure and exhaustion detection |
| Relational transport | Preservation across different presentations |

The important next step is not to invent more named components. It is to determine which of these mechanisms can be expressed through a smaller collection of reusable mathematical operations.

**The emerging target is a calculus of introduction, elimination, preservation, and obstruction—not a catalogue of mathematical structures.**

**Verification and limitations:** This is a manual mathematical review, not a Lean-checked result. Gemini's principal closure theorems survive, but its warrant-composition construction, several guarantee-matrix entries and rewrite scope claims require correction. I have deliberately expanded Investigation 008 into proof elimination, contextual equivalence and least sufficient languages because these provide concrete routes toward resolving K22. Their universal applicability has not been established. No repository changes have been made.

---

## response

# FOUNDATIONAL INVESTIGATION 008 — RESPONSE
## With Direct Analysis of *Local Green, Global Red I & II* on What and How We Can Know

---

## 0. How LGGR I & LGGR II Affect What and How We Can Know in This Foundational Project

Integrating **LGGR I** (v1.2.5) and **LGGR II** (v1.3.2) directly into the Foundations 000–008 calculus does **not** supply a new physical ontology or empirical evidence (both papers explicitly restrict themselves to finite Boolean/weighted-sum arithmetic and leave prospective benchmarks unrun). Instead, they sharpen **what can be known from finite records** and **where hidden failure modes enter** in seven concrete ways:

1. **Signed Aggregate Cancellation Is a Second Mode of Obstruction Concealment (`LGGR I §§2.3, 4, 5.1`):**
   Earlier rounds proved that **quotienting** $q : Y \to Q$ conceals obstructions inside fibers (`T13R`). LGGR I exposes a distinct arithmetic concealment mechanism: **signed cancellation**. Because $\mathrm{GPR} - \mathrm{LPR} = \overline{\Delta}_E = (n_+ - n_-)/N$ and $R_E(c, a) = \sum \Delta_E w_2 w_1$, zero signed defect ($\overline{\Delta}_E = 0$ or $R_E = 0$) is fully compatible with massive pointwise gluing failures (`NGD` and `PGD` canceling). Even sharper (`LGGR I §5.1`), retaining only aggregate pass counts $(l, g)$ out of $N$ pins $n_-$ only to $[\max(0, l-g), \min(l, N-g)]$ and $\mathrm{EGD} \cdot N$ to $[|l-g|, \min(l+g, 2N-l-g)]$ — so $N=100, l=g=80$ has zero signed defect yet allows up to **40** pointwise disagreements!
   - *Epistemic consequence:* Aggregate composition equality ($Z_E = \sum Z_{E_2} Z_{E_1}$) **cannot** certify pointwise factorization (`G3`). Knowing pointwise agreement requires unsigned counts (`EGD`) or unaggregated pairs $(L, E_G)$.

2. **Pointwise Defect (`Δ_E ≠ 0`) Is Strictly Weaker Than Carrier-Fiber Obstruction (`LGGR I §8.1`, `LGGR II §§2.2, 3`):**
   LGGR I & II establish a sharp four-rung separation that directly refines our Investigation 004–005 obstruction taxonomy:
   - *Weak recovery* ($R_3 = E_G$: boundary stores $E_G$ directly);
   - *Product failure* ($\Delta_E(x) \neq 0$: the **specific** product decoder $L = E_1 E_2$ fails at $x$);
   - *Representational sufficiency* ($\exists d,\ E_G = d \circ \pi$: **some** decoder of the report exists);
   - *Carrier-class obstruction* ($\exists c, c',\ J(c) = J(c') \land E_G(c) \neq E_G(c')$: **no** carrier-only decoder exists, `LGGR II Theorem 3`).
   On a 1-element carrier $X = \{\alpha\}$ with $E_1(\alpha) = E_2(\alpha) = 1, E_G(\alpha) = 0$, we have $\Delta_E(\alpha) = -1$ yet the constant decoder $d(r) = 0$ recovers $E_G$ with zero fiber obstruction!
   - *Epistemic consequence:* Observing $\Delta_E = -1$ refutes the **composition rule `E_1 E_2`**, NOT automatically the adequacy of the boundary carrier $J$. Only a witnessed **carrier collision** rules out all carrier-bounded decoders.

3. **Partial Witness Reconstruction & Zero-Defect Information Loss (`LGGR I §8.2`, `LGGR II §2.3`):**
   The diagnostic quotient $(L, E_G) \mapsto \Delta_E \in \{-1, 0, +1\}$ is an exact finite laboratory for Investigation 008's **Elimination & Reconstruction (Investigation E)**:
   - On the nonzero fibers ($\Delta_E = -1$ or $+1$), $(L, E_G)$ is **uniquely reconstructible** (`(1, 0)` or `(0, 1)`);
   - On the zero fiber ($\Delta_E = 0$), joint acceptance `(1, 1)` and joint rejection `(0, 0)` collide (`E13_defect_packet_non_sufficiency`). Thus $\Delta_E = 0$ means **agreement, NEVER passing success**, and no single Boolean key can encode the 3-class quotient.

4. **Composition Requires Enumeration Faithfulness (`G1`), Not Just Type Equivalence (`LGGR I §3`):**
   LGGR I separates three obligations that formal proofs easily conflate: (i) algebraic type equivalence (`C1c`), (ii) **faithful finite enumeration without double-counting or omission** (illustrated by `(("go"), ("left","stop"))` and `(("go","left"), ("stop"))` concatenating to the same global path and double-counting its weight!), and (iii) summand factorization (`G2, G3, G4`). Moreover, `LGGR I §4`'s 4-term cross-defect identity $E_g w_g = E_1 E_2 w_1 w_2 + \Delta_E w_1 w_2 + E_1 E_2 \Delta_w + \Delta_E \Delta_w$ holds algebraically even for **non-realizable** pairs where $E_1 E_2 + \Delta_E \notin \{0, 1\}$ — demonstrating that algebraic identities in an extended carrier do not automatically preserve Boolean realizability!

5. **Interface-Leakage Vulnerability & Provenance Non-Identifiability (`LGGR I §8`, `LGGR II §2.3`):**
   - `LGGR I §8`: Carrier-fiber invariance of $L = E_1 E_2$ requires the explicit premise that local evaluators are **packet-bounded** ($E_1 = e_1 \circ \pi_1, E_2 = e_2 \circ \pi_2$); an `outside_packet_product` peeking at raw bits breaks fiber invariance!
   - `LGGR II §2.3`: Observing $\Delta_E = 0$ on every sampled trace cannot distinguish **genuine independent local checks** ($E_1 = a, E_2 = b, E_G = a \land b$) from **covert copying** ($E_1 = E_G, E_2 = 1$)!
   - *Epistemic consequence:* Black-box agreement tables cannot establish either **interface isolation** (no side-channel peeking) or **evaluator independence** (no covert copying).

6. **Local Conservativity Can Fail Globally Under Shared Symbols (`Investigation I` $\leftrightarrow$ `LGGR`):**
   In Investigation 008 below (`CM_joint_nc`), two individually conservative extensions $T_1$ (`z = x`) and $T_2$ (`z = ¬x`) of base theory $T_0$ are **jointly inconsistent** (`Mod(T_1 ∪ T_2) = ∅`)! That is an exact proof-theoretic instance of **Local Green, Global Red**: each extension passes its local conservativity check (`E_1 = E_2 = 1`), yet composing them without symbol-disjointness (`G1`-style boundary hygiene) fails globally (`E_g = 0`, $\Delta_E = -1$)!

7. **Governance & Prospective-vs-Post-Hoc Limits on Empirical Knowledge (`LGGR I §9`, `LGGR II §4`):**
   - `LGGR II §4`: Governance prerequisites $G = G_{\text{rep}} \land G_{\text{auth}} \land G_{\text{time}}$ are **supplied external assertions**, never derived from finite Boolean arithmetic; even $G = 1 \land \Delta_E = 0$ is not passing agreement (`E_G = 1` still required).
   - `LGGR I §9`: On a locally green trace, same-trace $\mathrm{NGD} = 1 - E_g$ is **post-hoc accounting**, never advance prediction. Prospective empirical knowledge strictly requires pre-terminal feature freezing, train/held-out separation, retention of failed/refused traces, and a local-pass-only baseline.

---

## PART IV — THREE-ROLE ADVERSARIAL REVIEW (INVESTIGATION 008)

### 1. Reviewer (Strongest Exact Results & Premises)

1. **`T_db_canon` (Canonical Quantitative Equivalence):** On finite $X$, $\mathcal{H}_{b_1} = \mathcal{H}_{b_2} \iff d_{b_1} = d_{b_2}$ (`PROVED`), separating canonical normal form (`d_b`) from min-storage, irredundant, min-cost, and min-verification presentations.
2. **`T_cl_lat` & `T_cl_inc` (Complete Closure Lattice & Exact Inconsistency Condition):** $\operatorname{Fix}(\operatorname{Cl}) \cong \mathcal{P}(\mathcal{C})/{\equiv_{\operatorname{Cl}}}$ is a complete lattice with $\bigwedge S_i = \bigcap S_i$ and $\bigvee S_i = \operatorname{Cl}(\bigcup S_i)$ (raw intersection fails to descend: `CM_cl_meet`). Moreover, $(\forall S,\ \operatorname{Cl}(S)=\mathcal{C} \iff \operatorname{Mod}(S)=\emptyset) \iff \operatorname{Mod}(\mathcal{C}) = \emptyset$.
3. **`T_part_comp` (Exact Partial-Function Domain Composition):** $D_{g \circ f} = D_f \cap f^{-1}(D_g)$ forms an associative category of partial maps with identities, refuting domain-overlap intuition (`CM_pcomp1`, `CM_pcomp2`).
4. **`T_exp_red` & `T_joint_disj` (Model Conservativity Without Enumeration & Disjoint Joint Gluing):** Reduct $r : \operatorname{Mod}(T') \to \operatorname{Mod}(T)$ plus uniform expansion $e$ with $r \circ e = \text{id}$ proves $r(\operatorname{Mod}(T')) = \operatorname{Mod}(T)$ without enumerating models, composes sequentially (`r_1 ∘ r_2`, `e_2 ∘ e_1`), and composes **jointly** across two extensions $T_1, T_2$ iff their newly introduced symbols are **disjoint** (`T_joint_disj`; shared-symbol collision produces LGGR-type failure `CM_joint_nc`!).
5. **`T_proof_elim` (Proof-Theoretic Conservativity & Exponential Unfolding Cost):** Proof elimination $E : \operatorname{Proof}_{T'}(\varphi) \to \operatorname{Proof}_T(\varphi)$ plus embedding establishes $T' \vdash_{L'} \varphi \iff T \vdash_L \varphi$ with zero model space — yet eliminating explicit definitions can cause exact $\Omega(2^n)$ AST blowup (`CM_exp_elim`).
6. **`T_mc_cc` (Model Conservativity $\Rightarrow$ Consequence Conservativity, Converse Fails):** Proved implication under satisfaction invariance; strict non-equivalence witnessed by a 2-model restricted-language countermodel (`CM_cc_not_mc`).
7. **`T_ctx` (Partial Contextual Congruence):** Under Kleene equality on partial contexts $\mathcal{K}$, closing $\mathcal{K}$ under enclosing operations yields a congruence (and with hole `[\cdot] \in \mathcal{K}`, the unique coarsest $d$-preserving congruence).
8. **`T_lggr_bounds` (Exact Aggregate-Count Uncertainty & Signed Cancellation):** Retaining only $(l, g)$ out of $N$ restricts $n_-$ to $[\max(0, l-g), \min(l, N-g)]$ and $n_- + n_+$ to $[|l-g|, \min(l+g, 2N-l-g)]$ (`LGGR I §5.1`), proving aggregate agreement never guarantees pointwise factorization.

### 2. Adversary (Attacks & Hidden-Commitment Catches)

1. **Attack 1 (Hidden Axiom of Choice in Moving From Pointwise Expansion to Section `e`):** In `T_exp_red`, proving $r(\operatorname{Mod}(T')) = \operatorname{Mod}(T)$ only requires pointwise $\forall M \in \operatorname{Mod}(T),\ \exists M' \in \operatorname{Mod}(T'),\ r(M') = M$; extracting a *uniform section function* $e$ when expansions are non-unique requires the Axiom of Choice on infinite $\operatorname{Mod}(T)$ (and may be **uncomputable** even when $e$ exists mathematically!).
2. **Attack 2 (Unique Expansion $\not\Rightarrow$ Explicit Definability in Weak Languages!):** Even when every model has a *unique* expansion, explicit definability fails if the base language lacks expressive connectives (`CM_def`: monotone Boolean language uniquely specifies $z = \neg x$ via $(x \land z = 0) \land (x \lor z = 1)$ yet cannot explicitly define $z$!).
3. **Attack 3 (Conserving Equational Theory $\not\Rightarrow$ Conserving Rewriting Termination/Confluence):** Adding the equational consequence $b \to a$ to $R = \{a \to b\}$ preserves the generated equational theory identically yet destroys termination and normal forms (`CM_rw_term`).
4. **Attack 4 (Hidden Interface-Boundary Faithfulness Across Both Foundations 008 and LGGR I/II!):** Every formal conservativity witness (`T_exp_red`, `T_proof_elim`, `T_joint_disj`) and every LGGR theorem (`G1`, packet-boundedness `E_i = e_i ∘ π_i`, `G_rep ∧ G_auth ∧ G_time`, non-copying provenance) assumes the actual running system **respects its declared boundary**: no outside-packet peeking (`LGGR I §8`), no double-counted paths (`LGGR I §3`), no covert validator copying (`LGGR II §2.3`), and no uncoordinated shared symbols (`CM_joint_nc`)! Black-box verdict tables CANNOT detect violations of these boundary assumptions!
5. **Attack 5 (Acquisition of Conservativity Witnesses & Least Sufficient Languages Remains Open):** Proving that $e$, $E$, or a minimal sublanguage *certifies* conservativity once found does NOT tell an actor how to **discover** an adequate sublanguage or witness without enumerating candidate languages (`CM_lang_min`).

### 3. Response (Repairs, Weakenings & Withdrawals)

- **Attack 1 accepted:** `T_exp_red` separates pointwise surjectivity of $r$, existence of a section $e$ (requiring Choice for non-unique infinite expansions), effective computability of $e$, and unique expansion.
- **Attack 2 accepted:** `CM_def` is recorded explicitly, keeping Beth-type explicit definability strictly scoped to full first-order logic with interpolation.
- **Attack 3 accepted:** Investigation G and Section E separate equational-theory preservation from normal-form, termination, confluence, and cost preservation (`CM_rw_term`).
- **Attack 4 accepted:** **Boundary-Faithfulness Verification** (certifying packet-boundedness, faithful non-duplicating enumeration, non-copying provenance, and symbol hygiene beyond black-box agreement tables) is recorded as our **earliest unresolved boundary** in Section J and single next question in Section K!
- **Attack 5 accepted:** Section F and Section H explicitly separate existence, verification, and acquisition for every construction and language-elimination claim.

---

## PART V — REQUIRED OUTPUT

### A. Revised Commitment Ledger

*(Retaining `K1`–`K22`; explicitly reassessing `K22` — partially resolved formally, still open on acquisition & boundary faithfulness — and introducing `K23` strictly for the genuinely new interface-boundary faithfulness commitment exposed by LGGR I/II + `CM_joint_nc`.)*

| ID | Precise Meaning | Level | Dependencies | Status | Eliminable? | Consequence of Elimination |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **K1–K14** | As in Inv. 007, with `K14` extended to **two-sided / multi-hole enclosing context closure** (`T_ctx`) for arbitrary substitution & rewriting, and `K1` recording `DC`/Choice toggles explicitly | Instrument / Target | As in Inv. 007 | **SUPPLIED / PROVED** | As in Inv. 007 | Without two-sided context closure, single/repeated rewrites can break demands (`CM_rw_rep`). |
| **K15** | Active warrant state $S = (V, \Gamma)$ + monotone counting (`T_mistake_R`, independent of stationarity) + exact sequential domain $D_{g \circ f} = D_f \cap f^{-1}(D_g)$ (`T_part_comp`) | Target / Epistemic | Warrant records | **PROVED** (formal) / **OPEN** (empirical) | No for faithful sequential composition | Domain-overlap fallacy (`CM_pcomp1`, `CM_pcomp2`). |
| **K16–K20** | Diagnostic model (`K16`), evaluation profile (`K17`), relational transport `Cat_FP`/`Cat_BP` (`K18`–`K19`), demand-relative structural restriction (`K20`) | Target / Meta | As in Inv. 007 | **PROVED** (formal) / **OPEN** (empirical) | As in Inv. 007 | Same as Inv. 007. |
| **K21** | Pre-existing completed hierarchy of candidate restrictions | — | — | **WITHDRAWN** | Yes | Replaced by conservative generation + open-ended revision. |
| **K22** | **Conservativity under language extension ($\mathcal{C} \to \mathcal{C}'$)** — *REASSESSED:* **PARTIALLY RESOLVED FORMALLY** via `T_exp_red` (`r ∘ e = id`), `T_proof_elim` (proof elimination $E$), and `T_joint_disj` (disjoint joint gluing) without model enumeration! **OPEN** on witness acquisition & empirical fidelity. | Target / Proof-theoretic | `K1`, `K18` | **PROVED (formal certification)** / **OPEN (acquisition)** | Model enumeration **ELIMINATED**; explicit witness ($e$ or $E$) **NOT eliminable** | Covert non-conservativity (`CM_def_noncons`, `CM_joint_nc`). |
| **K23** | **Interface-Boundary Faithfulness** (NEW: packet-boundedness $E_i = e_i \circ \pi_i$, duplicate-free path enumeration `G1`, non-copying provenance, symbol-namespace disjointness, and governance/interval alignment $G$) | Operational / Empirical boundary | `K9`, `K15`, `K22` | **OPEN** (earliest boundary, §J) | No, for connecting formal verdicts to a running system | Outside-packet leakage (`LGGR I §8`), path double-counting (`LGGR I §3`), covert copying (`LGGR II §2.3`), shared-symbol collision (`CM_joint_nc`)! |

---

### B. Corrections Ledger (Corrections 1–7)

| # | Correction | Verdict | Exact Mathematical Justification |
| :--- | :--- | :--- | :--- |
| **1** | Canonical quantitative presentations (`T_db_canon`) | **ACCEPTED & PROVED** | Proved $\mathcal{H}_{b_1} = \mathcal{H}_{b_2} \iff d_{b_1} = d_{b_2}$ (`T_db_canon`). Separated canonical semantic normal form (`d_b`), min-storage sparse tree, irredundant generator, min-cost generator, and cheapest $O(1)$ lookup verifier. |
| **2** | Complete closure lattice (`T_cl_lat`) | **ACCEPTED & PROVED** | Proved $\operatorname{Fix}(\operatorname{Cl}) \cong \mathcal{P}(\mathcal{C})/{\equiv_{\operatorname{Cl}}}$ is a **complete lattice** with $\bigwedge S_i = \bigcap S_i$ and $\bigvee S_i = \operatorname{Cl}(\bigcup S_i)$. Proved raw presentation intersection does NOT descend (`CM_cl_meet`: `[{p}]=[{q}]`, `{p}∩{p}={p}` vs `{q}∩{p}=∅`), establishing exact meet $[S] \wedge [T] = [\operatorname{Cl}(S) \cap \operatorname{Cl}(T)]$. |
| **3** | Maximal closure $\neq$ inconsistency (`T_cl_inc`) | **ACCEPTED & PROVED** | Accepted countermodel `H={h}, C={c}, h⊨c, S=∅ ⟹ Cl(∅)=C` while `Mod(∅)≠∅`. Proved exact equivalence $(\forall S,\ \operatorname{Cl}(S)=\mathcal{C} \iff \operatorname{Mod}(S)=\emptyset) \iff \operatorname{Mod}(\mathcal{C}) = \emptyset$. Repaired Guarantee Matrix (`Cl(S)=C` signals inconsistency ONLY when $\operatorname{Mod}(\mathcal{C})=\emptyset$!). |
| **4** | Separate mistake counting from empirical interpretation (`T_mistake_R`) | **ACCEPTED & PROVED** | Proved `≤ N` and `≤ ⌊log₂ N⌋ + 1` bounds over **arbitrary** (even noisy/contradictory) feedback strictly from monotone permanent elimination with no replenishment. Corrected matrix: majority mistakes are `≤ ⌊log₂ N⌋ + 1`, whereas **individual candidate refutations remain bounded by $N$, NOT $\log_2 N$**! Separated all 7 notions cleanly. |
| **5** | Disjoint min-cardinality & min-cost bases (`CM_basis_R`) | **ACCEPTED** | Adopted exact model $\mathcal{H}=\{0,1\}^2$, $a:(x=0\land y=0)$ (`w=10`), $b:(x=0)$ (`w=1`), $c:(y=0)$ (`w=1`): min-card is `{a}` (1, cost 10), min-cost is `{b, c}` (2, cost 2) — strictly disjoint optimizers. No universal ordering of representation quality exists without supplied objectives. |
| **6** | Domain-tagged warrant composition (`T_part_comp`) | **ACCEPTED & WITHDRAWN OLD `C-6`** | Withdrew domain-overlap `C-6`. Proved $D_{g \circ f} = D_f \cap f^{-1}(D_g)$ with exact associativity and identities; constructed `CM_pcomp1` (disjoint domains, valid composite) and `CM_pcomp2` (overlapping domains, nowhere defined), plus empirical mismatch and relational angelic/demonic extensions. |
| **7** | Contextual rewrite preservation (`CM_rw_rep`) | **ACCEPTED** | Withdrew claim that `010 → 01` preserves `#_{01}` on all strings lacking `0101` (`01001 → 0101 → 011` drops count `2 → 1` under repeated rewriting!). Separated all 8 rewrite/context equivalence notions (`T_ctx`). |

---

### C. Exact Theorem Ledger

#### `T_db_canon` — Canonical Semantic Normal Form for Quantitative Bound Presentations [**PROVED**]
- **Statement:** For any two non-negative bound functions $b_1, b_2 : X \times X \to \mathbb{R}_{\ge 0}$ on finite $X$, $\mathcal{H}_{b_1} = \mathcal{H}_{b_2} \iff d_{b_1} = d_{b_2}$.
- **Proof:** `(\Rightarrow)` By `T_db(5)`, $d_{b_1}(x, y) = \max_{h \in \mathcal{H}_{b_1}} |h(x) - h(y)| = \max_{h \in \mathcal{H}_{b_2}} |h(x) - h(y)| = d_{b_2}(x, y)$. `(\Leftarrow)` By `T_db(2)`, $\mathcal{H}_{b_1} = \mathcal{H}_{d_{b_1}} = \mathcal{H}_{d_{b_2}} = \mathcal{H}_{b_2}$. $\blacksquare$

#### `T_cl_lat` & `T_cl_inc` — Complete Closure Lattice & Exact Inconsistency Criterion [**PROVED**]
- **Statement:** Over supplied $(\mathcal{H}, \mathcal{C}, \models)$:
  1. $\operatorname{Fix}(\operatorname{Cl}) = \{S \subseteq \mathcal{C} : \operatorname{Cl}(S) = S\}$ ordered by $\subseteq$ is a **complete lattice** with $\bigwedge_{i \in I} S_i = \bigcap_{i \in I} S_i$ and $\bigvee_{i \in I} S_i = \operatorname{Cl}(\bigcup_{i \in I} S_i)$, isomorphic to $\mathcal{P}(\mathcal{C})/{\equiv_{\operatorname{Cl}}}$ with meet $[S] \wedge [T] = [\operatorname{Cl}(S) \cap \operatorname{Cl}(T)]$.
  2. $\bigl(\forall S \subseteq \mathcal{C},\ \operatorname{Cl}(S) = \mathcal{C} \iff \operatorname{Mod}(S) = \emptyset\bigr) \iff \operatorname{Mod}(\mathcal{C}) = \emptyset$.
- **Proof:** (1) For any family $\{S_i\} \subseteq \operatorname{Fix}(\operatorname{Cl})$, $\bigcap_j S_j \subseteq S_i \implies \operatorname{Cl}(\bigcap_j S_j) \subseteq \operatorname{Cl}(S_i) = S_i$ for all $i$, so $\operatorname{Cl}(\bigcap_j S_j) \subseteq \bigcap_i S_i \subseteq \operatorname{Cl}(\bigcap_j S_j)$, proving $\bigcap_i S_i \in \operatorname{Fix}(\operatorname{Cl})$ is the exact infimum; $\operatorname{Cl}(\bigcup_i S_i)$ is the exact supremum by extensivity, monotonicity, and idempotence. Mapping $[S] \mapsto \operatorname{Cl}(S)$ is an order-isomorphism. (2) `(\Rightarrow)` Instantiate $S = \mathcal{C}$ ($\operatorname{Cl}(\mathcal{C}) = \mathcal{C}$). `(\Leftarrow)` If $\operatorname{Mod}(\mathcal{C}) = \emptyset$ and $\operatorname{Cl}(S) = \mathcal{C}$, then by `T_cl(4)`, $\operatorname{Mod}(S) = \operatorname{Mod}(\operatorname{Cl}(S)) = \operatorname{Mod}(\mathcal{C}) = \emptyset$. $\blacksquare$

#### `T_part_comp` — Exact Partial-Function Sequential Domain Composition [**PROVED**]
- **Statement:** Let partial functions be pairs $(D_f, f)$ with $f : D_f \subseteq X \to Y$. Define composition $(D_{g \circ f}, g \circ f)$ by $D_{g \circ f} := D_f \cap f^{-1}(D_g) = \{x \in D_f : f(x) \in D_g\}$ and $(g \circ f)(x) := g(f(x))$. Then composition is strictly associative with identity $(X, \text{id}_X)$, forming a formal category of partial maps.
- **Proof:** For $f : D_f \to Y, g : D_g \to Z, h : D_h \to W$: $x \in D_{(h \circ g) \circ f} \iff x \in D_f \land f(x) \in D_{h \circ g} \iff x \in D_f \land f(x) \in D_g \land g(f(x)) \in D_h \iff x \in D_{g \circ f} \land (g \circ f)(x) \in D_h \iff x \in D_{h \circ (g \circ f)}$, and values agree identically as $h(g(f(x)))$. Left/right identity laws follow from $X \cap \text{id}_X^{-1}(D_f) = D_f$ and $D_f \cap f^{-1}(Y) = D_f$. $\blacksquare$

#### `T_exp_red` & `T_joint_disj` — Model Conservativity, Composition & Disjoint Joint Gluing [**PROVED**]
- **Statement:** Let $T$ be a theory in $L$, $T'$ an extension in $L'$, and $r : \operatorname{Mod}(T') \to \operatorname{Mod}(T)$ a reduct map.
  1. *(Uniform expansion)* If $e : \operatorname{Mod}(T) \to \operatorname{Mod}(T')$ satisfies $r \circ e = \text{id}_{\operatorname{Mod}(T)}$, then $r(\operatorname{Mod}(T')) = \operatorname{Mod}(T)$ (without enumerating models).
  2. *(Sequential composition)* If $T_0 \xrightarrow{r_1, e_1} T_1 \xrightarrow{r_2, e_2} T_2$ satisfy $r_1 \circ e_1 = \text{id}$ and $r_2 \circ e_2 = \text{id}$, then $(r_1 \circ r_2) \circ (e_2 \circ e_1) = \text{id}_{\operatorname{Mod}(T_0)}$, so $T_2$ is model-conservative over $T_0$.
  3. *(Joint conservativity under symbol disjointness)* Suppose $T_1$ (in $L_1 = L \sqcup \Sigma_1$) and $T_2$ (in $L_2 = L \sqcup \Sigma_2$) are extensions of $T$ over **disjoint** new signatures $\Sigma_1 \cap \Sigma_2 = \emptyset$, with uniform expansions $e_1 : \operatorname{Mod}(T) \to \operatorname{Mod}(T_1)$ and $e_2 : \operatorname{Mod}(T) \to \operatorname{Mod}(T_2)$ ($r_k \circ e_k = \text{id}$). Then the fibered expansion $e_{12}(M) := (M, \text{extra}_1(e_1(M)), \text{extra}_2(e_2(M)))$ maps $\operatorname{Mod}(T) \to \operatorname{Mod}(T_1 \cup T_2)$ with $r_{12} \circ e_{12} = \text{id}$, proving $T_1 \cup T_2$ is model-conservative over $T$! *(Fails immediately if $\Sigma_1 \cap \Sigma_2 \neq \emptyset$: `CM_joint_nc`!)*
- **Proof:** (1) $r(\operatorname{Mod}(T')) \subseteq \operatorname{Mod}(T)$ by codomain of $r$; for any $M \in \operatorname{Mod}(T)$, $M = r(e(M)) \in r(\operatorname{Mod}(T'))$. (2) $(r_1 \circ r_2)(e_2(e_1(M))) = r_1(r_2(e_2(e_1(M)))) = r_1(e_1(M)) = M$. (3) Because $\Sigma_1 \cap \Sigma_2 = \emptyset$, assigning $\Sigma_1$-interpretations from $e_1(M)$ and $\Sigma_2$-interpretations from $e_2(M)$ on the shared reduct $M$ is well-defined with no symbol clash; reducing to $L_1$ recovers $e_1(M) \in \operatorname{Mod}(T_1)$, reducing to $L_2$ recovers $e_2(M) \in \operatorname{Mod}(T_2)$, so $e_{12}(M) \in \operatorname{Mod}(T_1 \cup T_2)$ and $r_{12}(e_{12}(M)) = M$. $\blacksquare$
- **Limitations:** Extracting a section $e$ from mere pointwise existence $\forall M \exists M'$ requires Axiom of Choice on infinite $\operatorname{Mod}(T)$ and does not guarantee computability of $e$.

#### `T_proof_elim` — Proof-Theoretic Conservativity & Composition [**PROVED**]
- **Statement:** For proof systems $(T, L)$ and $(T', L')$ ($L \subseteq L'$): if for every $\varphi \in L$ there exist proof transformations $E : \operatorname{Proof}_{T'}(\varphi) \to \operatorname{Proof}_T(\varphi)$ and $I : \operatorname{Proof}_T(\varphi) \to \operatorname{Proof}_{T'}(\varphi)$, then $T' \vdash_{L'} \varphi \iff T \vdash_L \varphi$ for every $\varphi \in L$ (with zero model space!). Moreover, sequential pairs $(E_1, I_1)$ and $(E_2, I_2)$ compose as $(E_1 \circ E_2, I_2 \circ I_1)$.
- **Proof:** Existence of a proof in $\operatorname{Proof}_{T'}(\varphi)$ maps via $E$ to a proof in $\operatorname{Proof}_T(\varphi)$ and via $I$ in reverse; function composition immediately composes $(E_1 \circ E_2) : \operatorname{Proof}_{T_2}(\varphi) \to \operatorname{Proof}_{T_0}(\varphi)$ for $\varphi \in L_0 \subseteq L_1 \subseteq L_2$. $\blacksquare$
- **Limitations:** Does not bound proof-size blowup (`CM_exp_elim`), computability of $E$, or external semantic adequacy.

#### `T_mc_cc` — Model Conservativity Strictly Implies Old-Language Consequence Conservativity [**PROVED**]
- **Statement:** Under reduct satisfaction invariance ($\forall M' \in \operatorname{Mod}(T'),\ \forall \varphi \in L,\ M' \models_{L'} \varphi \iff r(M') \models_L \varphi$): (1) $r(\operatorname{Mod}(T')) = \operatorname{Mod}(T)$ implies $\forall \varphi \in L,\ (T' \models \varphi \iff T \models \varphi)$; (2) the converse fails in general (`CM_cc_not_mc`), and holds on finite $\operatorname{Mod}(T)$ when every $M \in \operatorname{Mod}(T)$ has a separating characteristic formula $\chi_M \in L$.
- **Proof:** (1) $T' \models \varphi \iff \forall M' \in \operatorname{Mod}(T'),\ r(M') \models_L \varphi \iff \forall M \in r(\operatorname{Mod}(T')),\ M \models_L \varphi \iff \forall M \in \operatorname{Mod}(T),\ M \models_L \varphi \iff T \models \varphi$. (2) Countermodel `CM_cc_not_mc`; if characteristic $\chi_M \in L$ exists ($M_0 \models \chi_M \iff M_0 = M$) and $M \notin r(\operatorname{Mod}(T'))$, then $T' \models \neg \chi_M$ while $T \not\models \neg \chi_M$, contradicting consequence conservativity. $\blacksquare$

#### `T_ctx` — Partial Contextual Congruence Theorem (Investigation F) [**PROVED**]
- **Statement:** Let $(A, \mathcal{O})$ be a partial expression algebra, $\mathcal{K}$ a family of partial contexts $K[\cdot]$, and $d : A \to Y$ a protected demand. Define Kleene contextual equivalence:
  $$a \equiv_{\mathcal{K}, d} b \;\Longleftrightarrow\; \forall K \in \mathcal{K},\ \bigl(K[a]\downarrow \iff K[b]\downarrow\bigr) \land \bigl(K[a]\downarrow \implies d(K[a]) = d(K[b])\bigr).$$
  1. $\equiv_{\mathcal{K}, d}$ is always an equivalence relation on $A$.
  2. If $\mathcal{K}$ is closed under enclosing every operation $f \in \mathcal{O}$ ($\forall K \in \mathcal{K},\ \forall f \in \mathcal{O},\ \forall \vec{c},\ K[f(\vec{c}_1, \cdot, \vec{c}_2)] \in \mathcal{K}$), then $\equiv_{\mathcal{K}, d}$ is a **congruence** wrt $\mathcal{O}$ (so the quotient partial algebra $A/{\equiv_{\mathcal{K}, d}}$ is well-defined).
  3. If in addition the empty hole $[\cdot] \in \mathcal{K}$, then $\equiv_{\mathcal{K}, d}$ is the **unique coarsest** $d$-preserving congruence on $(A, \mathcal{O})$.
- **Proof:** (1) Immediate from equivalence of `↔` and `=`. (2) If $a \equiv_{\mathcal{K}, d} b$, fix any $K \in \mathcal{K}$ and operation slot $C[\cdot] = f(\vec{c}_1, \cdot, \vec{c}_2)$; by enclosing closure, $K'[\cdot] := K[C[\cdot]] \in \mathcal{K}$, so $K'[a]\downarrow \iff K'[b]\downarrow$ and $d(K'[a]) = d(K'[b])$, proving $C[a] \equiv_{\mathcal{K}, d} C[b]$. (3) Any $d$-preserving congruence $\sim$ preserves every finite context built from $\mathcal{O}$ by structural induction on $K$, hence ${\sim} \subseteq {\equiv_{\mathcal{K}, d}}$; $[\cdot] \in \mathcal{K}$ ensures $\equiv_{\mathcal{K}, d}$ preserves $d$. $\blacksquare$

#### `T_lggr_bounds` — Exact Aggregate Pass-Count Bounds (`LGGR I §5.1`, Re-verified) [**PROVED**]
- **Statement:** For a sample of $N$ traces with local-pass count $l = \sum L_i$, global-pass count $g = \sum E_{G, i}$, NGD count $n_-$, and PGD count $n_+$, necessarily $\max(0, l-g) \le n_- \le \min(l, N-g)$ and $|l-g| \le n_- + n_+ \le \min(l+g, 2N-l-g)$, and every endpoint is attained by a valid 4-cell contingency table $(k, n_-, n_+, N-k-n_--n_+)$.
- **Proof:** Writing $k = \#\{L=1, E_G=1\}$: $n_- = l - k$, $n_+ = g - k$, $n_{00} = N - l - g + k$. Non-negativity of all four counts is equivalent to $\max(0, l+g-N) \le k \le \min(l, g)$. Substituting $n_- = l - k$ gives $\max(0, l-g) \le n_- \le \min(l, N-g)$, and $n_- + n_+ = l + g - 2k$ gives $|l-g| \le n_- + n_+ \le \min(l+g, 2N-l-g)$, attained by setting $k$ to its two endpoints! $\blacksquare$

---

### D. Countermodel Ledger

| ID | Target Claim Refuted | Explicit Structure | Exact Evaluation | Refuted Implication | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **CM_cl_meet** | Raw intersection $S \cap T$ descends to $\mathcal{P}(\mathcal{C})/{\equiv_{\operatorname{Cl}}}$ | $\mathcal{H}=\{0,1\}, \mathcal{C}=\{p,q\}$, both satisfied iff $h=0$ | $[\{p\}]=[\{q\}]$, yet $\operatorname{Cl}(\{p\}\cap\{p\})=\{p,q\} \neq \emptyset = \operatorname{Cl}(\{q\}\cap\{p\})$ | Presentation $\cap \neq$ lattice meet (`T_cl_lat`) | Closure quotients |
| **CM_max_cons** | $\operatorname{Cl}(S) = \mathcal{C} \Rightarrow \operatorname{Mod}(S) = \emptyset$ | $\mathcal{H}=\{h\}, \mathcal{C}=\{c\}, h \models c, S = \emptyset$ | $\operatorname{Cl}(\emptyset) = \mathcal{C}$ yet $\operatorname{Mod}(\emptyset) = \{h\} \neq \emptyset$ | Maximal closure $\not\Rightarrow$ inconsistency (`T_cl_inc`) | Consistent maximal languages |
| **CM_basis_R** | Min-cardinality and min-cost generating bases intersect | $\mathcal{H}=\{0,1\}^2$, $a:(x=0\land y=0)$ (`w=10`), $b:(x=0)$ (`w=1`), $c:(y=0)$ (`w=1`) | Min-card `{a}` (size 1, cost 10) vs min-cost `{b,c}` (size 2, cost 2) | Cardinality $\neq$ cost optimum | Generating bases |
| **CM_pcomp1/2** | $D_f \cap D_g \neq \emptyset$ is necessary or sufficient for $g \circ f$ | (1) $f:\{0\}\mapsto 1, g:\{1\}\mapsto 2$; (2) $f:\{0\}\mapsto 1, g:\{0\}\mapsto 2$ | (1) $D_f\cap D_g=\emptyset$ yet $(g\circ f)(0)=2$; (2) $D_f\cap D_g=\{0\}$ yet $D_{g\circ f}=\emptyset$ | Domain overlap $\neq$ sequential composability (`T_part_comp`) | Partial warrant composition |
| **CM_rw_rep** | `010 → 01` preserves `#_{01}` on strings without `0101` | $w = 01001$ (no `0101`!) under repeated `010 → 01` | $01001 \to 0101 \to 011$: `#_{01}` drops from `2` to `1`! | Isolated/single-step $\neq$ repeated contextual preservation | Rewriting (`T_ctx`) |
| **CM_def** | Unique expansion $\Rightarrow$ explicit definability in base language $L$ | $x \in \{0,1\}$, $L =$ monotone Boolean ops (`∧, ∨, 0, 1`, no `¬`); $T'$ adds $z$ with $(x\land z = 0) \land (x\lor z = 1)$ | Every $x$ has unique expansion $z = \neg x$, yet NO monotone $f \in L$ satisfies $f(0)=1 > 0=f(1)$! | Unique expansion $\not\Rightarrow$ explicit definability without interpolation | Expressively weak $L$ |
| **CM_exp_elim** | Eliminating conservative definitions preserves representation/proof size | Base $L$ = binary concat `c` & leaf `0`; $L'$ adds $d_0=0, d_{k+1}=c(d_k, d_k)$ ($k < n$) | Size in $L'$ is $O(n)$; unfolded $d_n$ in pure $L$ has $2^n$ leaves ($2^{n+1}-1$ nodes) — exact $\Omega(2^n)$ blowup! | Conservativity $\not\Rightarrow$ polynomial elimination size | Definition elimination |
| **CM_cc_not_mc** | Consequence conservativity $\Rightarrow$ model conservativity | $\operatorname{Mod}(T)=\{M_1, M_2\}$, $L=\{p\}$ with $M_1, M_2 \models p$; $T'$ restricts to $\{M_1\}$ | $T'\models\varphi \iff T\models\varphi$ for all $\varphi\in L$, yet $r(\operatorname{Mod}(T'))=\{M_1\} \subsetneq \operatorname{Mod}(T)$! | Consequence conservativity $\not\Rightarrow$ model conservativity (`T_mc_cc`) | Expressively weak $L$ |
| **CM_rw_term** | Adding equational-theory consequence preserves termination / normal forms | $R = \{a \to b\}$ (terminating, confluent); $R' = \{a \to b, b \to a\}$ | Same equational theory `a = b`, yet $a \to b \to a \to \dots$ diverges and has zero normal forms! | Equational conservativity $\not\Rightarrow$ termination/NF preservation | Rewrite completion |
| **CM_joint_nc** | Two individually conservative extensions are jointly conservative | $T_0$: free $x \in \{0,1\}$; $T_1$: adds $z = x$; $T_2$: adds $z = \neg x$ (same symbol $z$!) | $T_1$ and $T_2$ are each uniquely model-conservative (`E_1=E_2=1`), yet $T_1 \cup T_2$ is inconsistent ($\operatorname{Mod}=\emptyset$, `E_g=0`!) | Local conservativity $\not\Rightarrow$ joint conservativity without disjointness | Joint extensions / LGGR |
| **CM_lang_min** | Every protected demand has a unique least sufficient sublanguage | Boolean functions on $\{x, y\}$; $L_1 = \{\neg, \land\}$ vs $L_2 = \{\neg, \lor\}$ | Both are inclusion-minimal & expressively complete, yet incomparable (`L_1 ∩ L_2 = {¬}` insufficient!) | Existence of a least sufficient language | Language selection (Inv. J) |
| **CM_lggr_cancel** | Zero signed residual (`R_E = 0` or `LPR = GPR`) $\Rightarrow$ pointwise factorization (`G3`) | `LGGR I §5.1`: $N=100, l=g=80$, contingency $(60, 20, 20, 0)$ | `LPR = GPR = 0.8`, signed defect `0`, yet `20 NGD + 20 PGD = 40` pointwise failures! | Aggregate equality $\not\Rightarrow$ pointwise factorization | Dashboard/kernel composition |
| **CM_lggr_prod** | Nonzero defect $\Delta_E = -1 \Rightarrow$ report-fiber obstruction | `LGGR I §8.1`: $X=\{\alpha\}, E_1(\alpha)=E_2(\alpha)=1, E_G(\alpha)=0$ | $\Delta_E(\alpha) = -1$, yet constant decoder $d(r)=0$ recovers $E_G$ with zero fiber collision! | Product failure $\not\Rightarrow$ carrier obstruction | Evaluator factorization vs. report sufficiency |
| **CM_lggr_prov** | Observed $\Delta_E = 0$ on all traces $\Rightarrow$ independent local validators | `LGGR II §2.3`: Model A ($E_1=E_G, E_2=1$) vs Model B ($E_1=a, E_2=b, E_G=a\land b$) | Identical zero-defect sample tables, totally different provenance! | Zero defect $\not\Rightarrow$ evaluator independence | Provenance & leakage |

---

### E. Conservativity Matrix (Investigations A–I)

| Extension Class | Orig. Models (`r(Mod')=Mod`) | Orig. Conseq. (`T'⊨φ ⇔ T⊨φ`) | Orig. Proofs (`T'⊢φ ⇔ T⊢φ`) | Prot. Answers | Neg. Certs | Witness Reconst. | Context Behavior | Avail. Ops | Termination | Verif. / Exec. Cost | Emp. Appl. | Exact Supporting Witness |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **1. Free auxiliary variable** (`z` free) | **YES** | **YES** | **YES** | **YES** | **YES** | Non-unique | Preserved | Unchanged | Unchanged | May grow | Needs domain check | Section `e(M) = (M, z_0)` |
| **2. Explicit definition** (`z := t`) | **YES** (unique!) | **YES** | **YES** | **YES** | **YES** | **Unique** | Preserved | Adds `z` | Unchanged | **Can shrink exponentially** (`CM_exp_elim`) | Same as $T$ | Unique `e` + unfolding `E` |
| **3. Implicit unique expansion** (`CM_def`) | **YES** (unique!) | **YES** | If $E$ exists | **YES** | **YES** | Unique semantically | Preserved | May lack explicit `L`-term | Unchanged | Unbounded | Same as $T$ | Unique section `e` |
| **4. Model-conservative (`r ∘ e = id`)** | **YES** | **YES** (`T_mc_cc`) | If complete | **YES** | **YES** | Via `e` (not unique) | Needs `T_ctx` | Needs `T16` | Not auto | Not preserved | External | Pair `(r, e)` (`T_exp_red`) |
| **5. Consequence-conservative only** | **NO** (`CM_cc_not_mc`) | **YES** | If sound/comp. | Only $L$-expressible | Only $L$-expressible | **NO** | Only $L$-contexts | **NO** | **NO** | **NO** | External | Old-language satisfaction check |
| **6. Proof-theoretic (`E, I`)** | **NO** (needs comp.) | Soundness only | **YES** (`T_proof_elim`) | Provable only | Provable only | Via `E` (may blow up!) | Provable contexts | **NO** | **NO** | `E` can blow up $\Omega(2^n)$ | External | Proof maps `(E, I)` |
| **7. Derived rewrite rule** (`l =_R r`) | **YES** (equational) | **YES** (`=`) | **YES** (`=`) | Only `=`-inv. | `=`-inv. | Needs replay | Needs `T_ctx` (`CM_rw_rep`) | Changes steps | **NO!** (`CM_rw_term`) | **NO** | N/A | Equational derivation + `T_ctx` |
| **8. Disjoint joint extension (`T_1 ∪ T_2`)** | **YES** (`T_joint_disj`) | **YES** | Via `E_1 ∘ E_2` | **YES** | **YES** | Fibered `(e_1, e_2)` | If both ctx-safe | Combined | Not auto | Additive | Needs overlap `Dom_1 ∩ Dom_2` | Disjoint $\Sigma_1 \cap \Sigma_2 = \emptyset$ + `(e_1, e_2)` |
| **9. Shared-symbol union (`CM_joint_nc`)** | **NO!** (LGGR clash!) | **NO!** | **NO!** | **NO!** | **NO!** | **NO!** | **NO!** | **NO!** | N/A | N/A | **NO!** | Countermodel `CM_joint_nc` |
| **10. Independent restriction (`c ∉ Cl(S)`)** | **NO** (strictly shrinks!) | **NO** | **NO** | Can shrink $W$ | Preserves old `∅` | **NO** | Changes | May prune | May improve | May shrink | Needs external warrant | `c ∉ Cl(S)` |

---

### F. Reusable Constructions

| Construction | Inputs | Warrants | Transformation | Output | Preservation / Reflection | Elimination | Composition Laws | Failure Conditions | Verification / Acquisition |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **C-1. Expansion–Reduct Pair `(r, e)`** | $T, T', r, e$ | $r \circ e = \text{id}$ + satisfaction invariance | Certify $r(\operatorname{Mod}(T'))=\operatorname{Mod}(T)$ | Model-conservative extension | Both (`T_mc_cc`) | Reduct `r` | Sequential (`T_exp_red(2)`) + **Disjoint joint (`T_joint_disj`)** | Shared symbol clash (`CM_joint_nc`); non-computable `e` | Local proof of `r ∘ e = id`; discovery OPEN |
| **C-2. Proof-Elimination Pair `(E, I)`** | Proof systems $(T, L), (T', L')$ | Sound kernel checking of `E, I` | Transform $T'$-proofs of $L$-formulas to $T$-proofs | Proof-theoretic conservativity | Both (`T_proof_elim`) | `E` eliminates $L'\setminus L$ | Sequential `E_1 ∘ E_2` (category of proof translations!) | Exponential blowup (`CM_exp_elim`); non-computable `E` | Verifiable per proof; finding `E` OPEN |
| **C-3. Exact Partial-Map Composition** | $(D_f, f), (D_g, g)$ | Valid local maps | Set $D_{g\circ f} = D_f \cap f^{-1}(D_g)$ | Composed partial map | Exact domain & value (`T_part_comp`) | N/A | **PROVED formal category** (associative + unital) | Empirical domain invalidity; high verification cost | Executable on finite domains |
| **C-4. Kleene Partial Contextual Quotient** | $(A, \mathcal{O}, \mathcal{K}, d)$ | Enclosing closure of $\mathcal{K}$, $[\cdot] \in \mathcal{K}$ | Quotient $A/{\equiv_{\mathcal{K}, d}}$ | Unique coarsest $d$-congruence | Preserves $d(K[\cdot])$ for all $K \in \mathcal{K}$ (`T_ctx`) | Forgets non-distinguishing syntax | Refines under $\mathcal{K}_1 \subseteq \mathcal{K}_2$ | Missing left/right context (`CM_rw_rep`); cost/termination not preserved | Checkable on finite quotients; discovery OPEN |
| **C-5. Complete Closure Lattice (`Fix(Cl)`)** | $(\mathcal{H}, \mathcal{C}, \models)$ | Faithful $\models$ | $\bigwedge = \bigcap$, $\bigvee = \operatorname{Cl}(\bigcup)$ | Complete lattice $\cong \mathcal{P}(\mathcal{C})/{\equiv_{\operatorname{Cl}}}$ | Exact `Mod` preservation (`T_cl_lat`) | Prune to irredundant basis | Exact lattice laws (raw $\cap$ invalid: `CM_cl_meet`) | $\operatorname{Mod}(\mathcal{C}) \neq \emptyset$ breaks max-closure inconsistency (`CM_max_cons`) | Finite executable |
| **C-6. Canonical Quantitative Normal Form (`d_b`)** | Finite $X$, $b \ge 0$ | Valid local bounds $b$ | Shortest-path closure $d_b$ & quotient $X/{\sim_0}$ | Canonical normal form `d_b` (`T_db_canon`) | Exact $\mathcal{H}_b = \mathcal{H}_{d_b}$ + exact intervals | Prune redundant edges to sparse basis | Idempotent; `d_{min(b_1, b_2)}` is join! | Signed negative cycles; infinite $X$ | Constructive $O(|X|^3)$ |
| **C-7. LGGR Defect & Contingency Auditor** | Paired verdicts $(E_1, E_2, E_G)$ or counts $(l, g, N)$ | Packet-bounded evaluators (`E_i = e_i ∘ π_i`) + faithful `G1` | Compute `Δ_E`, `(n_-, n_+, n_0)`, or exact bounds (`T_lggr_bounds`) | Exact defect packet & signed/unsigned balance | Separates agreement (`Δ_E=0`) from passing (`E_G=1`) | `(L, E_G) ↦ Δ_E` loses info ONLY at `Δ_E = 0`! | Needs `G1`–`G4` for kernel composition | Outside-packet peeking; path double-counting; covert copying (`CM_lggr_prov`) | Executable $O(N)$ |

---

### G. Antibody Ledger (New Round 8 & LGGR I/II Antibodies)

| ID | Invalid Inference | Counterexample | Corrected Inference | Required Premises | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **AB49** | Raw intersection $S \cap T$ respects closure equivalence | `CM_cl_meet` (`[{p}]=[{q}]`, `{p}∩{p} ≠ {q}∩{p}`) | Meet in $\mathcal{P}(\mathcal{C})/{\equiv_{\operatorname{Cl}}}$ is $[\operatorname{Cl}(S) \cap \operatorname{Cl}(T)]$ (`T_cl_lat`) | Close before intersecting | Math |
| **AB50** | $\operatorname{Cl}(S) = \mathcal{C} \Rightarrow \operatorname{Mod}(S) = \emptyset$ | `CM_max_cons` (`H={h}, C={c}, h⊨c, S=∅`) | Valid iff $\operatorname{Mod}(\mathcal{C}) = \emptyset$ (`T_cl_inc`) | Unsatisfiable $\mathcal{C}$ (e.g. $\bot \in \mathcal{C}$) | Math, Op |
| **AB51** | Logarithmic majority mistakes $\Rightarrow$ logarithmic individual refutations | `T_mistake_R` (1 majority mistake can eliminate $N/2$ candidates!) | Mistakes $\le \lfloor\log_2 N\rfloor + 1$; distinct eliminated candidates $\le N$ | Separate mistake rounds from eliminated count | Math, Op |
| **AB52** | Non-empty domain overlap $D_f \cap D_g \neq \emptyset$ governs sequential composition $g \circ f$ | `CM_pcomp1` & `CM_pcomp2` | Exact sequential domain is $D_{g \circ f} = D_f \cap f^{-1}(D_g)$ (`T_part_comp`) | Inverse-image pullback | Math, Op, Emp |
| **AB53** | Isolated output equality $d(l) = d(r)$ licenses contextual rewriting | `CM_rw_rep` (`010 → 01` breaks `01001 → 0101 → 011`) | Contextual rewriting requires enclosing-closed congruence $\equiv_{\mathcal{K}, d}$ (`T_ctx`) | Two-sided / enclosing context closure | Math, Op |
| **AB54** | Unique expansion $\Rightarrow$ explicit definability in base language | `CM_def` (monotone Boolean `L`, unique $z = \neg x$) | Requires expressive completeness / Beth interpolation in $L$ | Full FO interpolation | Math |
| **AB55** | Consequence conservativity $\Rightarrow$ model conservativity | `CM_cc_not_mc` (2 models sharing all $L$-formulas) | Requires $L$ to separate every pair of models in $\operatorname{Mod}(T)$ (`T_mc_cc`) | Expressive separation | Math |
| **AB56** | Two individually conservative extensions are jointly conservative | `CM_joint_nc` (`z = x` and `z = ¬x` clash!) | Joint conservativity requires disjoint new symbols $\Sigma_1 \cap \Sigma_2 = \emptyset$ (`T_joint_disj`) | Namespace / boundary hygiene | Math, Op |
| **AB57** | Adding an equational-theory consequence preserves rewrite termination | `CM_rw_term` (`a → b` + `b → a` loops!) | Equational conservativity does NOT preserve termination, normal forms, or cost | Separate equational from operational rules | Math, Op |
| **AB58** | Zero signed residual (`LPR = GPR` or `R_E = 0`) $\Rightarrow$ pointwise factorization (`G3`) | `CM_lggr_cancel` ($N=100, l=g=80$, 40 defects!) | Requires unsigned defect `EGD = 0` or pointwise verification (`T_lggr_bounds`) | Pointwise / unsigned records | Math, Op, Emp |
| **AB59** | Nonzero defect $\Delta_E = -1 \Rightarrow$ carrier-fiber obstruction | `CM_lggr_prod` (1-element carrier, $d(r)=0$ works!) | $\Delta_E \neq 0$ refutes the product decoder; carrier obstruction requires a colliding pair (`LGGR II Thm 3`) | Separate decoder failure from carrier collision | Math, Op |
| **AB60** | Zero defect $\Delta_E = 0$ on all traces $\Rightarrow$ passing outcome or independent checks | `LGGR I §8.2` `(0,0)` & `CM_lggr_prov` (`E_1 = E_G`) | `Δ_E = 0` is agreement only (not `E_G = 1`), and verdict tables do not reveal provenance or packet-boundedness! | Retain absolute verdict + boundary audit | Op, Emp |

---

### H. Language-Elimination Audit

*(Auditing every major introduced symbol/auxiliary structure in Investigations A–L and `K`!)*

| Introduced Structure | (1) Eliminable? | (2) Preserves Orig. Oblig.? | (3) Preserves Witnesses? | (4) Comp. Available? | (5) Size Impact on Elim. | (6) Uniquely Reconstructible? | (7) Indep. Restriction? | (8) Retention Justified? |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **Free auxiliary var `z`** | Yes (projection `r`) | Yes | No (drops `z`-choices) | Yes (drop col) | Shrinks or equal | No (multiple) | No | Only for future expansion |
| **Explicit definition `z := t`** (`CM_exp_elim`) | Yes (unfolding `E`) | Yes (exact!) | Yes (modulo unfolding) | Yes (recursive subst.) | **Can blow up $\Omega(2^n)$!** | **Yes** | No | Yes, for proof/term compression! |
| **Equivalence classes `X/~_R`** (`T_orbR`) | Yes (reduct to `R`) | Yes | Yes (up to rep choice) | Yes ($O(|X|+|R|)$) | Can grow or shrink | **Yes** (canonical partition) | No | Yes, for $O(1)$ invariance lookup |
| **Closed pseudometric `d_b`** (`T_db_canon`) | Yes (reduct to sparse `b`) | Yes ($\mathcal{H}_b = \mathcal{H}_{d_b}$) | Yes (`T_db(4)`) | Yes ($O(|X|^3)$) | Sparse `b` $O(|X|)$ vs `d_b` $\Theta(|X|^2)$ | **Yes** (canonical!) | No | Yes, for $O(n)$ sharp intervals! |
| **Closed constraint set `Cl(S)`** (`T_cl_lat`) | Yes (reduct to basis `S`) | Yes (`Mod` identical) | Yes | Finite only | Basis smaller, `Cl(S)` larger | **Yes** (canonical!) | No | Yes, for fast consequence lookup |
| **LGGR defect packet `Δ_E`** (`LGGR I §8.2`) | Partial (only from `(L, E_G)`) | Only agreement, NOT passing | Only on `Δ_E ≠ 0`! | Yes ($O(1)$) | 3 values vs 4 pairs | **Only on `Δ_E ≠ 0`!** | No | Never alone — pair with `L` or `E_G`! |
| **Existential witness `z` in `R ⊆ X×Z`** | Yes (`P = π_X(R)`) | Preserves `∃z` only | **NO!** (drops `z`) | Projection easy; section hard | Can blow up DNF/constraints | Only if $R$ functional | No | Yes, when witness/provenance protected! |

*(Ontological note for Investigation K: Constructing `~_R`, `d_b`, or `Cl(S)` as unique conservative expansions `e(M)` with reduct `r` is a **formal mathematical construction inside $\mathcal{L}$**; whether an equivalence class or pseudometric "creates a new object" versus "exposes an existing relation" depends strictly on one's ontological convention and is **not** settled by the formal expansion theorem!)*

---

### I. Cross-Domain Findings (Investigation L — All 7 Cases)

1. **Case 1 — Baking:** Introducing derived ratio `hydration = water / flour` is an **explicit definition** (unique expansion, conservative over mass constraints); introducing free auxiliary `pan_color` is free auxiliary structure; asserting `hydration = 0.65` or `oven_uniform` is an **independent empirical restriction** requiring physical baking calibration!
2. **Case 2 — Chemistry:** Introducing reaction-extent variables $\xi_j$ in stoichiometry $\Delta \mathbf{n} = S \boldsymbol{\xi}$ is a **conservative auxiliary parameterization** of $\operatorname{im}(S)$ (eliminating $\boldsymbol{\xi}$ recovers the exact conservation subspace $\ker(S^T)$, though losing which reaction pathway produced $\Delta \mathbf{n}$ when $\ker(S) \neq \{0\}$!). Imposing non-negativity $\xi_j \ge 0$ (irreversibility) is an **independent restriction**!
3. **Case 3 — Oncology (Strictly Abstract Model — Zero Clinical Recommendations):** Introducing a latent biomarker variable $z$ that reproduces every observed readout distribution $P(O) = \sum_z P(O, z)$ is **observationally conservative** (`r(Mod(T')) = Mod(T)` on observable space $O$), yet can admit multiple observationally indistinguishable latent expansions (`z` non-unique!), separating *observable conservativity* from *explanatory adequacy* and showing why discriminatory intervention/evidence is needed.
4. **Case 4 — Mathematical Proof:** Adding explicit definition `d_k := c(d_{k-1}, d_{k-1})` is conservative with explicit unfolding `E` (`CM_exp_elim`, proving exponential proof/term compression!); adding an unproved axiom involving `d_k` (e.g. `d_1 = 0`) immediately breaks conservativity unless proved in base $T$!
5. **Case 5 — Experimental Comparisons (`T_db_canon`):** Generating `d_b` from local comparison bounds `b` preserves $\mathcal{H}_b$ identically (conservative!); asserting additionally that `d_b` is a *strict Euclidean metric* (forcing $d_b(x, y) = 0 \Rightarrow x = y$ or Cayley–Menger flatness!) introduces **independent geometric restrictions** not warranted by `b` alone!
6. **Case 6 — Finite Probability Tables (`P_t`, `T11c`):** Expressing $P_t$ via an explicit joint distribution $\lambda_t$ ($t \le 1/2$) is a conservative auxiliary expansion whose marginal reduct $r(\lambda_t) = P_t$ is exact (yet non-unique in general!). For $t > 1/2$, NO non-negative expansion exists (`dist = (t - 1/2)/2`); enlarging to signed quasi-probabilities or no-signalling models changes the model class without altering the observable table $P_t$ or implying any physical ontology!
7. **Case 7 — Computational Representation:** Introducing a derived normal-form macro/IR symbol is semantically conservative (`T_exp_red`), yet can fail contextual conservativity (`CM_rw_rep`), operational termination (`CM_rw_term`), or resource conservativity (`CM_exp_elim` in reverse / `CM_sim_cost`), proving that **semantic, contextual, operational, proof, and resource conservativity are five distinct checks**!

#### What Genuinely Survives All Seven Domains (and LGGR I & II)
Only **three formal structures** survived all seven domains without collapsing their distinct empirical/verification mechanisms:
1. **Explicit Expansion/Reduct & Proof-Elimination Conservativity (`T_exp_red`, `T_proof_elim`):** Across all seven domains, introducing auxiliary structure without smuggling hidden restrictions can be certified formally via a reduct + expansion or proof-elimination witness — without enumerating all models!
2. **Conservativity $\neq$ Uniqueness, Efficiency, or Operational Safety (`CM_def`, `CM_exp_elim`, `CM_rw_term`, `CM_joint_nc`):** Across all seven domains, a formally conservative extension can have non-unique expansions, blow up exponentially upon elimination, break termination, or clash globally when combined with a second locally conservative extension sharing a boundary symbol!
3. **Boundary-Faithfulness Gap (`K23`, LGGR I & II):** Across all seven domains, formal preservation and zero-defect agreement tables cannot by themselves certify that an actual system obeys its declared interface boundary (no outside-packet peeking, no double-counted enumeration, no covert copying, and compatible empirical warrant domains).

---

### J. Earliest Unresolved Boundary

Re-evaluating the full chain from Investigation 000 through Investigation 008 alongside **LGGR I & II** reveals that **`K22` (formal conservativity without model enumeration) is now substantially resolved** via `(r, e)` (`T_exp_red`), `(E, I)` (`T_proof_elim`), and disjoint gluing (`T_joint_disj`).

The **earliest genuinely unresolved boundary** now sits sharply at **`K23` — Interface-Boundary Faithfulness & Witness Acquisition**:
- Every single formal theorem we now possess — `T_exp_red` (reduct/expansion), `T_joint_disj` (disjoint symbol gluing), `T_ctx` (enclosing context closure), `T15R` (`Cat_FP`/`Cat_BP`), `LGGR I Theorem 1` (`G1`–`G4` + packet-boundedness $E_i = e_i \circ \pi_i$), and `LGGR II Theorem 3` (carrier-class obstruction + non-copying provenance + $G_{\text{rep}} \land G_{\text{auth}} \land G_{\text{time}}$) — **works cleanly ONLY AFTER the interface boundary is faithfully obeyed**!
- Yet **four exact counterexamples** prove that **black-box observation / finite verdict tables CANNOT certify interface-boundary faithfulness**:
  1. `LGGR I §8`: an `outside_packet_product` leaking raw bits outside $\pi_1, \pi_2$ violates carrier-local invariance;
  2. `LGGR I §3`: a generated path list enumerating `(("go"), ("left","stop"))` and `(("go","left"), ("stop"))` violates `G1` by double-counting while passing syntactic list-sum checks;
  3. `LGGR II §2.3` (`CM_lggr_prov`): covert copying ($E_1 = E_G, E_2 = 1$) produces the **exact same** zero-defect verdict table as genuinely independent checks ($E_1 = a, E_2 = b, E_G = a \land b$);
  4. `CM_joint_nc`: two locally conservative extensions sharing an uncoordinated boundary symbol $z$ clash globally (`Local Green, Global Red`)!

Without a minimal non-circular account of **how an investigator can establish or test interface-boundary faithfulness** (isolation, non-duplication, non-copying independence, and symbol/domain disjointness) — rather than merely stipulating it as an unchecked governance flag — every downstream preservation, composition, and learning theorem remains conditionally ungrounded in real operational systems.

---

### K. Next Investigation

**Given that formal conservativity (`r ∘ e = id`, proof elimination `E`) and compositional gluing (`G1`–`G4`, carrier factorization, disjoint extension union) are guaranteed only once a system actually obeys its declared interface boundary — and that black-box agreement tables cannot distinguish faithful boundary isolation from outside-packet leakage, path double-counting, covert validator copying, or shared-symbol collision — what minimal structural or interventional evidence warrants certifying (or refuting) that a running system respects its declared interface boundaries?**

---

## Response and Next Prompt 7

# Foundational Investigation 008 — Review and Prompt 009

Introducing LGGR I and II at this stage is appropriate. We now have eight rounds of independently developed mathematical results against which the existing research can be tested.

I recommend maintaining two distinct directions of investigation as you introduce the remaining papers:

- **Bottom-up:** Continue developing the foundational calculus from explicit commitments, counterexamples and elimination procedures.
- **Top-down:** Decompose the existing papers into mathematical constructions, theorems, assumptions, operational requirements and unresolved obstructions.

Neither direction should automatically have authority over the other. Where they disagree, the disagreement becomes an investigative target.

The papers should be treated as **candidate mathematical knowledge, not foundational axioms**.

---

# 1. What LGGR I and II contributed

Gemini identified several genuine connections between the earlier investigations and the LGGR papers. 

| Construction | Previously developed foundation | LGGR contribution |
|---|---|---|
| Carrier collision | Observation-fiber obstruction | Explicit evaluator obstruction |
| Quotient information loss | Demand-relative elimination | Defect packet loses absolute verdicts |
| Aggregate cancellation | Representation insufficiency | Signed residual conceals disagreement |
| Joint compatibility | Pairwise versus global adequacy | Local evaluator gluing |
| Conservative extension | Expansion and reduct | Locally conservative extensions can clash |
| Operational preservation | Contextual equivalence | Packet-bounded evaluation |
| Witness provenance | Diagnostic underdetermination | Agreement cannot establish independent validation |
| Warrant transport | Applicability domains | Representation, authority and temporal prerequisites |
| Prospective knowledge | Transferability | Separation of post-hoc accounting from prediction |

The important development is that we are no longer merely collecting counterexamples.

We are beginning to identify **distinct mechanisms by which an investigative system loses the ability to know something**.

LGGR I establishes exact arithmetic and representational losses, while LGGR II distinguishes evaluator factorization, carrier sufficiency and externally supplied governance prerequisites. Neither paper claims that the finite arithmetic itself establishes empirical adequacy.  

---

# 2. Review of Gemini's response

## 2.1 Verdict

| Result | Verdict |
|---|---|
| T_db_canon | **ACCEPTED** |
| T_cl_lat | **ACCEPTED** |
| T_cl_inc | **ACCEPTED** |
| T_mistake_R | **ACCEPTED** |
| T_part_comp | **ACCEPTED** |
| T_exp_red | **ACCEPTED — SCOPED** |
| T_joint_disj | **INCORRECT BICONDITIONAL** |
| T_proof_elim | **ACCEPTED — SIZE CLAIM SCOPED** |
| T_mc_cc | **ACCEPTED — CONVERSE CONDITION INCOMPLETE** |
| T_ctx | **REQUIRES ADDITIONAL CONDITIONS** |
| T_lggr_bounds | **ACCEPTED** |
| CM_lggr_prod | **ACCEPTED** |
| CM_lggr_prov | **VALID CORE — OVERSTATED** |
| K22 | **PARTIALLY RESOLVED** |
| K23 | **OPEN — MUST BE DECOMPOSED** |

Gemini accepted all seven corrections from Investigation 007. Its integration of the two LGGR papers is substantially useful, but it has introduced several new overclaims. 

---

## 2.2 Disjoint symbols are sufficient, not necessary

Gemini claims that individually conservative extensions compose jointly **if and only if** their newly introduced symbols are disjoint. 

This is false.

Consider the base theory:

\[
T_0:\quad x\in\{0,1\}.
\]

Two extensions introduce the same symbol:

\[
T_1:\quad z=x,
\]

\[
T_2:\quad z=x.
\]

Their new symbol sets overlap completely.

Nevertheless:

\[
T_1\cup T_2
\]

is conservative over \(T_0\).

Symbol disjointness is one sufficient mechanism for joint compatibility. It is not the underlying necessary condition.

### The stronger theorem — Fiberwise joint expansion

Let \(M\) be an original model.

Let:

\[
F_i(M)
=
\{N_i:r_i(N_i)=M\}
\]

be the expansion fiber of extension \(i\).

Suppose the extensions share an interface \(B\), with restriction maps:

\[
s_i:F_i(M)\to B.
\]

Define the joint expansion fiber:

\[
F_{12}(M)
=
\left\{
(N_1,N_2):
s_1(N_1)=s_2(N_2)
\right\}.
\]

Under the premise that compatible expansions correspond exactly to models of the combined extension:

\[
\boxed{
T_1\cup T_2
\text{ is model-conservative over }T_0
\iff
\forall M,\ F_{12}(M)\neq\varnothing.
}
\]

Equivalently:

\[
\boxed{
\forall M,\quad
s_1(F_1(M))\cap s_2(F_2(M))
\neq\varnothing.
}
\]

**PROVED — conditional on the supplied gluing correspondence.**

This is more fundamental than namespace disjointness.

It also directly reconnects conservative extension to our earlier acceptable-answer intersection calculus.

### Local Green, Global Red

Individual conservativity gives:

\[
F_1(M)\neq\varnothing,
\qquad
F_2(M)\neq\varnothing.
\]

It does not give:

\[
F_{12}(M)\neq\varnothing.
\]

The obstruction is compatibility, not merely the existence of local expansions.

---

## 2.3 Consequence conservativity requires stronger separation

Gemini claims that pairwise expressive separation of models is sufficient to derive model conservativity from consequence conservativity.

That is not true for arbitrary constraint languages.

### Countermodel

Let:

\[
\mathcal H=\{a,b,c\},
\]

and let the language contain two constraints:

\[
\mathcal C=\{p,q\}.
\]

Define satisfaction by:

| Model | \(p\) | \(q\) |
|---|---:|---:|
| \(a\) | 1 | 0 |
| \(b\) | 0 | 1 |
| \(c\) | 1 | 1 |

Every pair of models is distinguishable.

Now eliminate \(c\), retaining:

\[
\mathcal H'=\{a,b\}.
\]

The universally satisfied constraints before elimination are:

\[
\operatorname{Th}(\mathcal H)=\varnothing.
\]

After elimination:

\[
\operatorname{Th}(\mathcal H')=\varnothing.
\]

Therefore:

\[
\operatorname{Th}(\mathcal H)
=
\operatorname{Th}(\mathcal H'),
\]

despite:

\[
\mathcal H'\subsetneq\mathcal H.
\]

### Correct condition

To detect every proper restriction of an interpretation family, the protected language must separate a model from an entire retained family, not merely separate individual pairs.

For every nonempty proper subset \(A\subsetneq\mathcal H\), there must exist a constraint \(c\) such that:

\[
\forall h\in A,\quad h\models c,
\]

but:

\[
\exists h\in\mathcal H\setminus A,\quad h\not\models c.
\]

The empty retained family must also be handled explicitly.

**Pairwise distinguishability is not collective distinguishability.**

This is another exact LGGR-type separation.

---

## 2.4 Provenance non-identifiability needs a stronger example

LGGR II correctly states that observed product agreement does not establish whether one evaluator was copied from another. paper(20261228-193105).md

Gemini strengthens this into the claim that the two examples produce exactly identical complete verdict tables.

They do not necessarily do so.

For example, at \(a=0,b=0\):

| Model | \(E_1\) | \(E_2\) | \(E_G\) | \(\Delta_E\) |
|---|---:|---:|---:|---:|
| Copying model | 0 | 1 | 0 | 0 |
| Separate checks | 0 | 0 | 0 | 0 |

The defect agrees, but the full verdict vectors differ.

We should construct a stronger provenance impossibility theorem.

### Two observationally identical implementations

Let:

\[
X=\{0,1\}.
\]

Implementation A independently computes:

\[
E_1(x)=x,\qquad E_G(x)=x,
\]

and:

\[
E_2(x)=1.
\]

Implementation B computes \(E_G(x)=x\), then assigns:

\[
E_1(x):=E_G(x),
\qquad
E_2(x)=1.
\]

Both produce the complete table:

| \(x\) | \(E_1\) | \(E_2\) | \(E_G\) | \(\Delta_E\) |
|---|---:|---:|---:|---:|
| 0 | 0 | 1 | 0 | 0 |
| 1 | 1 | 1 | 1 | 0 |

Yet their computation-dependency structures differ.

No classifier receiving only this table can distinguish the implementations.

This establishes the stronger result:

\[
\boxed{
\text{Extensional equality}
\not\Rightarrow
\text{Equality of computational provenance}.
}
\]

Even exhaustive observation of the supplied finite input-output function cannot recover every property of its implementation.

That is significant for our eventual code investigations.

---

## 2.5 Boundary faithfulness must be decomposed

Gemini introduces K23 as a combined commitment covering packet-boundedness, faithful enumeration, independent evaluators, namespace hygiene and governance alignment. Pasted text(20261228-193013).txt

These are not one mathematical property.

| Boundary property | Mathematical question |
|---|---|
| Carrier sufficiency | Does a decoder exist? |
| Extensional packet-boundedness | Is output constant on carrier fibers? |
| Operational isolation | Does execution access anything outside the carrier? |
| Enumeration faithfulness | Does each admitted occurrence appear with its intended multiplicity? |
| Provenance | Which computations and records produced the result? |
| Validator independence | What precise dependency restriction is satisfied? |
| Joint compatibility | Do local witnesses admit a common extension? |
| Temporal alignment | Do records concern compatible evaluation intervals? |
| Authority | Is a proposed action permitted under a supplied authorization rule? |
| Empirical adequacy | Does the formal representation describe the target phenomenon? |

These properties require different witnesses.

For example, a program can access an external variable and then cancel its effect:

\[
f(p,s)=p+s-s=p.
\]

Its output is packet-bounded with respect to \(p\).

Its execution nevertheless reads \(s\).

Consequently:

\[
\boxed{
\text{Extensional packet-boundedness}
\not\Rightarrow
\text{Operational isolation}.
}
\]

Conversely, operational isolation implies packet-bounded output only under additional conditions, including an appropriate account of initial state, nondeterminism and available inputs.

We should not introduce K23 as a new indivisible primitive.

We should investigate whether its components can be derived, witnessed or eliminated separately.

---

## 2.6 Partial contextual equivalence requires definedness preservation

Gemini invokes Kleene equality to handle partial contexts.

That is a useful starting point, but we need to distinguish undefined expressions from undefined observations.

Consider a partial operation \(f\) on:

\[
A=\{a,b,c\},
\]

where:

\[
f(a)=c,
\]

and \(f(b)\) is undefined.

Suppose the demand \(d\) is itself undefined at \(c\).

Then:

\[
d(f(a))
\]

and:

\[
d(f(b))
\]

are both undefined.

A contextual equivalence that observes only the final demand cannot distinguish them.

Nevertheless, the operation \(f\) is defined on \(a\) and not on \(b\).

Thus the quotient operation may fail to be well-defined.

### Required distinction

For a strong congruence on a partial algebra, equivalent inputs must preserve:

\[
\operatorname{Defined}(f(a))
\iff
\operatorname{Defined}(f(b)),
\]

and, when defined:

\[
f(a)\sim f(b).
\]

Preserving the definedness of the final observation is not necessarily sufficient.

This becomes important when we introduce actual computational languages, where failure, divergence, refusal and undefinedness must remain distinguishable.

---

# 3. A new exact construction from LGGR I

## Aggregate residual observability

LGGR I demonstrates that a signed weighted residual can vanish despite pointwise disagreement. paper(20261228-193053).md

We can generalize this into a finite reconstruction problem.

Let:

\[
\delta\in\{-1,0,1\}^N
\]

be an unknown defect vector.

Suppose an actor observes \(m\) weighted aggregate residuals:

\[
r_j=\sum_{i=1}^N W_{ji}\delta_i.
\]

Equivalently:

\[
r=W\delta.
\]

The question is no longer merely whether cancellation occurs.

It is whether the available aggregate measurements distinguish the defect patterns relevant to a demand.

### Theorem — Exact defect reconstruction

Let:

\[
D\subseteq\{-1,0,1\}^N
\]

be the supplied admissible defect family.

Then every defect vector is uniquely reconstructible from \(W\delta\) if and only if:

\[
\boxed{
\ker W\cap(D-D)=\{0\}.
}
\]

**Proof.**

Two admissible defects produce identical residual measurements precisely when:

\[
W\delta=W\delta'.
\]

Equivalently:

\[
W(\delta-\delta')=0.
\]

Thus reconstruction fails precisely when a nonzero difference of two admissible defects lies in the kernel.

**PROVED.**

### Demand-relative reconstruction

Let:

\[
q:D\to Y
\]

be a protected demand concerning the defect.

Exact reconstruction of \(\delta\) is unnecessary if the actor only needs \(q(\delta)\).

The exact condition becomes:

\[
\boxed{
W\delta=W\delta'
\Rightarrow
q(\delta)=q(\delta').
}
\]

Examples of possible demands include:

- Whether any negative defect exists.
- The number of negative defects.
- Whether the entire defect vector vanishes.
- The location of every disagreement.
- The signed balance.
- The unsigned defect count.

Different demands require different measurement families.

### Exact finite example

Take:

\[
\delta=(1,-1).
\]

The aggregate:

\[
W_1=(1,1)
\]

gives:

\[
W_1\delta=0.
\]

Introduce a second comparison:

\[
W_2=(1,2).
\]

Then:

\[
W_2\delta=-1.
\]

The combined measurement matrix is:

\[
W=
\begin{pmatrix}
1&1\\
1&2
\end{pmatrix}.
\]

Since:

\[
\det W=1,
\]

the entire defect vector is reconstructible.

The obstruction was not the existence of aggregation itself. It was the insufficiency of the supplied aggregate comparisons.

### A stronger finite result

Full real-linear rank is sufficient for reconstructing every real vector.

It is not necessary for reconstructing a finite ternary defect family.

For example:

\[
W=(1,3,9,\ldots,3^{N-1})
\]

is injective on:

\[
\{-1,0,1\}^N.
\]

This follows from uniqueness of balanced ternary representation.

One scalar can therefore retain the entire finite defect vector.

However, its required precision grows with \(N\).

\[
\boxed{
\text{Number of scalar coordinates}
\neq
\text{Information capacity}
\neq
\text{Storage cost}.
}
\]

This construction links LGGR to representation sufficiency, separation capacity, finite information and the earlier conflict-pair coverage theorem.

---

# 4. How we should introduce the remaining papers

I would introduce the remaining LGGR papers in pairs, then begin introducing the code papers according to their mathematical dependencies.

| Investigation | Additional material | Primary objective |
|---|---|---|
| 009 | LGGR III and IV | Boundary faithfulness and local-to-global compatibility |
| 010 | LGGR V and VI | Reconcile their mathematical constructions with the cumulative calculus |
| 011 | LGGR VII and VIII | Consolidate the complete LGGR mathematical core |
| 012 | First code-paper group | Identify operational realizations of the established constructions |
| 013 onward | Remaining code papers | Elimination, normalization, deduplication and executable correspondence |

The specific topics of III–VIII should determine the actual direction of each round. I have not yet inspected those papers in this investigation.

For every introduced paper, Gemini should maintain a reconciliation ledger:

| Classification | Meaning |
|---|---|
| IDENTICAL | Same mathematical result under renamed notation |
| SPECIALIZATION | Paper result is a restricted instance of a foundational theorem |
| GENERALIZATION | Paper contains a genuinely stronger result |
| INDEPENDENT | Result does not reduce to the current calculus |
| CONFLICT | Result contradicts a surviving claim |
| UNPROVED | Claimed connection lacks a proof |
| OPERATIONAL | Executable realization rather than a new theorem |
| EMPIRICAL | Requires evidence beyond formal mathematics |
| REDUNDANT | Eliminable without loss of protected mathematical content |

This should eventually let us consolidate the research without losing genuine mathematical distinctions.

---

# 5. Updated cumulative ledger

| ID | Result | Status |
|---|---|---|
| F107 | Disjoint extension symbols are sufficient but not necessary for joint conservativity | **PROVED** |
| F108 | Joint conservativity characterized by nonempty compatible expansion fibers | **PROVED — CONDITIONAL** |
| F109 | Individual expansion existence does not imply joint expansion existence | **PROVED** |
| F110 | Pairwise expressive separation does not imply collective separation | **PROVED** |
| F111 | Complete extensional verdict tables need not determine computational provenance | **PROVED** |
| F112 | Extensional packet-boundedness does not imply operational isolation | **PROVED** |
| F113 | Partial observation equivalence need not preserve operation definedness | **PROVED** |
| F114 | Signed aggregate equality can conceal pointwise disagreement | **PROVED — LGGR I** |
| F115 | Aggregate defect-count uncertainty bounds | **PROVED — LGGR I** |
| F116 | Product-decoder failure does not imply carrier obstruction | **PROVED — LGGR I/II** |
| F117 | Defect packet loses absolute verdicts precisely at zero defect | **PROVED — LGGR I/II** |
| F118 | Defect reconstruction characterized by \(\ker W\cap(D-D)=\{0\}\) | **PROVED** |
| F119 | Demand-relative aggregate reconstruction characterized by fiber invariance | **PROVED** |
| F120 | Full linear rank is unnecessary for finite ternary reconstruction | **PROVED** |
| F121 | Scalar dimension alone does not determine representation capacity | **PROVED** |
| F122 | Boundary faithfulness decomposes into distinct verification obligations | **SUPPORTED — NOT EXHAUSTIVE** |
| F123 | Acquisition of operational boundary witnesses | **OPEN** |
| F124 | Minimal sufficient evidence for implementation provenance | **OPEN** |
| F125 | General reconciliation of independently developed mathematical presentations | **OPEN** |

---

# 6. Prompt 009

Send this prompt together with LGGR III and IV. Gemini should retain its access to the first two papers and the preceding investigations.

# FOUNDATIONAL INVESTIGATION 009

## Boundary faithfulness, joint compatibility, provenance, and the limits of observation

### SYSTEM INSTRUCTIONS

You are an independent mathematical interlocutor participating in a sustained foundational investigation into mathematics, representation, computation, and knowledge.

The investigation now includes independently developed research papers.

Treat these papers as candidate mathematical knowledge, not axioms, privileged authorities, or predetermined foundations.

Your responsibilities are to:

1. Continue the bottom-up foundational investigation.
2. Decompose the supplied papers into exact mathematical claims.
3. Reconcile their results with the independently developed calculus.
4. Identify genuine generalizations, specializations, equivalences, contradictions, and unresolved obstructions.
5. Eliminate redundant structure without losing protected mathematical content.

Do not force the papers to agree with the developing foundations.

Do not force the foundations to agree with the papers.

Do not infer mathematical validity from publication, naming, implementation, or reported formal verification.

Use the evidentiary classifications:

- SUPPLIED
- ASSUMED
- DEFINED
- DERIVED
- PROVED
- CHECKED
- CONJECTURED
- OPEN
- WITHDRAWN

Distinguish independently established results from results merely reported in a supplied paper.

Do not claim to have compiled or executed code that you have not compiled or executed.

Do not assume:

- A completed universe of interpretations.
- A completed universe of mathematical languages.
- A privileged observer.
- A privileged global evaluator.
- A universal certifier.
- Persistent target identity.
- A common underlying carrier.
- A universal notion of independence.
- A universal notion of boundary.
- A universal notion of authority.
- A universally sufficient representation.

Every theorem must expose its premises.

Every minimality result must identify its comparison relation.

Every complexity result must identify its computational model and representation.

Every impossibility result must identify the exact observation and operation classes to which it applies.

Prefer exact finite examples, complete proofs, countermodels, and constructive mathematical procedures.

Do not produce a literature survey.

Do not produce an implementation architecture.

Do not manufacture closure.

---

# PART I — REQUIRED CORRECTIONS TO INVESTIGATION 008

## Correction 1 — Disjointness is sufficient, not necessary

Withdraw the claim that individually conservative extensions are jointly conservative if and only if their new symbols are disjoint.

Consider:

\[
T_0:\quad x\in\{0,1\},
\]

\[
T_1:\quad z=x,
\]

\[
T_2:\quad z=x.
\]

Both extensions introduce the same symbol.

Their union is conservative.

Determine the exact role of disjointness.

Distinguish:

- Symbol disjointness.
- Shared-symbol agreement.
- Compatible interpretations.
- Compatible expansion witnesses.
- Joint model conservativity.
- Joint proof conservativity.
- Operational compatibility.

Do not promote a sufficient namespace condition into a necessary mathematical condition.

## Correction 2 — Fiberwise joint expansion

For each original model \(M\), define:

\[
F_i(M)=\{N_i:r_i(N_i)=M\}.
\]

Let:

\[
s_i:F_i(M)\to B
\]

record the shared interface.

Define:

\[
F_{12}(M)=
\{(N_1,N_2):s_1(N_1)=s_2(N_2)\}.
\]

Under the premise that compatible expansions correspond exactly to combined models, prove or refute:

\[
T_1\cup T_2
\text{ is conservative over }T_0
\iff
\forall M,\ F_{12}(M)\neq\varnothing.
\]

Investigate the equivalent condition:

\[
\forall M,\quad
s_1(F_1(M))\cap s_2(F_2(M))
\neq\varnothing.
\]

Generalize to arbitrary finite families of extensions.

Handle multiple shared interfaces.

Do not assume pairwise compatibility implies global compatibility.

## Correction 3 — Pairwise expressive separation is insufficient

Consider:

\[
\mathcal H=\{a,b,c\},
\qquad
\mathcal C=\{p,q\},
\]

with satisfaction table:

| Model | p | q |
|---|---:|---:|
| a | 1 | 0 |
| b | 0 | 1 |
| c | 1 | 1 |

Every pair of models is distinguishable.

Nevertheless:

\[
\operatorname{Th}(\{a,b,c\})
=
\operatorname{Th}(\{a,b\})
=
\varnothing.
\]

Verify the counterexample.

Determine the exact expressive conditions under which consequence conservativity implies model conservativity.

Distinguish:

- Pairwise separation.
- Separation of a model from a family.
- Definability of subsets.
- Closure of interpretation families.
- Expressive completeness.
- Demand-relative detectability of model elimination.

Handle the empty interpretation family explicitly.

## Correction 4 — Complete verdict tables and provenance

The examples in LGGR II establish that zero-defect agreement does not determine evaluator provenance.

They do not automatically produce identical complete local verdict vectors.

Construct the stronger example:

Implementation A independently computes:

\[
E_1(x)=x,\quad E_G(x)=x,\quad E_2(x)=1.
\]

Implementation B computes \(E_G(x)=x\), then assigns:

\[
E_1(x):=E_G(x),\quad E_2(x)=1.
\]

Both implementations have identical complete input-output tables on \(X=\{0,1\}\).

Their computation-dependency structures differ.

Prove the corresponding observation-fiber impossibility result.

Determine exactly which provenance properties are not reconstructible from the supplied observation.

Do not assume all provenance is inaccessible.

## Correction 5 — Packet-boundedness is not operational isolation

Consider:

\[
f(p,s)=p+s-s.
\]

The output depends extensionally only on \(p\).

The execution can nevertheless access \(s\).

Distinguish:

- Extensional output dependence.
- Actual read dependence.
- Control dependence.
- Data dependence.
- Computational provenance.
- Access permissions.
- Operational isolation.
- Observational noninterference.

Determine which implications hold under which computational assumptions.

Do not use these terms interchangeably.

## Correction 6 — Partial contextual congruence

Investigate a partial operation \(f\) such that:

\[
f(a)=c,
\]

while \(f(b)\) is undefined.

Suppose the protected observation \(d(c)\) is also undefined.

The observations \(d(f(a))\) and \(d(f(b))\) may both be undefined.

Determine whether this suffices for a well-defined quotient operation.

Distinguish:

- Undefined operation.
- Undefined observation.
- Explicit refusal.
- Divergence.
- Failed evaluation.
- Unavailable evidence.

Establish the additional conditions required for a strong congruence on a partial algebra.

## Correction 7 — Decompose K23

Withdraw any treatment of interface-boundary faithfulness as one indivisible commitment.

Investigate separately:

1. Carrier sufficiency.
2. Extensional packet-boundedness.
3. Operational isolation.
4. Enumeration faithfulness.
5. Multiplicity preservation.
6. Computational provenance.
7. Validator independence.
8. Joint compatibility.
9. Temporal alignment.
10. Authorization.
11. Empirical applicability.
12. Resource availability.

For each identify its exact mathematical meaning, required witnesses, and relationship to the others.

Do not assume this list is exhaustive.

## Correction 8 — Reported conservativity does not preserve everything

Review the previous conservativity matrix.

In particular, reconsider claims that:

- Free auxiliary variables automatically preserve execution.
- Explicit definitions automatically preserve termination.
- Model conservativity automatically preserves proof derivability.
- Conservative extensions automatically preserve negative certificates.
- Proof conservativity automatically preserves witness provenance.
- Disjoint extensions automatically have additive execution costs.
- Canonical closure allows reconstruction of the original generating presentation.
- Every pseudometric admits an exact sparse tree presentation.

Repair or withdraw each unsupported entry.

Construct explicit counterexamples.

---

# PART II — CENTRAL FOUNDATIONAL QUESTION

**What can an investigator legitimately establish about the faithfulness of a declared boundary, and what additional observations, structural witnesses, or operations are necessary to distinguish boundary-respecting behavior from behavior that merely produces the same visible results?**

Investigate whether boundary verification can itself be expressed as a demand-relative obstruction problem.

Do not assume that all boundary properties are observable.

Do not assume that an implementation must possess one uniquely correct decomposition.

Do not assume that a declared interface is the actual interface.

---

# PART III — REQUIRED INVESTIGATIONS

## Investigation A — Boundary properties as protected demands

Let \(I\) be a supplied family of implementations or investigative presentations.

Let:

\[
O:I\to R
\]

record the available observations.

Let:

\[
B:I\to Y
\]

represent a specified boundary property.

Investigate:

\[
B=d\circ O.
\]

Prove or refute that exact boundary-property reconstruction is possible precisely when:

\[
O(i)=O(j)
\Rightarrow
B(i)=B(j).
\]

Handle partial observations and partial boundary demands.

Distinguish:

- A boundary violation.
- A witnessed boundary violation.
- An undetectable boundary violation.
- A boundary property invariant under the available observations.
- An unavailable verification procedure.
- A boundary property that has not been precisely defined.

Construct examples where a boundary property is mathematically well-defined but observationally inaccessible.

## Investigation B — Observation versus implementation structure

Construct finite implementation families with identical extensional behavior but different:

- Read traces.
- Computation graphs.
- Dependency structures.
- Evaluation order.
- Intermediate records.
- Resource consumption.
- Witness provenance.

Determine which properties can be recovered from complete input-output tables.

Determine which require additional observations.

Investigate whether the additional observations themselves can have ambiguous provenance.

Do not infer causal or computational structure from extensional equality alone.

## Investigation C — Interventions and distinguishing operations

Let an investigator possess a supplied family of admissible observation operations.

Introduce additional abstract interventions or state-changing operations.

Determine when these operations separate implementations that passive observations cannot distinguish.

Investigate:

- Passive observation.
- State-changing observation.
- Resettable experiments.
- Independent copies.
- Irreversible experiments.
- Unavailable interventions.
- Observational equivalence under all supplied operations.

Prove finite conflict-pair coverage results where applicable.

Construct examples where every available operation fails to distinguish a protected boundary property.

Distinguish the existence of a separating operation from its acquisition and availability.

Use abstract mathematical and computational systems.

## Investigation D — Faithful enumeration and multiplicity

Let:

\[
f:P\to X
\]

map generated representations to admitted occurrences.

Define:

\[
m(x)=|f^{-1}(x)|.
\]

For a supplied weight function \(w:X\to\mathbb R\), investigate:

\[
\sum_{p\in P}w(f(p))
=
\sum_{x\in X}m(x)w(x).
\]

Determine the exact conditions under which:

\[
\sum_{p\in P}w(f(p))
=
\sum_{x\in X}w(x).
\]

Distinguish:

- Equality for one weight function.
- Equality for every nonnegative weight function.
- Equality for every Boolean indicator.
- Equality of total cardinalities.
- Injectivity.
- Surjectivity.
- Bijection.
- Correct multiplicity preservation.

Prove or refute that equality for every singleton indicator forces:

\[
m(x)=1
\]

for every admitted occurrence.

Construct examples of omitted and duplicated occurrences whose aggregate totals agree.

Investigate what additional comparison evidence is needed to establish faithful enumeration.

## Investigation E — Aggregate defect observability

Let:

\[
D\subseteq\{-1,0,1\}^N
\]

be a supplied admissible defect family.

Let:

\[
W:D\to\mathbb R^m
\]

be induced by a real matrix, with observed residuals:

\[
r=W\delta.
\]

Prove or refute:

\[
W|_D\text{ injective}
\iff
\ker W\cap(D-D)=\{0\}.
\]

For a protected demand:

\[
q:D\to Y,
\]

investigate:

\[
W\delta=W\delta'
\Rightarrow
q(\delta)=q(\delta').
\]

Consider the following demands separately:

- Exact defect reconstruction.
- Existence of a negative defect.
- Existence of any nonzero defect.
- Number of negative defects.
- Number of positive defects.
- Unsigned defect count.
- Signed defect balance.
- Locations of disagreements.

Construct minimal sufficient measurement families for small finite examples.

Do not assume full real-linear rank is necessary for finite reconstruction.

Investigate:

\[
W=(1,3,9,\ldots,3^{N-1})
\]

on ternary defect vectors.

Prove or refute injectivity.

Account for:

- Required precision.
- Coefficient magnitude.
- Storage.
- Noise sensitivity.
- Verification cost.
- Number of scalar coordinates.

Distinguish representation dimension from information capacity.

## Investigation F — Signed cancellation and robust detection

Let:

\[
r=\sum_iw_i\delta_i.
\]

Investigate conditions under which:

\[
r=0\Rightarrow\delta=0.
\]

Consider:

- Nonnegative weights.
- Strictly positive weights.
- One-sided defects.
- Mixed-sign defects.
- Arbitrary supplied defect families.
- Multiple weight functions.
- Exact arithmetic.
- Bounded observation error.

Construct examples where cancellation is impossible.

Construct examples where zero-weight occurrences conceal nonzero defects.

Determine the exact separation margin required for robust detection under bounded measurement error.

Distinguish mathematical nonzero residuals from operationally detectable residuals.

## Investigation G — Joint expansion and global compatibility

Generalize the fiberwise expansion construction.

Let:

\[
F_i(M)
\]

be local expansion fibers.

Let shared interfaces impose compatibility constraints between local expansions.

Define the set of globally compatible expansion tuples.

Investigate:

- Nonempty individual fibers.
- Pairwise compatible fibers.
- Joint compatibility.
- Existence of a common extension.
- Uniqueness of a common extension.
- Reconstruction of a common extension.
- Local-to-global obstruction certificates.

Construct examples with:

1. Shared symbols and successful joint conservativity.
2. Disjoint symbols and successful joint conservativity.
3. Individually conservative but jointly inconsistent extensions.
4. Every pair compatible but no globally compatible extension.
5. A globally compatible extension that cannot be efficiently acquired.
6. Multiple incompatible repair proposals despite an available common expansion.

Determine when local compatibility conditions suffice globally.

Expose every structural premise.

## Investigation H — Provenance as an additional representation

Let:

\[
p:I\to P
\]

record computational provenance.

Investigate whether adding provenance to an observation:

\[
O'(i)=(O(i),p(i))
\]

removes previously witnessed boundary obstructions.

Determine when provenance is:

- Sufficient.
- Redundant.
- Incomplete.
- Incorrectly associated.
- Unavailable.
- Expensive.
- Itself observationally ambiguous.

Investigate minimal sufficient provenance for a specified demand.

Distinguish recording a dependency graph from establishing that the graph faithfully describes execution.

Construct examples where an added provenance record is formally sufficient if trusted but does not independently establish its own faithfulness.

Do not assume that self-reported provenance is either necessarily true or necessarily false.

## Investigation I — Boundary refinement and elimination

Let:

\[
\pi:X\to P
\]

be a declared carrier.

Suppose a protected demand \(d\) varies inside a carrier fiber.

Investigate the refinement:

\[
\pi'(x)=(\pi(x),q(x)).
\]

Determine the exact conditions on \(q\) required to remove the obstruction.

Distinguish:

- Necessary separating information.
- Sufficient separating information.
- Least refinement.
- Minimum-cardinality refinement.
- Minimum-cost refinement.
- Operationally obtainable refinement.
- Retention of provenance.

Compare single-valued and set-valued demands.

Investigate when a boundary can be weakened without losing any protected obligation.

Do not assume that more information is always beneficial.

## Investigation J — Warrant and authority boundaries

Use only abstract finite permission and evidence models.

Distinguish:

- A mathematically valid transformation.
- An executable transformation.
- A transformation permitted by a supplied rule.
- A transformation supported by the available evidence.
- A transformation preserving protected obligations.

Construct examples in which these properties diverge.

Determine whether authorization can be derived from mathematical validity alone.

Investigate whether permission, evidence, and preservation can be represented as separate predicates on the same transformation.

Do not infer actual authority from a formal Boolean flag.

Do not introduce an ultimate authority or universal certifier.

## Investigation K — Recursive verification of witnesses

Suppose a boundary property is certified by a witness \(w\).

The witness is checked by a procedure \(V\).

Investigate the further demand that \(V\) itself faithfully implements its declared verification rule.

Distinguish:

- Mathematical validity of a certificate.
- Correctness of a verifier.
- Correct execution of the verifier.
- Faithful association of the certificate with the target.
- Availability of the verification result.
- Trust in the observation channel.

Determine whether recursive verification necessarily produces an infinite regress.

Construct examples of:

- Finite verification chains.
- Circular verification.
- Shared failure modes.
- Independently checkable certificates.
- Verification relative to explicitly supplied trusted primitives.
- Verification that remains incomplete.

Do not assume that every verification chain must terminate.

Do not assume that a finite chain establishes absolute certainty.

Identify precisely what is established relative to the retained commitments.

---

# PART IV — PAPER INTEGRATION

Analyze the supplied LGGR papers, including the newly introduced material.

Retain the previous LGGR I and II results.

Do not assume that a later paper supersedes an earlier result merely because of its position in the series.

## A. Extract atomic mathematical claims

For every substantial claim identify:

- Paper and section.
- Original terminology.
- Exact mathematical statement.
- Supplied objects.
- Premises.
- Conclusion.
- Proof or reported verification.
- Counterexamples.
- Scope limitations.
- Empirical commitments.
- Operational commitments.

Do not silently strengthen the paper's claim.

## B. Reconcile with the foundational calculus

Classify every substantial result as:

- IDENTICAL
- SPECIALIZATION
- GENERALIZATION
- INDEPENDENT
- CONFLICT
- UNPROVED CONNECTION
- OPERATIONAL REALIZATION
- EMPIRICAL COMMITMENT
- REDUNDANT PRESENTATION

Supply an explicit translation or reduction for every claimed mathematical equivalence.

Common terminology is not sufficient evidence of equivalence.

## C. Investigate reverse reductions

For each paper construction ask:

1. Can the paper result be derived from the current foundational calculus?
2. Can the foundational result be derived from the paper construction?
3. Does either direction require additional premises?
4. Does either direction lose information?
5. Does either direction lose computational availability?
6. Are the results genuinely equivalent?
7. Does one strictly generalize the other?

Record failed reductions.

## D. Extract mathematical operations

Identify recurring operations such as:

- Comparison.
- Projection.
- Refinement.
- Elimination.
- Reconstruction.
- Closure.
- Expansion.
- Reduct.
- Compatibility checking.
- Witness transport.
- Obstruction detection.
- Certificate verification.
- Aggregation.
- Residual extraction.

Determine whether these operations have exact composition laws.

Do not classify them as categorical, algebraic, or operadic without establishing the required laws.

## E. Eliminate redundant constructions

Where multiple constructions express the same mathematical content, identify:

- Shared core.
- Different supplied premises.
- Different operational properties.
- Different protected demands.
- Different verification costs.
- Different information retention.
- Different applicability domains.

Recommend elimination only when the relevant protected obligations survive.

Do not eliminate a representation merely because its theorem is mathematically redundant if it retains distinct operational value.

## F. New mathematical consequences

Attempt to derive results that are not explicitly present in either the supplied papers or the previous investigations.

Every new result must have:

- Exact statement.
- Explicit premises.
- Complete proof or clearly identified proof obligation.
- Smallest known countermodel to an overgeneralization.
- Relationship to the existing calculus.

Do not invent novelty by renaming established constructions.

---

# PART V — CROSS-DOMAIN TESTS

Test only the constructions that survive the mathematical investigations.

Use the following domains:

1. Baking: abstract ingredient records, measurement boundaries, and derived quantities.
2. Chemistry: abstract finite conservation constraints and latent representations.
3. Oncology: strictly abstract heterogeneous observation models, with no clinical recommendations.
4. Mathematical proof: proof boundaries, dependency provenance, and certificate checking.
5. Experimental comparisons: separately produced local records, comparison operations, and interval association.
6. Finite probability and quantum representations: marginal compatibility, aggregate observability, and admissible joint representations.
7. Computation: execution traces, contextual equivalence, dependency graphs, and faithful enumeration.

For every domain identify:

- What is observed.
- What is declared.
- What is reconstructed.
- What remains indistinguishable.
- What additional evidence could remove the obstruction.
- Which mathematical results transfer.
- Which domain-specific premises remain necessary.

Do not infer a shared ontology from shared mathematical structure.

---

# PART VI — THREE-ROLE ADVERSARIAL REVIEW

## Reviewer

Identify the strongest exact results.

Expose every premise and protected demand.

Distinguish mathematical existence, operational availability, and empirical warrant.

## Adversary

Attempt to refute every substantial claim.

Search specifically for:

- Hidden completed implementation families.
- Hidden observation completeness.
- Hidden identity across records.
- Hidden common carriers.
- Hidden evaluator independence.
- Hidden computational determinism.
- Hidden reset assumptions.
- Hidden provenance faithfulness.
- Hidden enumeration faithfulness.
- Hidden symbol-disjointness necessity.
- Hidden pairwise-to-global implications.
- Hidden full-rank necessity.
- Hidden exact arithmetic.
- Hidden infinite precision.
- Hidden resource assumptions.
- Hidden proof-system completeness.
- Hidden verifier correctness.
- Hidden universal authority.
- Extensional behavior confused with execution.
- Output independence confused with access isolation.
- Aggregate equality confused with pointwise equality.
- Pairwise separation confused with collective separation.
- Agreement confused with passing success.
- Product failure confused with carrier obstruction.
- Formal preservation confused with empirical adequacy.
- Witness existence confused with witness acquisition.
- A reported proof confused with an independently checked proof.
- Sufficient conditions promoted into necessary conditions.
- Mathematical equivalence confused with implementation equivalence.
- A paper's terminology confused with a new mathematical primitive.

Construct explicit countermodels.

## Response

Repair, weaken, or withdraw every attacked claim.

Preserve the exact surviving mathematical content.

Do not defend an attractive unification against a valid counterexample.

---

# PART VII — REQUIRED OUTPUT

## A. Revised commitment ledger

Retain previous identifiers where appropriate.

Decompose K23 into independently assessable commitments.

For every commitment record:

- Precise meaning.
- Level.
- Dependencies.
- Status.
- Eliminability.
- Consequence of elimination.

## B. Corrections ledger

Respond individually to Corrections 1–8.

Supply exact mathematical justification.

## C. Exact theorem ledger

For every theorem provide:

- Identifier.
- Statement.
- Premises.
- Complete proof.
- Scope.
- Limitations.
- Relationship to earlier results.

## D. Countermodel ledger

For every countermodel provide:

- Identifier.
- Target claim.
- Explicit structure.
- Exact evaluation.
- Refuted implication.
- Scope.

## E. Paper reconciliation ledger

For every substantial supplied paper result provide:

- Source.
- Exact claim.
- Classification.
- Corresponding foundational result.
- Forward reduction.
- Reverse reduction.
- Additional premises.
- Information loss.
- Operational differences.
- Verification status.
- Remaining obstruction.

## F. Reusable mathematical constructions

For every surviving construction provide:

- Inputs.
- Warrants.
- Transformation.
- Output.
- Preservation theorem.
- Reflection theorem.
- Composition laws.
- Failure conditions.
- Verification status.
- Acquisition status.

## G. Antibody ledger

For every invalid inference pattern provide:

- Invalid inference.
- Counterexample.
- Corrected inference.
- Required premises.
- Scope.

## H. Boundary-verification matrix

For every investigated boundary property identify whether it can be established from:

- Aggregate verdicts.
- Complete verdict tables.
- Passive observations.
- Additional abstract interventions.
- Read traces.
- Dependency graphs.
- Structural proofs.
- Explicit certificates.
- Exhaustive finite enumeration.
- Supplied empirical warrants.

Mark every unsupported implication.

## I. Cross-domain findings

Identify only mathematical constructions surviving the seven domain tests.

## J. Consolidation ledger

Identify:

- Results that should remain distinct.
- Results that can be unified.
- Results that are mathematically redundant.
- Results that are operationally valuable despite mathematical redundancy.
- Results that conflict.
- Results that require additional investigation.

Do not discard historical provenance.

## K. Earliest unresolved boundary

Identify the earliest actual unresolved commitment.

Do not assume that K23 remains the earliest boundary after decomposition.

## L. Next investigation

Return exactly one foundational question arising from the actual unresolved boundary.

---

# FINAL INSTRUCTION

The investigation now proceeds in two directions.

From below, construct mathematics from explicitly witnessed distinctions, comparisons, constraints, and obstructions.

From above, decompose independently developed mathematical research into its smallest defensible constructions.

Where the two directions meet, establish exact translations.

Where they disagree, preserve the disagreement as an obstruction.

Where they duplicate one another, identify the common mathematical core.

Where an existing construction introduces an unnecessary commitment, eliminate it if the protected obligations survive.

Where the foundational calculus lacks sufficient expressive or operational capacity, identify the missing structure rather than pretending that the existing calculus is complete.

Do not merely assimilate the papers.

Use them to attack, test, extend, and compress the developing foundations.

Determine whether the same small collection of mathematical operations can account for their surviving content.

Do not assume that it can.

Expose every remaining commitment.

Do not manufacture closure.

---

# 7. Where this is heading

The distinction between One, Aleph, LGGR, LFI, CODA and the eventual IR is becoming less dependent on their original names.

| Research component | Emerging mathematical responsibility |
|---|---|
| One | Witnessed distinctions and their legitimate relations |
| Aleph | Structure generation and representation |
| LGGR | Compatibility and obstruction under composition |
| LFI | Demand-relative information sufficiency and elimination |
| CODA | Warranted transformation, refusal and revision |
| Lift | Conservative introduction of structure |
| Forget | Protected elimination of structure |
| IR | Executable realization and normalization |

These are provisional correspondences, not established reductions.

The goal of introducing the remaining papers should be to determine whether these responsibilities genuinely require separate mathematical systems or whether they can be expressed using a much smaller calculus.

In particular, the two rules are becoming more precise:

\[
\boxed{
\begin{aligned}
&1.\quad\text{Remove obstruction.}\\
&2.\quad\text{Otherwise, build structure.}
\end{aligned}
}
\]

But both rules now carry substantial mathematical obligations.

Removing an obstruction must not silently replace the original demand.

Building structure must distinguish conservative consequences from independent assumptions.

The remaining papers and code should be tested against those obligations.

**Verification and limitations:** I have reviewed Gemini's response against the supplied LGGR I and II material. The new mathematical results above are manually proved or supported by explicit countermodels; they have not been checked in Lean. I have not reviewed LGGR III–VIII yet. Introducing those papers in pairs is my proposed sequencing decision, not a derived dependency order. No repository changes have been made.

---
## RESPONSE

# FOUNDATIONAL INVESTIGATION 009 — RESPONSE
## Bottom-Up Boundary Calculus & Top-Down Reconciliation of LGGR I–IV

### Preliminary Discipline

Every correction in Part I (Corrections 1–8) is accepted, including the decomposition of `K23` into twelve distinct boundary obligations and the explicit refutation of eight overclaims in Investigation 008's conservativity matrix. Both **LGGR III** (v1.5.3) and **LGGR IV** (v0.2.0) are treated strictly as candidate mathematical knowledge alongside **LGGR I** (v1.2.5) and **LGGR II** (v1.3.2); all Lean/Python results reported inside those papers are explicitly tagged **REPORTED IN PAPER (NOT EXECUTED HERE)** and separated from theorems proved directly below. Part VI (Three-Role Adversarial Review) precedes the twelve required ledgers (**Part VII A–L**).

---

## PART VI — THREE-ROLE ADVERSARIAL REVIEW

### 1. Reviewer (Strongest Exact Results & Premises)

1. **`T_joint_fib` (Fiberwise Joint Conservativity):** For extensions $T_1, \dots, T_k$ of $T_0$ with local expansion fibers $F_i(M) = \{N_i : r_i(N_i) = M\}$ and shared-interface restrictions $s_{i, z} : F_i(M) \to B_z$, under the gluing correspondence $\operatorname{Mod}(\bigcup_i T_i) \cong \bigsqcup_M F_{1\dots k}(M)$, joint model conservativity holds **iff** $\forall M \in \operatorname{Mod}(T_0),\ F_{1\dots k}(M) \neq \emptyset$ (for $k = 2$: $\forall M,\ s_1(F_1(M)) \cap s_2(F_2(M)) \neq \emptyset$). Namespace disjointness is strictly sufficient, NOT necessary (`CM_same_sym`), and pairwise compatibility does NOT imply $k$-way compatibility (`CM_pair_no_glob`).
2. **`T_mc_cc_R` (Exact Collective Separation Criterion for Consequence $\Rightarrow$ Model Conservativity):** Over $(\mathcal{H}, \mathcal{C}, \models)$ (`|H| ≥ 2`), consequence conservativity implies model conservativity for every non-empty $A \subseteq \mathcal{H}$ **iff** every single element $h^* \in \mathcal{H}$ is separated from $\mathcal{H} \setminus \{h^*\}$ by some $c_{h^*} \in \mathcal{C}$ ($\forall h \neq h^*, h \models c_{h^*}$ and $h^* \not\models c_{h^*}$); detecting $A = \emptyset$ additionally requires $\operatorname{Mod}(\mathcal{C}) \subsetneq \mathcal{H}$. Pairwise separation is strictly insufficient (`CM_pair_sep`).
3. **`T_ctx_R` (Strong Partial-Algebra Congruence):** Separating expression-definedness ($\downarrow_{\text{expr}}$) from observation-definedness ($\downarrow_{\text{obs}}$) inside Kleene contextual equivalence yields a genuine **strong congruence** making quotient partial operations well-defined (`CM_part_op` resolved).
4. **`T_enum` (Faithful Enumeration via Singleton Indicators):** For finite $f : P \to X$ with $m(x) = |f^{-1}(x)|$, $\sum_P w(f(p)) = \sum_X m(x) w(x)$ for all $w$; equality holds for all singleton indicators $\mathbf{1}_{x_0}$ **iff** $m(x) = 1$ everywhere (**bijection**). Equality on one weight function or total cardinality fails to rule out simultaneous omission and duplication (`CM_dup_omit`).
5. **`T_agg` & `T_cancel` (Aggregate Defect Reconstruction & Noise Margin):** $W|_D$ is injective on $D \subseteq \{-1, 0, 1\}^N$ **iff** $\ker W \cap (D - D) = \{0\}$; demand-relative recovery holds iff $W\delta = W\delta' \Rightarrow q(\delta) = q(\delta')$. Balanced ternary $W_3 = (1, 3, \dots, 3^{N-1})$ is injective on $\{-1, 0, 1\}^N$ using 1 scalar coordinate, at cost $\lceil N \log_2 3 \rceil$ bits of precision and $3^{-N}$ noise sensitivity. Under bounded error $|\tilde{r} - r| \le \eta$, robust detection of $\delta \neq 0$ holds **iff** $\mu(W, D) := \min_{\delta \in D \setminus \{0\}} |W\delta| > 2\eta$.
6. **`T_new_overlap` (New Synthesis Theorem Bridging `LGGR IV Prop 5.4`, `R5`, and `T13R`):** For nonempty finite sets $T_1, \dots, T_B \subseteq U$, the simplex $L^1$ minimum $J^* = 2(B - k^*)$ vanishes iff $\bigcap T_b \neq \emptyset$, equals the universal constant **$J^* = 2$** on every minimal $n$-ary obstruction family (`R5a`), and is non-increasing under any quotient $q : U \to Q$ ($J^*_Q \le J^*_U$), with complete collapse $J^*_Q = 0 < J^*_U$ occurring **iff** some fiber $q^{-1}(z)$ hosts a concealed obstruction (`z ∈ Δ_q({T_b})`).
7. **Top-Down `LGGR IV` Contribution (Infinitary / Completion Obstructions):** Moving-witness collision criterion (`Theorem 2.1` + `Remark 2.2`: $\forall x \neq y\, \exists n \not\Rightarrow \exists n\, \forall x \neq y$); $3x + 1 \equiv 0 \pmod{2^n}$ separating finite-stage solvability, compatible-thread completion ($\mathbb{Z}_2$), and original-carrier realization ($\mathbb{Z}$); and **image-faithful reflection** (`Criterion 5.1`), which strictly weakens our `T12R`'s pointwise reflection `(RF)` for non-injective embeddings!

### 2. Adversary (Attacks & Hidden-Commitment Catches)

1. **Attack 1 (Hidden Gluing Correspondence in `T_joint_fib`):** Proving $T_1 \cup T_2$ is conservative iff $F_{12}(M) \neq \emptyset$ presupposes that every compatible pair $(N_1, N_2)$ on interface $B$ actually **defines a valid model of $T_1 \cup T_2$**! Countermodel: if $T_1 \cup T_2$ contains an emergent interaction rule on $(z_1, z_2)$ not captured in $B$, $F_{12}(M) \neq \emptyset$ does not yield a model of $T_1 \cup T_2$.
2. **Attack 2 (Hidden Verifier Faithfulness & Float/Substrate Collapse — `LGGR III §5` + `Investigation K`):** Even when a boundary property has an explicit mathematical witness (`r = W δ`, `E_1, E_2, E_G`, or `exp(-λ C)`), checking it with a **finite-precision or buggy verifier** silently destroys exact guarantees (`-1/10^400 → -0.0` passes sign checks; `exp(-1000) → 0.0` mimics exact zero!), and checking the verifier itself initiates recursive verification (`Investigation K`).
3. **Attack 3 (Hidden Self-Reported Provenance Trap — `Investigation H`):** Appending a provenance record $p(i)$ to $O'(i) = (O(i), p(i))$ removes the `CM_prov_strong` fiber obstruction **ONLY IF $p(i)$ is faithfully bound to execution**! A self-reported or forged dependency log (`p_fake(B) = p(A)`) restores the exact same fiber collision at the provenance level!
4. **Attack 4 (Hidden Injectivity / Saturation Assumption When Comparing `T12R` to `LGGR IV Criterion 5.1`):** In our previous `T12R`, reflection `(RF)` required *every* preimage $x$ of a valid $y$ to satisfy $R_X(x)$. `LGGR IV`'s `valid_reflection_iff` proves that existential original-carrier recovery requires ONLY **image faithfulness** ($\exists x$ valid preimage $\iff$ valid $y \land \exists x$ preimage), which holds even for non-injective $\eta$ with mixed valid/invalid preimages!
5. **Attack 5 (Overgeneralizing `T_new_overlap` Drop $J^*_Q < J^*_U$):** A quotient can strictly lower $J^*$ (`J^*_Q < J^*_U`) without concealing the obstruction completely ($0 < J^*_Q < J^*_U$, e.g. merging 2 of 3 disjoint singletons drops $J^*$ from `4` to `2` while leaving $\bigcap q(T_b) = \emptyset$).

### 3. Response (Repairs, Weakenings & Withdrawals)

- **Attack 1 accepted:** `T_joint_fib` explicitly lists the gluing-correspondence premise ($\operatorname{Mod}(\bigcup T_i) \cong \bigsqcup_M F_{1\dots k}(M)$).
- **Attack 2 accepted:** Verifier substrate fidelity (`LGGR III` exact-vs-float) and stopping recursive verification (`Investigation K`) converge with `LGGR IV`'s finite-stage-vs-carrier reflection as our **earliest unresolved boundary** (Section K) and single next question (Section L)!
- **Attack 3 accepted:** Investigation H explicitly distinguishes *formal sufficiency of a provenance schema* from *faithfulness of provenance capture* (`CM_fake_prov`).
- **Attack 4 accepted:** Section E records `LGGR IV Criterion 5.1` as a genuine **GENERALIZATION** of `T12R`'s existential backward reflection to non-injective maps!
- **Attack 5 accepted:** `T_new_overlap(3)` states the exact `iff` solely for complete collapse $J^*_Q = 0 < J^*_U$, pairing it with the partial-drop countermodel (`4 → 2`).

---

## PART VII — REQUIRED OUTPUT

### A. Revised Commitment Ledger (Decomposing `K23`)

*(Retaining `K1`–`K22`; **WITHDRAWING indivisible `K23`** and decomposing it into twelve independently assessable obligations `K23.1`–`K23.12`; adding `K24` strictly for the newly isolated verifier-base / completion-reflection boundary.)*

| ID | Precise Meaning | Level | Dependencies | Status | Eliminable? | Consequence of Elimination |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **K1–K22** | Retained from Inv. 008 (`K21` withdrawn; `K14` upgraded to strong partial congruence `T_ctx_R`; `K22` joint conservativity upgraded from disjointness to fiberwise compatibility `T_joint_fib`) | Instrument / Target | As in Inv. 008 | **SUPPLIED / PROVED / OPEN** | As in Inv. 008 | As in Inv. 008. |
| **K23** | Indivisible "interface-boundary faithfulness" | — | — | **WITHDRAWN & DECOMPOSED** | Replaced by `K23.1`–`K23.12` | Conflated extensional, operational, provenance, and governance checks (`CM_iso`, `CM_prov_strong`). |
| **K23.1** | *Carrier sufficiency* ($\exists d,\ E_G = d \circ \pi$) | Target (extensional) | `K9` | **DEFINED / PROVED** (`LGGR II Thm 3`) | No, for report-only decoding | Carrier-fiber collision blocks all report-only decoders. |
| **K23.2** | *Extensional packet-boundedness* ($\pi(x)=\pi(y) \Rightarrow E(x)=E(y)$) | Target (extensional) | `K9` | **DEFINED / PROVED** (`LGGR I §8`) | Yes if evaluator not required to factor | Local product loses fiber invariance (`outside_packet_product`). |
| **K23.3** | *Operational isolation* (execution accesses no state outside declared carrier) | Operational (intensional) | Execution trace model | **DEFINED / OPEN** (acquisition) | Yes if only extensional noninterference matters | Cannot rule out cancel-out reads `f(p,s) = p + s - s` (`CM_iso`). |
| **K23.4** | *Enumeration faithfulness* (`G1`: bijection $f : P \to X$, $m(x) = 1$) | Operational / Structural | Finite path lists | **PROVED** (`T_enum`, `LGGR I §3`) | Yes only if weights are identically `0` on mismatch | Silent path double-counting or omission (`CM_dup_omit`). |
| **K23.5** | *Multiplicity preservation* ($m(x) = m_{\text{intended}}(x)$) | Structural | Counting on $X$ | **PROVED** (`T_enum`) | Yes for idempotent demands | Breaks weighted path sums `Z_E`. |
| **K23.6** | *Computational provenance* (actual dependency graph/trace producing output) | Operational (intensional) | Trace instrumentation | **DEFINED / OPEN** (faithfulness) | Yes for pure I/O demands | Cannot separate independent computation from copying (`CM_prov_strong`). |
| **K23.7** | *Validator independence* (declared non-dependency between $E_1, E_2, E_G$) | Operational / Structural | `K23.6` | **DEFINED / OPEN** | Yes if only sample agreement $\Delta_E = 0$ is demanded | Cannot rule out covert validator copying (`LGGR II §2.3`). |
| **K23.8** | *Joint compatibility* ($\forall M,\ F_{1\dots k}(M) \neq \emptyset$) | Structural | Local fibers + gluing map | **PROVED** (`T_joint_fib`) | No, for joint conservativity | Locally conservative extensions clash globally (`CM_joint_nc`, `CM_pair_no_glob`). |
| **K23.9** | *Temporal / interval alignment* (`G_time`: checks evaluate same stage/interval) | Empirical / Operational | Clock or stage index | **SUPPLIED** (`LGGR II §4`) | Yes for timeless/static objects | Cross-interval comparison mixes incomparable states. |
| **K23.10** | *Authorization* (`G_auth`: permission under supplied governance rule) | Normative / External | Permission predicate | **SUPPLIED** (`LGGR II §4`, Inv. J) | Yes in pure math; no in governed action | Valid transformation may still be unauthorized (`CM_auth`). |
| **K23.11** | *Empirical applicability* (formal model faithfully describes target world) | Empirical | External calibration/tests | **OPEN / EXTERNAL** | No, for real-world claims | Internal validity never certifies external truth (`LGGR I §9`). |
| **K23.12** | *Resource availability* (precision, budget, reset/interventions available) | Operational | Cost/precision model | **PROVED** (`T_agg`, `LGGR III §5`) | No in bounded/float systems | Binary64 underflow/sign collapse (`-1/10^400 → -0.0`) or exponential query cost (`T_fsa`). |
| **K24** | **Trusted Verification Base & Exact Stage/Carrier Reflection** (NEW: grounding base verifier execution & finite-stage-to-carrier descent without infinite regress) | Foundational boundary | `K15`, `K23.12`, `LGGR III/IV` | **OPEN** (earliest boundary, §K) | No — removing leaves verification circular or completion-laundered | Infinite verifier regress (Inv. K), float-zero laundering (`LGGR III §5`), completion laundering (`LGGR IV §5.3`)! |

---

### B. Corrections Ledger (Corrections 1–8)

| # | Correction | Verdict | Exact Mathematical Justification |
| :--- | :--- | :--- | :--- |
| **1** | Disjointness sufficient, not necessary | **ACCEPTED & WITHDRAWN** | Withdrew "iff" in `T_joint_disj`. Witness `CM_same_sym` ($T_0: x\in\{0,1\},\ T_1: z=x,\ T_2: z=x$) shares $z$ yet is jointly conservative! Separated all 7 notions (disjointness, shared-symbol agreement, compatible interpretations, compatible witnesses, joint model/proof conservativity, operational compatibility). |
| **2** | Fiberwise joint expansion (`T_joint_fib`) | **ACCEPTED & PROVED** | Proved $\text{joint model-conservative} \iff \forall M,\ F_{12}(M) \neq \emptyset \iff \forall M,\ s_1(F_1(M)) \cap s_2(F_2(M)) \neq \emptyset$ under gluing correspondence, generalized to $k$ extensions with multiple interfaces (`T_joint_k`), and proved pairwise $\not\Rightarrow$ global via `CM_pair_no_glob` (`a=b, b=c, c≠a`). |
| **3** | Pairwise vs. collective expressive separation (`T_mc_cc_R`) | **ACCEPTED & PROVED** | Verified `CM_pair_sep` (`a:(1,0), b:(0,1), c:(1,1)` has $\operatorname{Th}(\{a,b,c\}) = \operatorname{Th}(\{a,b\}) = \emptyset$). Proved exact criterion: collective separation of all non-empty proper subsets $\iff$ for every $h^* \in \mathcal{H}$, $\exists c_{h^*} \in \mathcal{C}$ true on $\mathcal{H}\setminus\{h^*\}$ and false on $h^*$ (plus $\operatorname{Mod}(\mathcal{C}) \subsetneq \mathcal{H}$ to detect $A = \emptyset$). |
| **4** | Complete verdict tables & provenance (`CM_prov_strong`) | **ACCEPTED & PROVED** | Replaced LGGR II's differing-vector example with Implementation A (`E_1(x)=x, E_G(x)=x, E_2(x)=1`) vs Implementation B (`E_G(x)=x, E_1:=E_G, E_2=1`) having **identical complete tables** on `{0, 1}`. Proved observation-fiber impossibility (`T_bnd`), while noting provenance IS partially observable whenever an implementation emits values outside `im(E_G)`. |
| **5** | Packet-boundedness $\neq$ operational isolation | **ACCEPTED** | Analyzed `f(p, s) = p + s - s` (`CM_iso`): extensionally packet-bounded and noninterfering, yet reads `s` (fails operational isolation and read-independence!). Separated all 8 dependence/isolation notions explicitly. |
| **6** | Partial contextual strong congruence (`T_ctx_R`) | **ACCEPTED & PROVED** | Accepted `CM_part_op` ($f(a)=c, f(b)\uparrow, d(c)\uparrow$: equal undefined observations yet unequal operation definedness). Repaired `T_ctx` → `T_ctx_R` separating expression-definedness $\downarrow_{\text{expr}}$ from observation-definedness $\downarrow_{\text{obs}}$; separated all 6 failure/undef modes. |
| **7** | Decompose `K23` | **ACCEPTED** | Withdrew indivisible `K23`; decomposed into 12 independently assessable obligations `K23.1`–`K23.12` (Section A & Matrix H), not claimed exhaustive. |
| **8** | Eight overclaims in Investigation 008's conservativity matrix | **ACCEPTED & REPAIRED** | Withdrew/narrowed all 8 unsupported entries with explicit counterexamples (`CM_c8_1` through `CM_c8_8` in Section D — including Buneman 4-point proof that $C_4$ has NO exact sparse tree metric presentation!). |

---

### C. Exact Theorem Ledger

#### `T_joint_fib` — Fiberwise Joint Conservativity (2-Fold and $k$-Fold) [**PROVED — CONDITIONAL ON GLUING**]
- **Statement:** Let $T_1, \dots, T_k$ be extensions of $T_0$ with reducts $r_i : \operatorname{Mod}(T_i) \to \operatorname{Mod}(T_0)$, fibers $F_i(M) := \{N_i \in \operatorname{Mod}(T_i) : r_i(N_i) = M\}$, and shared interface constraints $\mathcal{Z}$ where each shared component $z \in \mathcal{Z}$ links a subset $J_z \subseteq \{1, \dots, k\}$ via maps $s_{i, z} : F_i(M) \to B_z$. Define the global joint fiber $F_{1\dots k}(M) := \{(N_1, \dots, N_k) \in \prod_{i=1}^k F_i(M) : \forall z \in \mathcal{Z},\ \forall i, j \in J_z,\ s_{i, z}(N_i) = s_{j, z}(N_j)\}$. Assume the **gluing correspondence**: $\operatorname{Mod}(\bigcup_{i=1}^k T_i) \cong \bigsqcup_{M \in \operatorname{Mod}(T_0)} F_{1\dots k}(M)$ respecting $r$. Then $\bigcup_{i=1}^k T_i$ is model-conservative over $T_0$ **if and only if** $\forall M \in \operatorname{Mod}(T_0),\ F_{1\dots k}(M) \neq \emptyset$. For $k = 2$ with one interface $B$, this is equivalent to $\forall M \in \operatorname{Mod}(T_0),\ s_1(F_1(M)) \cap s_2(F_2(M)) \neq \emptyset$.
- **Proof:** By the gluing correspondence, $M \in r(\operatorname{Mod}(\bigcup_i T_i)) \iff F_{1\dots k}(M) \neq \emptyset$. Quantifying over all $M \in \operatorname{Mod}(T_0)$ yields $r(\operatorname{Mod}(\bigcup_i T_i)) = \operatorname{Mod}(T_0) \iff \forall M,\ F_{1\dots k}(M) \neq \emptyset$. For $k = 2$, $(N_1, N_2) \in F_{12}(M) \iff \exists b \in B,\ b = s_1(N_1) = s_2(N_2) \iff s_1(F_1(M)) \cap s_2(F_2(M)) \neq \emptyset$. $\blacksquare$
- **Relationship:** Strictly generalizes `T_joint_disj` (which is the special case $|B| = 1$, i.e. empty shared interface!).

#### `T_mc_cc_R` — Exact Collective-Separation Criterion for Consequence $\Rightarrow$ Model Conservativity [**PROVED**]
- **Statement:** Let $(\mathcal{H}, \mathcal{C}, \models)$ be a satisfaction system with $|\mathcal{H}| \ge 2$. The condition $\forall A \subseteq \mathcal{H},\ (\operatorname{Th}(A) = \operatorname{Th}(\mathcal{H}) \Rightarrow A = \mathcal{H})$ (where $\operatorname{Th}(A) := \{c \in \mathcal{C} : \forall h \in A,\ h \models c\}$) holds **if and only if** for every $h^* \in \mathcal{H}$, there exists $c_{h^*} \in \mathcal{C}$ such that ($\forall h \in \mathcal{H} \setminus \{h^*\},\ h \models c_{h^*}$) AND ($h^* \not\models c_{h^*}$). (For $|\mathcal{H}| = 1$, the condition for $A = \emptyset$ holds iff $\exists c \in \mathcal{C}$ falsified by the unique element of $\mathcal{H}$.)
- **Proof:** `(\Rightarrow)` Fix $h^* \in \mathcal{H}$ and set $A := \mathcal{H} \setminus \{h^*\} \subsetneq \mathcal{H}$. Since $A \neq \mathcal{H}$, we have $\operatorname{Th}(A) \neq \operatorname{Th}(\mathcal{H})$; as $A \subseteq \mathcal{H} \implies \operatorname{Th}(\mathcal{H}) \subseteq \operatorname{Th}(A)$, pick $c_{h^*} \in \operatorname{Th}(A) \setminus \operatorname{Th}(\mathcal{H})$. Then every $h \in \mathcal{H}\setminus\{h^*\}$ satisfies $c_{h^*}$, while some element of $\mathcal{H}$ (necessarily $h^*$) falsifies $c_{h^*}$.
  `(\Leftarrow)` Let $A \subsetneq \mathcal{H}$ be any proper subset (empty or non-empty!). Pick $h^* \in \mathcal{H} \setminus A$. Then $A \subseteq \mathcal{H} \setminus \{h^*\}$, so every $h \in A$ satisfies $c_{h^*}$ (vacuously if $A = \emptyset$), hence $c_{h^*} \in \operatorname{Th}(A)$, while $h^* \not\models c_{h^*}$ gives $c_{h^*} \notin \operatorname{Th}(\mathcal{H})$. Thus $\operatorname{Th}(A) \neq \operatorname{Th}(\mathcal{H})$. $\blacksquare$

#### `T_ctx_R` — Strong Congruence on Partial Algebras [**PROVED**]
- **Statement:** Let $(A, \mathcal{O})$ be a partial algebra, $\mathcal{K}$ a family of partial contexts closed under enclosing every $f \in \mathcal{O}$ with $[\cdot] \in \mathcal{K}$, and $d : A \rightharpoonup Y$ a partial observation. Define $a \equiv^{\text{strong}}_{\mathcal{K}, d} b \iff \forall K \in \mathcal{K},\ (K[a]\downarrow_{\text{expr}} \iff K[b]\downarrow_{\text{expr}}) \land \bigl(K[a]\downarrow_{\text{expr}} \Rightarrow [(d(K[a])\downarrow_{\text{obs}} \iff d(K[b])\downarrow_{\text{obs}}) \land (d(K[a])\downarrow_{\text{obs}} \Rightarrow d(K[a]) = d(K[b]))]\bigr)$. Then $\equiv^{\text{strong}}_{\mathcal{K}, d}$ is the **unique coarsest strong congruence** on $(A, \mathcal{O})$ preserving both expression-definedness and partial observation $d$ (so every quotient partial operation $\bar{f}([a]) := [f(a)]$ is well-defined).
- **Proof:** Equivalence relation is immediate. Fix any $f \in \mathcal{O}$ and $a \equiv^{\text{strong}}_{\mathcal{K}, d} b$: applying the definition to $K[\cdot] = f(\vec{c}_1, \cdot, \vec{c}_2) \in \mathcal{K}$ (via enclosing closure of $[\cdot]$) gives $f(\vec{c}_1, a, \vec{c}_2)\downarrow_{\text{expr}} \iff f(\vec{c}_1, b, \vec{c}_2)\downarrow_{\text{expr}}$; when defined, applying the definition to $K[f(\vec{c}_1, \cdot, \vec{c}_2)] \in \mathcal{K}$ for all $K \in \mathcal{K}$ gives $f(\vec{c}_1, a, \vec{c}_2) \equiv^{\text{strong}}_{\mathcal{K}, d} f(\vec{c}_1, b, \vec{c}_2)$. Coarseness follows by structural induction on $K \in \mathcal{K}$. $\blacksquare$

#### `T_bnd` — Boundary-Property Reconstruction Criterion (Investigation A) [**PROVED**]
- **Statement:** For implementation set $I$, partial/total observation map $O : I \rightharpoonup R$, and boundary property $B : I \rightharpoonup Y$ (with $Y \neq \emptyset$ if totalizing off $O(I)$): a deterministic decoder $d : O(I) \rightharpoonup Y$ satisfying Kleene equality $d(O(i)) \simeq B(i)$ for all $i \in \operatorname{dom}(O)$ exists **if and only if** $\forall i, j \in \operatorname{dom}(O),\ O(i) = O(j) \implies B(i) \simeq B(j)$ (matching both definedness and value!).
- **Proof:** Direct fiber-constancy criterion (specialization of `T4` / `LGGR III Theorem 3` to Kleene-equal partial maps). $\blacksquare$

#### `T_enum` — Faithful Enumeration & Multiplicity Characterization (Investigation D) [**PROVED**]
- **Statement:** Let $P, X$ be finite sets, $f : P \to X$, and $m(x) := |f^{-1}(x)|$.
  1. For every weight function $w : X \to \mathbb{R}$, $\sum_{p \in P} w(f(p)) = \sum_{x \in X} m(x) w(x)$.
  2. $\sum_{p \in P} w(f(p)) = \sum_{x \in X} w(x)$ holds for every singleton indicator $w = \mathbf{1}_{x_0}$ ($x_0 \in X$) **iff** it holds for every $w : X \to \mathbb{R}$ **iff** $\forall x \in X,\ m(x) = 1$ (**$f$ is a bijection**).
- **Proof:** (1) Partition $P = \bigsqcup_{x \in X} f^{-1}(x)$; each $p \in f^{-1}(x)$ contributes $w(x)$, totaling $m(x) w(x)$. (2) Evaluating (1) at $w = \mathbf{1}_{x_0}$ yields $m(x_0) = 1$ for every $x_0 \in X$, which is bijectivity of $f$; conversely, $m \equiv 1$ gives $\sum_P w(f(p)) = \sum_X w(x)$ for all $w$. $\blacksquare$

#### `T_agg` & `T_cancel` — Aggregate Defect Reconstruction, Balanced Ternary Injectivity & Robust Margin (Investigations E & F) [**PROVED**]
- **Statement:** Let $D \subseteq \{-1, 0, 1\}^N$ and $W \in \mathbb{R}^{m \times N}$.
  1. $W|_D$ is injective **iff** $\ker W \cap (D - D) = \{0\}$.
  2. A protected demand $q : D \to Y$ is recoverable from $W\delta$ **iff** $\forall \delta, \delta' \in D,\ (\delta - \delta' \in \ker W \implies q(\delta) = q(\delta'))$.
  3. The $1 \times N$ row $W_3 = (1, 3, 9, \dots, 3^{N-1})$ is **injective** on all of $\{-1, 0, 1\}^N$ (requiring coefficient magnitude $3^{N-1}$ and $\lceil N \log_2 3 \rceil$ bits of precision).
  4. *(Signed cancellation & robust detection)* For scalar $r = \sum_{i=1}^N w_i \delta_i$: if $w_i > 0$ for all $i$ and $D \subseteq \{0, 1\}^N$ (or $D \subseteq \{-1, 0\}^N$), then $r = 0 \implies \delta = 0$. Under bounded observation error $|\tilde{r} - W\delta| \le \eta$ (in $\ell_\infty$ or $|\cdot|$), the test $|\tilde{r}| \le \eta$ separates $\delta = 0$ from every $\delta \in D \setminus \{0\}$ with zero ambiguity **iff** $\mu(W, D) := \min_{\delta \in D \setminus \{0\}} \|W\delta\|_\infty > 2\eta$.
- **Proof:** (1) $W\delta = W\delta' \iff \delta - \delta' \in \ker W \cap (D - D)$. (2) Fiber constancy of $q$ on $W$. (3) Suppose $W_3 c = 0$ with $c = \delta - \delta' \in \{-2, -1, 0, 1, 2\}^N$ and $c \neq 0$. Let $k$ be the maximum index with $c_k \neq 0$; then $3^k \le |c_k| 3^k = |\sum_{j=0}^{k-1} c_j 3^j| \le \sum_{j=0}^{k-1} 2 \cdot 3^j = 3^k - 1$, contradiction! Hence $c = 0$. (4) One-sided non-negative sum vanishes iff every summand $w_i \delta_i = 0$; $w_i > 0$ forces $\delta_i = 0$. For the error margin: if $\mu > 2\eta$, then $\delta = 0 \Rightarrow \|\tilde{r}\|_\infty \le \eta$ while $\delta \neq 0 \Rightarrow \|\tilde{r}\|_\infty \ge \|W\delta\|_\infty - \eta \ge \mu - \eta > \eta$; conversely if $\|W\delta^*\|_\infty \le 2\eta$ for some $\delta^* \neq 0$, then $\tilde{r} := \frac{1}{2} W\delta^*$ lies within $\eta$ of both $0$ and $W\delta^*$. $\blacksquare$

#### `T_new_overlap` — New Synthesis Theorem: Quantitative Obstruction Bridge (`LGGR IV Prop 5.4` + `R5` + `T13R`) [**PROVED**]
- **Statement:** Let $U$ be finite and $T_1, \dots, T_B \subseteq U$ nonempty (`B ≥ 1`), with $k^*_U := \max_{u \in U} \#\{b : u \in T_b\}$ and simplex $L^1$ minimum $J^*_U := 2(B - k^*_U)$ (`LGGR IV Prop 5.4`). Then:
  1. $J^*_U = 0 \iff \bigcap_{b=1}^B T_b \neq \emptyset$.
  2. For **every** minimal $n$-ary obstruction family (`R5a`: $B = n$, every $(n-1)$-subfamily intersects, full intersection empty), $J^*_U = 2$ identically (independent of $n$!), whereas $B$ pairwise disjoint sets achieve the maximum $J^*_U = 2(B - 1)$.
  3. Under any quotient map $q : U \to Q$ setting $T'_b := q(T_b)$, necessarily $J^*_Q \le J^*_U$, and complete obstruction collapse ($J^*_Q = 0 < J^*_U$) holds **iff** $\Delta_q(\{T_b\}) \neq \emptyset$ (some fiber $q^{-1}(z)$ hosts an internal obstruction, `T13R`!).
- **Proof:** (1) $2(B - k^*_U) = 0 \iff k^*_U = B \iff \exists u \in \bigcap_b T_b$. (2) In a minimal $n$-ary obstruction, empty full intersection forces $k^*_U \le n - 1$, while nonempty $(n-1)$-subfamilies yield $u$ in $n - 1$ sets, so $k^*_U = n - 1$ and $J^*_U = 2(n - (n-1)) = 2$. (3) For every $u \in U$, $u \in T_b \Rightarrow q(u) \in q(T_b)$, so $k_Q(q(u)) \ge k_U(u)$, giving $k^*_Q \ge k^*_U \implies J^*_Q \le J^*_U$. Finally, $J^*_Q = 0 < J^*_U \iff \bigcap_b T_b = \emptyset \land \bigcap_b q(T_b) \neq \emptyset \iff \Delta_q(\{T_b\}) \neq \emptyset$. $\blacksquare$
- **Overgeneralization countermodel:** $U = \{0, 1, 2\}, T_1=\{0\}, T_2=\{1\}, T_3=\{2\}$ (`J*_U = 4`); quotient merging `0, 1` gives $T'_1=T'_2=\{z\}, T'_3=\{2\}$ (`k*_Q = 2`, `J*_Q = 2 < 4`), showing strict drop $0 < J^*_Q < J^*_U$ without complete collapse!

---

### D. Countermodel Ledger

| ID | Target Claim Refuted | Explicit Structure | Exact Evaluation | Refuted Implication | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **CM_same_sym** | Joint conservativity $\Rightarrow$ disjoint new symbols | $T_0: x\in\{0,1\}$, $T_1: z=x$, $T_2: z=x$ | Shared symbol $z$, yet $T_1 \cup T_2$ is conservative over $T_0$ | Joint conservativity $\not\Rightarrow$ disjoint symbols | Conservative extensions |
| **CM_pair_no_glob** | Pairwise compatible local expansions $\Rightarrow$ global joint expansion | $T_0$ empty; $T_1: a=b$, $T_2: b=c$, $T_3: c \neq a$ on `{0,1}` | Every $F_i \neq \emptyset$ and every $F_{ij} \neq \emptyset$, yet $F_{123} = \emptyset$! | Pairwise $\not\Rightarrow$ global joint expansion (`T_joint_fib`) | Multi-extension gluing |
| **CM_pair_sep** | Pairwise model separation $\Rightarrow$ consequence detects model loss | $\mathcal{H}=\{a,b,c\}, \mathcal{C}=\{p,q\}$: `a:(1,0), b:(0,1), c:(1,1)`; drop `c` | Every pair separated, yet $\operatorname{Th}(\{a,b,c\}) = \operatorname{Th}(\{a,b\}) = \emptyset$ | Pairwise $\not\Rightarrow$ collective separation (`T_mc_cc_R`) | Expressive separation |
| **CM_prov_strong** | Complete I/O verdict table determines computational provenance | $X=\{0,1\}$; Imp A: $E_1(x)=x, E_G(x)=x, E_2=1$; Imp B: $E_G(x)=x, E_1:=E_G, E_2=1$ | Identical complete table `0↦(0,1,0,0), 1↦(1,1,1,0)`, different dependency graphs | Extensional equality $\not\Rightarrow$ provenance equality | Implementation observation |
| **CM_iso** | Extensional packet-boundedness $\Rightarrow$ operational isolation | $f(p, s) = p + s - s$ | Output depends only on $p$, yet execution reads secret $s$ | Output noninterference $\not\Rightarrow$ read isolation | Isolation & security |
| **CM_part_op** | Kleene equality on final $d(K[\cdot])$ suffices for partial quotient op | $A=\{a,b,c\}, f(a)=c, f(b)\uparrow, d(c)\uparrow$ | $d(f(a))\uparrow$ and $d(f(b))\uparrow$ match, yet $f(a)\downarrow \neq f(b)\uparrow$ | Obs-definedness $\not\Rightarrow$ op-definedness (`T_ctx_R`) | Partial algebras |
| **CM_dup_omit** | Equal total weight/cardinality $\Rightarrow$ faithful enumeration | $X=\{0,1\}, P=\{p_1, p_2\}, f(p_1)=f(p_2)=0, w\equiv 1$ | $\sum_P w(f(p)) = 2 = \sum_X w(x)$, yet `m(0)=2, m(1)=0`! | Sum/cardinality equality $\not\Rightarrow$ bijection (`T_enum`) | Path enumeration `G1` |
| **CM_fake_prov** | Appending provenance record $p(i)$ eliminates provenance ambiguity | Imp A (honest `p_A`) vs Imp B' (copies `E_G` AND emits forged log `p_B' := p_A`) | $O'(A) = O'(B')$, restoring the exact fiber collision! | Self-reported provenance $\not\Rightarrow$ faithful execution | Provenance auditing |
| **CM_auth** | Mathematical validity + preservation $\Rightarrow$ authorization | Valid repair $r$ preserving $D_0$ on file owned by another unit (`G_auth = 0`) | Valid, executable, preserving, yet forbidden by governance rule | Validity $\not\Rightarrow$ authority (`LGGR II §4`) | Governed actions |
| **CM_c8_1..8** | Refuting all 8 Investigation 008 matrix overclaims (Correction 8) | **(1)** Free $z \in \{0..99\}$ multiplies nondet. enumeration $100\times$; **(2)** Eager `z := loop` or bidirectional `z ↔ t` breaks termination; **(3)** Incomplete $T$ + semantically valid unprovable $\varphi$: model-conservative, NOT proof-conservative; **(4)** Same destroys unprovability cert; **(5)** Proof elim `E` erases $L'$-dependency provenance; **(6)** Disjoint FSAs of sizes $n_1, n_2$ yield $n_1 \cdot n_2$ product states (not $n_1 + n_2$); **(7)** Triangle `b=(1,1,10)` vs `(1,1,2)` give identical `d_b=(1,1,2)`; **(8)** 4-cycle $C_4$ (`d(0,1)=d(1,2)=d(2,3)=d(3,0)=1, d(0,2)=d(1,3)=2`): Buneman sums are `4, 2, 2` (unique max `4 > 2`), proving **NO exact sparse tree metric exists**! | Each explicitly violates the corresponding Investigation 008 overclaim | Narrowed all 8 conservativity claims cleanly | Conservativity & metrics |

---

### E. Paper Reconciliation Ledger (LGGR I, II, III, IV)

| Paper & Section | Exact Mathematical Claim | Classification | Foundational Counterpart | Forward / Reverse Reduction | Additional Premises / Info Loss / Ops / Verification |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **LGGR I §2.1–2.3** (`E1`–`E11`) | $\Delta_E = E_g - E_1 E_2 \in \{-1,0,1\}$; $\mathrm{GPR}-\mathrm{LPR} = \overline{\Delta}_E$; $2n_\pm = N\cdot\mathrm{EGD} \pm \sum \Delta_E$; `D=0` allows cancellation | **SPECIALIZATION + NEW QUANTITATIVE** | `T_agg`, `T_cancel` | Derived from `T_agg` with $W = (1,\dots,1)$; reverse needs binary range | Exact arithmetic; reported Lean-checked (not executed here) |
| **LGGR I §3–4, §6** (`Thm 1`, `G1`–`G4`) | $Z_E(c\mid a) = \sum_b Z_{E_2} Z_{E_1} + R_E$; 4-term cross-defect identity $E_g w_g = \dots$ | **GENERALIZATION (weighted kernels)** | `T_enum` (`G1`) + `T_agg` | `G1` reduces to `T_enum` bijection; weighted kernel extends our Boolean/set calculus | Requires `G1`–`G4`; Lean reported for integer lists only; real exponentials prose-only; 4-term identity allows unrealizable $E_g \notin \{0,1\}$ |
| **LGGR I §5.1** | $\max(0, l-g) \le n_- \le \min(l, N-g)$ & tight EGD bounds | **SPECIALIZATION** | `T3b` (uncertainty interval) | Exact contingency projection bounds from $(l, g, N)$ | Reported Lean-checked (`23_aggregate_defect_bounds.lean`, not executed here); proved directly in `T_lggr_bounds` |
| **LGGR I §8.1–8.2** (`E12`–`E16`) | $\Delta_E \neq 0 \not\Rightarrow$ report-fiber obstruction; $(L, E_G) \mapsto \Delta_E$ loses info strictly at $\Delta_E = 0$ | **SPECIALIZATION** | `T_bnd` + Inv. 008 `E` (partial reconstruction) | Exact instance of partial reconstruction (`Δ_E ≠ 0` unique, `Δ_E = 0` collides `(0,0),(1,1)`) | Reported Lean-checked (`E13`); directly re-verified by finite truth table |
| **LGGR I §9** | Prospective held-out falsification protocol; same-trace NGD is post-hoc | **EMPIRICAL COMMITMENT** | `K23.11`, `K20` | Separates post-hoc accounting from prospective transfer | Unexecuted protocol; zero empirical benchmark claimed |
| **LGGR II §2.2–2.4** (`M1`–`M7`) | Weak sufficiency $\neq$ factorization; product sufficiency $\Leftrightarrow$ factorization; zero defect doesn't show provenance; defects non-additive (`-3 ∉ {-1,0,1}`) | **SPECIALIZATION + OPERATIONAL** | `T_bnd`, `CM_prov_strong` | Directly aligns; `CM_prov_strong` strengthens §2.3 to identical full tables | Reported Lean-checked (`M1`–`M7`, not executed here) |
| **LGGR II §3** (`Thm 3`, `M8`–`M9`) | Carrier collision $J(c)=J(c') \land E_G(c)\neq E_G(c')$ blocks quotient factorization; carrier-local pass forces $\Delta_E = -1$ | **IDENTICAL** | `T4` / `T_bnd` (fiber obstruction) | Exact instance of observation-fiber obstruction with $r = J$, single-valued $E_G$ | Reported Lean-checked using `Quot.sound` (not executed here); requires packet-boundedness `K23.2` |
| **LGGR II §4** (`D1`, `§4.1`) | $G = G_{\text{rep}} \land G_{\text{auth}} \land G_{\text{time}}$; checked agreement $\neq$ passing; `{a,b},{b,c},{c,a}` empty triple intersection | **IDENTICAL (`§4.1`) + OPERATIONAL (`G`)** | `R5a` ($n=3$) + `K23.9`–`K23.10` | `{a,b},{b,c},{c,a}` is literally our `R5a` at $n=3$; `G` flags are supplied external assertions | Reported Lean-checked (`organizational_examples.lean`, not executed here) |
| **LGGR III §2.1 & §5** | Byte-order mismatch (`256/65536` pass, `255/256` fail, repaired by $\tau(a,b)=(b,a)$); float underflow/sign collapse (`-1/10^400 → -0.0`, `exp(-1000)=0`) | **OPERATIONAL REALIZATION + INDEPENDENT (substrate failure)** | `T12R` (transport) + `K23.12`/`K24` | Byte-order transport reduces to invertible encoding transport (`p(x)=p(y) ⇔ q(x)=q(y)`); **float collapse adds a genuine verifier-substrate failure mode!** | Reported Python/Lean checked (`Nat`, not executed here); float status refuses underflow |
| **LGGR III §3–4, §6–7** | 6-role overlay (`descriptive` vs `schema-validated`); `S_w(R)=wR` envelope dependence; `Props 5–6` transport commutation | **REDUNDANT PRESENTATION (math core of I/II) + OPERATIONAL (role context)** | `LGGR I/II` + `T_bnd` | Math core (`Props 1–3`, `Thms 1–3`) is **REDUNDANT** with LGGR I/II; operationally retains role-context schemas | Reported Lean-checked (integer/quotient only; not executed here) |
| **LGGR IV §2** (`Thm 2.1`, `Rem 2.2`) | Moving-witness collision criterion for failure of finite descent ($\neg\operatorname{FinDesc}(D)$ even on jointly separating towers, e.g. $x=0$ mod $2^n$) | **GENERALIZATION (infinitary towers!)** | Extends `T4` / `T_bnd` to directed projective towers | Our finite `T4` operates on one stage; LGGR IV proves $\forall x\neq y\,\exists n \not\Rightarrow \exists n\,\forall x\neq y$! | Proved in prose (re-verified!); Lean reported for finite list only (`finite_notFinDesc_iff_collisions`) |
| **LGGR IV §3–4** (`Thm 3.1`, `Props 4.1–4.3`, `Thm 4.1`, `Cl. 4.3`) | Finite-stage $3x+1 \equiv 0 \pmod{2^n}$ solved by $x_n = \frac{(-2)^n-1}{3}$ (min cost $c_n = |x_n|$), compatible thread in $\mathbb{Z}_2$ (`-1/3`), NO solution in $\mathbb{Z}$ | **GENERALIZATION (completion obstruction!)** | Beyond our finite Inv. 000–008 calculus! | Cannot be reduced to finite `T3`–`T15`; proves finite-stage green + completion green $\not\Rightarrow$ original-carrier green! | Props 4.1–4.2 & Thm 4.1 re-verified directly! Tag 086J & $\mathbb{Z}_2$ are classical citations; Lean checks finite chains & `x_n` cost only |
| **LGGR IV §5.1** (`Criterion 5.1`, `valid_reflection_iff`) | Image faithfulness gives $\exists$ valid preimage of $y$ iff $R_{\widehat{X}}(y) \land \exists x, \eta(x)=y$ (no injectivity needed; distinct from pointwise $R_X(x) \leftrightarrow R_{\widehat{X}}(\eta(x))$) | **GENERALIZATION (weak existential reflection)** | Strictly weakens `T12R`'s pointwise `(RF)`! | `T12R` `(RF)` $\implies$ image faithfulness, NOT conversely when $\eta$ is non-injective! | Exact proof verified; prevents completion laundering |
| **LGGR IV §5.4** (`Prop 5.4`) | $J^* = \min_{\rho \in \Delta(U)} \sum_b \|\rho - \rho_{T_b}\|_1 = 2(B - k^*)$ | **GENERALIZATION (quantitative overlap metric)** | Unified with `R5` + `T13R` in **`T_new_overlap`**! | Re-verified elementary simplex proof; Lean checks integer primal=dual identity only (not $\Delta(U)$!) | Exact simplex proof verified; NOT an SDP |
| **LGGR IV App. A** (`Tag 07KV`, `A.4`) | Mittag–Leffler $\Rightarrow R^1 \varprojlim A_n = 0$; $R^1 \varprojlim (2^n\mathbb{Z}) \cong \mathbb{Z}_2/\mathbb{Z}$ | **INDEPENDENT (homological algebra citation)** | Classical algebraic lifting obstruction | Explains why branching diagram & finite Heisenberg list are NOT `R^1 lim` failures | Classical citation (not mechanized in Lean) |

---

### F. Reusable Mathematical Constructions

| Construction | Inputs | Warrants | Transformation | Output | Preservation / Reflection | Composition | Verification / Acquisition |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **C-1. Fiberwise Joint Gluer** | $T_0, \{T_i\}, \{F_i, s_{i,z}\}$ | Gluing correspondence | Form $F_{1\dots k}(M)$ | Compatible joint models or empty-fiber obstruction | Exact joint conservativity (`T_joint_fib`) | Iterative gluing (fails if new interface emerges!) | Checkable on finite fibers; acquisition OPEN |
| **C-2. Strong Partial Contextual Quotient** | $(A, \mathcal{O}, \mathcal{K}, d)$ | Enclosing closure + $[\cdot]\in\mathcal{K}$ | Quotient by $\equiv^{\text{strong}}_{\mathcal{K}, d}$ | Well-defined quotient partial algebra | Preserves $\downarrow_{\text{expr}}, \downarrow_{\text{obs}}$, and $d$ (`T_ctx_R`) | Refines under growing $\mathcal{K}$ | Checkable on finite quotients |
| **C-3. Aggregate Defect Reconstructor** | Matrix $W \in \mathbb{R}^{m\times N}$, family $D \subseteq \{-1,0,1\}^N$ | Exact/bounded-error $r = W\delta$ | Check $\ker W \cap (D-D)=\{0\}$ & gap $\mu > 2\eta$ | Exact defect $\delta$ or demand $q(\delta)$ or collision pair | Exact iff `T_agg` + `T_cancel` | Stack rows $[W_1; W_2]$ shrinks $\ker$ | Checkable on finite $D$; $W_3$ costs $\Theta(N)$ bits |
| **C-4. Singleton-Indicator Enumeration Auditor** | $f : P \to X$ | Exact finite lists | Check $m(x) = |f^{-1}(x)| = 1$ for all $x \in X$ | Bijection cert (`G1`) or duplicate/omission witness | Exact sum preservation for all $w$ (`T_enum`) | Bijections compose | Executable $O(|P| + |X|)$ |
| **C-5. Image-Faithful Reflection Gate** (`LGGR IV`) | $\eta : X \to \widehat{X}$, $R_X, R_{\widehat{X}}$, witness $\hat{r}$ | Image faithfulness (`Crit. 5.1`) | Verify $\hat{r} \in \operatorname{im}(\eta)$ | Valid $x \in X$ or completion-only residual $\hat{r} \notin \operatorname{im}(\eta)$ | Exact existential reflection (no injectivity needed!) | Composes when images & faithfulness align | Checkable if $\operatorname{im}(\eta)$ decidable |
| **C-6. Quantitative Overlap Residual (`J* = 2(B - k*)`)** | Finite $U$, nonempty $T_1,\dots,T_B \subseteq U$ | Valid constraint sets | Compute $k^* = \max_u \#\{b : u \in T_b\}$ | Exact $L^1$ simplex obstruction $J^* = 2(B - k^*)$ | Monotone under quotients (`T_new_overlap`) | Superadditive under disjoint block unions | Executable $O(B |U|)$ |

---

### G. Antibody Ledger (Round 9 & LGGR III/IV Antibodies)

| ID | Invalid Inference | Counterexample | Corrected Inference | Required Premises | Scope |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **AB61** | Joint conservativity $\implies$ disjoint new symbols | `CM_same_sym` ($z=x$ and $z=x$) | Exact condition is nonempty fiberwise compatibility $\forall M, F_{1\dots k}(M) \neq \emptyset$ (`T_joint_fib`) | Gluing correspondence | Math, Op |
| **AB62** | Pairwise expressive separation $\implies$ consequence detects model loss | `CM_pair_sep` (`a:(1,0), b:(0,1), c:(1,1)`) | Requires collective separation of every $h^*$ from $\mathcal{H}\setminus\{h^*\}$ (`T_mc_cc_R`) | Collective separation | Math |
| **AB63** | Identical complete I/O verdict table $\implies$ identical provenance | `CM_prov_strong` (Imp A vs Imp B on `{0,1}`) | Extensional equality never determines internal dependency graph | Trace/structural audit | Op, Emp |
| **AB64** | Extensional packet-boundedness $\implies$ operational isolation | `CM_iso` ($f(p, s) = p + s - s$) | Output noninterference does not rule out read access to $s$ | Execution/access-control audit | Op |
| **AB65** | Matching undefined final observations $\implies$ well-defined quotient partial op | `CM_part_op` ($f(a)=c, f(b)\uparrow, d(c)\uparrow$) | Strong partial congruence must preserve BOTH $\downarrow_{\text{expr}}$ and $\downarrow_{\text{obs}}$ (`T_ctx_R`) | Enclosing-closed partial contexts | Math, Op |
| **AB66** | Equal sum / cardinality $\implies$ faithful path enumeration (`G1`) | `CM_dup_omit` (`m(0)=2, m(1)=0`, $w\equiv 1$) | Faithful bijection requires $m(x) = 1$ for every $x \in X$ (`T_enum`) | Singleton-indicator check | Math, Op |
| **AB67** | Single scalar coordinate $\implies$ $O(1)$ precision / storage / noise robustness | `T_agg(3)` ($W_3 = (1, 3, \dots, 3^{N-1})$ needs $\Theta(N)$ bits & $3^{-N}$ precision!) | Distinguish scalar count from bit capacity and noise margin $\mu > 2\eta$ (`T_cancel`) | Explicit bit/noise accounting | Math, Op, Emp |
| **AB68** | Finite-stage solvability (all $n$) + completion witness $\implies$ original-carrier solution | `LGGR IV §4` ($3x+1 \equiv 0 \pmod{2^n}$: $-1/3 \in \mathbb{Z}_2 \setminus \mathbb{Z}$) | Promotion to original carrier requires reflection descent $\hat{r} \in \operatorname{im}(\eta)$ + image faithfulness (`Crit. 5.1`) | No completion laundering | Math, Op, Emp |
| **AB69** | Jointly separating tower ($\forall x \neq y\,\exists n$) $\implies$ finite descent ($\exists n\,\forall x \neq y$) | `LGGR IV Rem. 2.2` ($D(x)=[x=0]$ on $\mathbb{Z}$ mod $2^n$, moving pair $(0, 2^n)$) | Moving witnesses block finite descent even in jointly separating towers (`Thm 2.1`) | Quantifier-order discipline | Math, Op |
| **AB70** | Float equality `0.0 == 0.0` or `-0.0 >= 0` $\implies$ exact mathematical zero / non-negativity | `LGGR III §5` (`-1/10^400 → -0.0`; `exp(-1000) → 0.0`) | Sign & underflow checks must run in exact domain before float conversion; underflow is refusal! | Exact-domain substrate check (`K24`) | Op, Comp |
| **AB71** | Finite contracting image sequence (`[512,32,4,1,1,1,1]`) or non-directed fork $\implies$ Mittag–Leffler failure / $R^1 \varprojlim \neq 0$ | `LGGR IV Rem. 3.2` (Heisenberg stabilizes; branching fork not directed) | Tags 086J & 07KV require directed inverse systems; ML guarantees *vanishing* of $R^1 \varprojlim$, not obstruction! | Exact homological hypotheses | Math |
| **AB72** | Self-reported provenance log $\implies$ faithful execution provenance | `CM_fake_prov` (Imp B' copies `E_G` and forges `p_A`) | Provenance records only remove obstructions relative to trust/verification of the capture mechanism (`K24`) | Verified trace capture | Op, Emp |

---

### H. Boundary-Verification Matrix

*(Entries mark whether the evidence source **alone** can establish (`YES`), only refute (`REFUTE_ONLY`), establish conditionally (`COND`), or cannot establish (`NO`) each decomposed boundary property `K23.1`–`K23.12`.)*

| Boundary Property | Agg. Verdicts | Full Verdict Table | Passive Obs. | Abstract Interv. | Read Traces | Dep. Graphs | Structural Proofs | Explicit Certs | Exh. Finite Enum. | Emp. Warrants |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **1. Carrier sufficiency** | NO (`CM_lggr_cancel`) | **YES** (on finite $X$) | REFUTE_ONLY | **YES** (if separating) | Overkill | Overkill | **YES** | **YES** | **YES** (finite) | External |
| **2. Ext. packet-boundedness** | NO | **YES** (finite $X$) | REFUTE_ONLY | **YES** (on tested) | YES (if det.) | YES (if sound) | **YES** | **YES** | **YES** (finite) | External |
| **3. Operational isolation** | **NO** | **NO** (`CM_iso`) | **NO** | REFUTE_ONLY (if side-effect) | **YES** (if faithful) | **YES** (if faithful) | **YES** (code/type) | **YES** (if checked) | **NO** (extensional) | Hardware/OS |
| **4. Enumeration faithfulness (`G1`)** | **NO** (`CM_dup_omit`) | Only per-element | REFUTE_ONLY | Only if tagging paths | Partial | Partial | **YES** (bijection) | **YES** | **YES** (singleton $m=1$) | External |
| **5. Multiplicity preservation** | **NO** | Only with counts | REFUTE_ONLY | Partial | YES (if faithful) | Partial | **YES** | **YES** | **YES** | External |
| **6. Computational provenance** | **NO** | **NO** (`CM_prov_strong`) | **NO** | Partial (fault injection) | **YES** (if faithful!) | **YES** (if faithful!) | **YES** (source) | COND (`CM_fake_prov`) | **NO** | Instrumentation |
| **7. Validator independence** | **NO** | **NO** (`CM_prov_strong`) | **NO** | **COND** (independent perturbation) | **YES** (if faithful) | **YES** (if faithful) | **YES** (code/arch) | COND | **NO** | External |
| **8. Joint compatibility (`F_{12}≠∅`)** | **NO** | Only on finite models | REFUTE_ONLY | Partial | NO | NO | **YES** (`T_joint_fib`) | **YES** (witness tuple) | **YES** (finite $M$) | External |
| **9. Temporal alignment (`G_time`)** | **NO** | **NO** | **NO** (without timestamps) | COND (sync pulse) | COND (clocked) | Partial order only | **NO** | COND (signed logs) | **NO** | **REQUIRED** |
| **10. Authorization (`G_auth`)** | **NO** | **NO** | **NO** | **NO** | **NO** | **NO** | **NO** (`CM_auth`) | **YES** (signed policy) | **NO** | **REQUIRED** |
| **11. Empirical applicability** | **NO** | **NO** | REFUTE_ONLY | **COND** (prospective test, `LGGR I §9`) | **NO** | **NO** | **NO** | **NO** | **NO** | **REQUIRED** |
| **12. Resource / substrate fidelity** | **NO** | **NO** (`LGGR III §5`) | REFUTE_ONLY | YES (profiling) | YES (op counts) | Partial | **YES** (exact arithmetic) | **YES** (exact check) | Finite only | Hardware/env |

---

### I. Cross-Domain Findings (Part V — All 7 Domains)

1. **Baking:** Declared ratio constraints vs. actual kitchen measurement boundaries (e.g., volume-cup packing vs. gram scale = `K23.2`/`K23.12` boundary mismatch!); aggregate final-cake pass/fail conceals whether flour-weight error and oven-temp error canceled (`CM_lggr_cancel`!).
2. **Chemistry:** Finite stoichiometric conservation (`A Δn = 0`) is extensionally satisfied by distinct internal reaction pathways (`CM_prov_strong` analog: identical net stoichiometry, different mechanistic provenance!); requires isotopic-labeling intervention (`Investigation C`) to separate pathways.
3. **Oncology (Strictly Abstract Model — Zero Clinical Recommendations):** Two heterogeneous abstract response mechanisms can match identical aggregate cohort pass rates (`LPR = GPR = 80%`) while hiding 20% local-green/global-red discordant profiles (`T_lggr_bounds`) or differing in unobserved pathway provenance (`CM_prov_strong`), requiring disaggregation and prospective held-out separation (`LGGR I §9`).
4. **Mathematical Proof:** Proof-checker boundaries require BOTH sound inference rules AND verified dependency provenance (`#print axioms`, blocking accidental target-import leakage = `K23.3`/`K23.6`!) AND distinguishing finite-stage verification (`n = 1..19` Python loop in `LGGR IV Prop 4.3`) from universal kernel proof (`∀ n`, `T_gen` / `LGGR IV Thm 4.1`)!
5. **Experimental Comparisons:** Separately produced local records with unknown byte-order/calibration (`LGGR III §2.1`: `255/256` failure repaired by swap $\tau$) vs. genuine carrier loss (`LGGR II Thm 3`) vs. temporal interval misalignment (`G_time`, `K23.9`).
6. **Finite Probability & Quantum Representations:** `T11c` (`dist = max(0, (t-1/2)/2)`) + `T_agg` (aggregate correlator $S = W \delta$ suffices to detect obstruction at $t > 1/2$ without full table reconstruction, while losing individual context tables unless full-rank / `W_3` measurements are kept!).
7. **Computation:** Execution traces expose `f(p, s) = p + s - s` (`CM_iso`), byte-order transport vs. binary64 underflow (`LGGR III §5`), double-counted path lists (`LGGR I §3`, `T_enum`), strong partial congruence (`T_ctx_R`), and moving-witness failure of finite-stage descent (`LGGR IV Thm 2.1`).

#### What Genuinely Survives All Seven Domains
Only **three** formal structures survived every domain without assuming a shared ontology:
1. **Extensional vs. Operational/Provenance Gap (`CM_prov_strong`, `CM_iso`, `T_bnd`):** Complete input-output agreement never by itself certifies internal isolation, independence, or provenance across any of the seven domains.
2. **Aggregate Cancellation vs. Pointwise / Fiber Obstruction (`T_lggr_bounds`, `T_agg`, `T_new_overlap`):** Across all seven domains, signed or coarse aggregations conceal pointwise conflicts unless supported by non-canceling / kernel-separating measurements (`ker W ∩ (D - D) = {0}` or unsigned `EGD`).
3. **Finite-Stage / Completion Reflection Gap (`LGGR IV`, `Crit. 5.1`, `LGGR III §5`):** Across all seven domains, agreement on finite stages, completions, or floating-point approximations does **not** automatically descend to the original operational carrier without an explicit reflection/exactness check!

---

### J. Consolidation Ledger

| Category | Exact Entries & Disposition |
| :--- | :--- |
| **1. Must Remain Distinct** | (i) Product failure ($\Delta_E \neq 0$) vs. carrier-fiber obstruction (`LGGR I §8.1`); (ii) Extensional packet-boundedness vs. operational isolation (`CM_iso`); (iii) Pairwise separation vs. collective separation (`T_mc_cc_R`); (iv) Pointwise reflection `(RF)` vs. image-faithful existential reflection (`LGGR IV Crit. 5.1`); (v) Finite-stage solvability vs. completion solvability vs. original-carrier realization (`LGGR IV`); (vi) Exact mathematical zero vs. binary64 float underflow (`LGGR III §5`); (vii) Signed residual $D$ vs. unsigned disagreement $M$; (viii) Mathematical validity vs. governance authority `G_auth`. |
| **2. Can Be Unified** | (i) `LGGR II Thm 3` + `LGGR III Thm 3` + our `T4` / `T_bnd` = **one single Fiber-Obstruction Theorem** (with `T_ctx_R` as its partial-algebra refinement); (ii) `LGGR II §4.1` (`{a,b},{b,c},{c,a}`) + our `R5a` ($n=3$) + `CM_pair_no_glob` = **one Higher-Arity Local-to-Global Obstruction**; (iii) `LGGR IV Prop 5.4` + `R5` + `T13R` = unified quantitatively in **`T_new_overlap`** (`J* = 2(B - k*)`); (iv) `T_joint_disj` subsumed as the $|B|=1$ case of **`T_joint_fib`**! |
| **3. Mathematically Redundant** | `LGGR III`'s core Boolean trichotomy (`Props 1–3`, `Thm 1`, `Thm 3`) duplicates `LGGR I` & `LGGR II` mathematically; `LGGR I`'s `E11` ($n_- \le l$) is strictly subsumed by `LGGR I §5.1` (`T_lggr_bounds`). |
| **4. Operationally Valuable Despite Math Redundancy** | `LGGR III`'s **six-role context overlay** (forces explicit recording of carrier, transport, observation envelope, and continuum-vs-finite status); `LGGR III`'s **byte-order transport control** and **binary64 sign/underflow refusal guards**; `T8R3`'s retained superset derivations when cheaper to verify (`CM_anti_loss`); sparse generating graphs alongside canonical `d_b`. |
| **5. Conflicts / Tensions Preserved** | (i) Our `T12R` `(RF)` was strictly stronger than `LGGR IV Criterion 5.1` (resolved: keep both, tagging `∀`-reflection vs `∃`-image-faithfulness); (ii) Investigation 008's `T_joint_disj` biconditional conflicted with shared-agreement extensions (`CM_same_sym`, resolved via `T_joint_fib`); (iii) Investigation 008's `T_ctx` conflicted with partial-op definedness (`CM_part_op`, resolved via `T_ctx_R`). |
| **6. Requires Additional Investigation** | (i) Stopping recursive verification of verifiers (`Investigation K`, `K24`); (ii) General acquisition of boundary/provenance/conservativity witnesses; (iii) LGGR V–VIII reconciliation (linear blind spots $\ker Q$, nonlinear post-processing, etc.) once supplied. |

---

### K. Earliest Unresolved Boundary

Decomposing `K23` into twelve obligations (`K23.1`–`K23.12`) and reconciling **LGGR I–IV** reveals that the earliest unresolved boundary no longer sits at a vague unified "boundary faithfulness" — it sits precisely at **`K24`: Grounding the Trusted Verification Base & Exact Stage/Carrier Reflection**:

- On the **bottom-up** side (`Investigation K`, `CM_fake_prov`, `CM_iso`, `CM_prov_strong`): every boundary certificate (`m(x) = 1`, `r = W δ`, provenance log `p`, proof elimination `E`, expansion `e`) is checked by some verifier `V` using some observation/execution substrate. Asking whether `V` itself faithfully implements its rule and captures uncorrupted provenance triggers recursive verification (`Investigation K`), which cannot terminate legitimately without explicitly characterized **base trusted verification primitives** that neither circle back on themselves nor collapse distinctions silently!
- On the **top-down** side (`LGGR III §5` + `LGGR IV §§2–5`): TWO exact substrate/reflection traps attack verification right at the base:
  1. **Approximate/numerical verifier collapse (`LGGR III §5`):** `-1/10^400 → -0.0` and `exp(-1000) → 0.0` allow a finite-precision verifier to report green on an algebraically invalid or nonzero quantity!
  2. **Finite-stage / completion laundering (`LGGR IV §§2–5`):** Passing every finite refinement stage $n$ (`3x + 1 ≡ 0 mod 2^n`) or finding a completion witness (`-1/3 ∈ ℤ₂`) fails to descend to the original carrier `ℤ` unless exact image-faithful reflection (`Criterion 5.1`) is established!

Until we characterize what minimal structural conditions legitimately **anchor a finite base of trusted verification checks** — preventing both infinite verifier regress and silent substrate/completion laundering — every higher-level theorem in Foundations 000–009 and LGGR I–IV remains strictly conditional on an unanalyzed trusted base.

---

### L. Next Investigation

**Since finite-stage agreement can fail to descend to the original carrier (`LGGR IV`), operational verifiers can silently collapse exact distinctions (`LGGR III`), and checking a verifier invites recursive regress (`Investigation K`), what minimal structural conditions allow a finite collection of base verification primitives to terminate recursive checking legitimately — and to certify when a finite-stage or approximate check faithfully reflects the target carrier rather than laundering a completion or substrate artifact?**

---

## Response and Prompt 8

# Foundational Investigation 009 — Review and Prompt 010

The introduction of LGGR III and IV has produced the most substantial expansion of the investigation since we began.

Until now, we have primarily investigated **obstruction within a supplied representation**. We are now encountering obstruction between representations, between successive refinements, between exact mathematics and its computational realization, and between an original domain and its completion.

These distinctions are essential if the eventual calculus is to operate across mathematics, physics, experimental science and computation.

However, Gemini's proposed next foundational commitment, K24, is premature. It combines several different problems and risks introducing a privileged verification foundation before establishing that one is necessary.

---

# 1. Review verdict

| Result | Verdict |
|---|---|
| T_joint_fib | **ACCEPTED — CONDITIONAL** |
| T_mc_cc_R | **ACCEPTED — MINOR CORRECTION** |
| T_ctx_R | **ACCEPTED — SCOPED** |
| T_bnd | **ACCEPTED** |
| T_enum | **ACCEPTED** |
| T_agg | **ACCEPTED — EMPTY-CASE CORRECTION** |
| T_cancel | **ACCEPTED — NOISE MODEL CORRECTION** |
| Balanced ternary reconstruction | **ACCEPTED — PRECISION CLAIM INCORRECT** |
| T_new_overlap | **PARTIALLY ACCEPTED** |
| Image-faithful reflection | **ACCEPTED — COMPOSITION UNPROVED** |
| Moving-witness obstruction | **ACCEPTED** |
| Completion versus realization | **ACCEPTED** |
| K23 decomposition | **USEFUL — NOT IRREDUCIBLE** |
| K24 trusted verification base | **PREMATURE** |
| Universal cross-domain conclusions | **OVERSTATED** |

Gemini has correctly repaired the principal errors from Investigation 008 and introduced several useful connections to LGGR III and IV. Its strongest new material concerns finite descent, completion obstruction, numerical representation and quantitative overlap. 

---

# 2. Required mathematical corrections

## 2.1 Collective separation: the empty case is already covered

Gemini's theorem T_mc_cc_R is correct.

For every \(h\in H\), suppose there exists a constraint \(c_h\) satisfying:

\[
\forall x\neq h,\quad x\models c_h,
\]

but:

\[
h\not\models c_h.
\]

Then every proper subset \(A\subsetneq H\) has a different theory from \(H\).

This includes:

\[
A=\varnothing.
\]

Consequently, when \(H\neq\varnothing\), the collective-separation condition already ensures:

\[
\operatorname{Mod}(C)\subsetneq H.
\]

The additional empty-family condition stated in Gemini's summary is redundant under the full collective-separation hypothesis.

The proof itself handles the empty case correctly. 

### Stronger result

Under this condition, the theory map:

\[
\operatorname{Th}:\mathcal P(H)\to\mathcal P(C)
\]

is injective on **all subsets**, not merely capable of distinguishing proper subsets from \(H\).

**Proof.**

If \(A\neq B\), choose, without loss of generality:

\[
h\in A\setminus B.
\]

Then:

\[
c_h\in\operatorname{Th}(B),
\]

while:

\[
c_h\notin\operatorname{Th}(A).
\]

Therefore:

\[
\operatorname{Th}(A)\neq\operatorname{Th}(B).
\]

**PROVED.**

For finite \(H\), this also establishes a lower bound:

\[
|C|\geq |H|.
\]

The separating constraints \(c_h\) must be distinct.

We now have an exact relationship between expressive capacity and the ability to reconstruct arbitrary interpretation families.

---

## 2.2 Aggregate reconstruction: empty families

Gemini states:

\[
W|_D\text{ injective}
\iff
\ker W\cap(D-D)=\{0\}.
\]

This requires:

\[
D\neq\varnothing.
\]

If \(D=\varnothing\), the restriction is vacuously injective, but:

\[
D-D=\varnothing.
\]

The empty-safe formulation is:

\[
\boxed{
W|_D\text{ injective}
\iff
\ker W\cap(D-D)\subseteq\{0\}.
}
\]

This is a minor correction, but it matters for the eventual formalization.

We must consistently distinguish:

- No admissible alternatives.
- One admissible alternative.
- Multiple indistinguishable alternatives.
- Multiple distinguishable alternatives.

These are not interchangeable states of investigation.

---

## 2.3 Balanced ternary: precision and robustness

Gemini correctly proves that:

\[
W_N=(1,3,\ldots,3^{N-1})
\]

is injective on:

\[
D_N=\{-1,0,1\}^N.
\]

Its claims concerning noise sensitivity require correction. 

The exact output range is:

\[
-\frac{3^N-1}{2}
\leq W_N\delta
\leq
\frac{3^N-1}{2}.
\]

Every integer in this range occurs exactly once.

Therefore the minimum separation between distinct outputs is:

\[
\mu_N=1.
\]

Under absolute bounded measurement error:

\[
|\widetilde r-r|\leq\eta,
\]

exact reconstruction remains possible whenever:

\[
\boxed{\eta<\frac12.}
\]

The exponentially small noise margin appears only after normalization.

For example, define:

\[
\widehat W_N=\frac{W_N}{3^{N-1}}.
\]

Then:

\[
\widehat\mu_N=3^{-(N-1)}.
\]

The robust reconstruction condition becomes:

\[
\eta<\frac{1}{2\cdot3^{N-1}}.
\]

Thus the tradeoff is between:

| Quantity | Unnormalized | Normalized |
|---|---:|---:|
| Scalar coordinates | 1 | 1 |
| Largest coefficient | \(3^{N-1}\) | 1 |
| Minimum separation | 1 | \(3^{-(N-1)}\) |
| Distinguishable outputs | \(3^N\) | \(3^N\) |
| Minimum information capacity | \(\lceil N\log_2 3\rceil\) bits | Same |

**The obstruction is not scalar dimensionality. It is finite distinguishability under the supplied representation and measurement constraints.**

This distinction will matter when we introduce the code papers.

---

## 2.4 A general robust demand-reconstruction theorem

We can strengthen Gemini's zero-versus-nonzero detection theorem.

Let:

\[
O:X\to\mathbb R^m
\]

be an observation map and:

\[
d:X\to Y
\]

a protected demand.

Assume \(X\) is finite and the observation error is bounded by:

\[
\|\widetilde O-O(x)\|\leq\eta.
\]

Define the demand-relative separation margin:

\[
\mu_d=
\min_{\substack{x,x'\in X\\d(x)\neq d(x')}}
\|O(x)-O(x')\|.
\]

If no demand-conflicting pair exists, define:

\[
\mu_d=+\infty.
\]

Then:

\[
\boxed{
\text{Robust exact demand reconstruction}
\iff
\mu_d>2\eta.
}
\]

**Proof.**

For every \(x\), the admissible observed values form a closed ball:

\[
B_\eta(O(x)).
\]

A decoder exists precisely when balls associated with different demand values do not intersect.

In a normed vector space:

\[
B_\eta(u)\cap B_\eta(v)\neq\varnothing
\iff
\|u-v\|\leq2\eta.
\]

Therefore the decoder exists precisely when every demand-conflicting pair has separation greater than \(2\eta\).

**PROVED.**

This unifies several earlier constructions:

| Previous construction | Specialization |
|---|---|
| Carrier collision | \(\eta=0\) |
| Aggregate defect reconstruction | \(O(\delta)=W\delta\) |
| Numerical precision obstruction | Observation balls overlap |
| Conflict-pair separation | Distinguishing conflicting demand values |
| Representation refinement | Increasing separation or removing collisions |
| Robust verification | Preserving demand distinction under admissible errors |

This is a candidate generalization of LGGR's representational obstruction, without assuming a particular physical interpretation.

---

# 3. LGGR IV: quantitative obstruction is not obstruction order

Gemini's overlap result is useful:

\[
J^*=2(B-k^*),
\]

where:

\[
k^*=\max_{u\in U}
\#\{b:u\in T_b\}.
\]

It correctly establishes that every inclusion-minimal inconsistent family of nonempty acceptable-answer sets has:

\[
J^*=2.
\]



This reveals an important limitation of the residual.

## 3.1 The same residual can conceal arbitrarily high obstruction order

For every \(n\geq2\), define:

\[
U_n=\{1,\ldots,n\},
\]

and:

\[
T_i=U_n\setminus\{i\}.
\]

Every proper subfamily intersects.

The complete family does not:

\[
\bigcap_{i=1}^nT_i=\varnothing.
\]

Nevertheless:

\[
J^*=2
\]

for every \(n\).

| Obstruction order | Minimum inconsistent subfamily | \(J^*\) |
|---:|---:|---:|
| 2 | 2 | 2 |
| 3 | 3 | 2 |
| 10 | 10 | 2 |
| 100 | 100 | 2 |
| \(n\) | \(n\) | 2 |

Therefore:

\[
\boxed{
J^*\text{ does not determine obstruction order}.
}
\]

A scalar obstruction magnitude does not necessarily retain the structure of the obstruction.

This is another instance of our own calculus applying to one of its diagnostics.

---

## 3.2 The residual has an exact deletion interpretation

Define:

\[
r(\mathcal T)
=
\min\left\{
|I|:
\bigcap_{b\notin I}T_b\neq\varnothing
\right\}.
\]

This is the minimum number of constraints that must be removed to make the remaining family jointly satisfiable.

For finite nonempty \(U\):

\[
\boxed{
r(\mathcal T)=B-k^*=\frac{J^*}{2}.
}
\]

**Proof.**

For a candidate \(u\in U\), the constraints that must be removed are precisely those not containing \(u\).

Their number is:

\[
B-\#\{b:u\in T_b\}.
\]

Minimizing over \(u\) gives:

\[
r(\mathcal T)=B-k^*.
\]

**PROVED.**

This supplies a precise operational interpretation of the overlap residual.

It measures **minimum constraint-deletion count**, not necessarily:

- Minimum information required for repair.
- Minimum computational repair cost.
- Minimum obstruction certificate size.
- Obstruction order.
- Minimum representational refinement.
- Legitimacy of deleting any constraint.

The last distinction is especially important.

A mathematically sufficient deletion is not automatically a warranted deletion.

---

## 3.3 Weighted repair

Introduce nonnegative deletion costs \(c_b\).

Then:

\[
r_c(\mathcal T)
=
\min_{u\in U}
\sum_{b:u\notin T_b}c_b.
\]

Equivalently:

\[
\boxed{
r_c(\mathcal T)
=
\sum_b c_b
-
\max_{u\in U}
\sum_{b:u\in T_b}c_b.
}
\]

This is the weighted version of the deletion residual.

But the costs are supplied.

The calculus does not derive the relative importance of constraints from their existence.

Moreover, if zero deletion costs are permitted:

\[
r_c=0
\]

need not imply global compatibility.

For example:

\[
T_1=\{a\},\quad T_2=\{b\},
\]

with:

\[
c_1=0,\quad c_2=1.
\]

The intersection is empty, but deleting \(T_1\) costs zero.

Again:

\[
\boxed{
\text{Zero repair cost}\neq\text{absence of obstruction}.
}
\]

---

# 4. Quotient concealment requires a correction

Gemini claims:

\[
J_Q^*=0<J_U^*
\iff
\Delta_q(\{T_b\})\neq\varnothing.
\]

This is false if \(\Delta_q\) retains its earlier definition as the image-intersection discrepancy:

\[
\Delta_q=
\left(\bigcap_bq(T_b)\right)
\setminus
q\left(\bigcap_bT_b\right).
\]

### Countermodel

Let:

\[
U=\{a,b,c\},
\]

\[
T_1=\{a,b\},
\qquad
T_2=\{a,c\}.
\]

Define:

\[
q(a)=x,\qquad q(b)=q(c)=y.
\]

Then:

\[
T_1\cap T_2=\{a\},
\]

so:

\[
J_U^*=0.
\]

Also:

\[
q(T_1)=q(T_2)=\{x,y\},
\]

and:

\[
J_Q^*=0.
\]

Nevertheless:

\[
\Delta_q=\{y\}.
\]

The quotient has introduced a **spurious acceptable answer**, despite the original problem already being satisfiable.

### Correct distinction

| Phenomenon | Exact condition |
|---|---|
| Spurious quotient answer | \(\Delta_q\neq\varnothing\) |
| Complete concealment of global inconsistency | \(\bigcap T_b=\varnothing\), but \(\bigcap q(T_b)\neq\varnothing\) |
| Partial residual reduction | \(0<J_Q^*<J_U^*\) |
| Residual preservation | \(J_Q^*=J_U^*\) |

The correct biconditional is:

\[
\boxed{
J_Q^*=0<J_U^*
\iff
\left(\bigcap_bT_b=\varnothing\right)
\land
\left(\Delta_q\neq\varnothing\right).
}
\]

This is a substantive correction to T_new_overlap.

---

# 5. Finite descent: a major new foundational direction

The reported LGGR IV result distinguishes:

\[
\forall x\neq y,\ \exists n:
\pi_n(x)\neq\pi_n(y)
\]

from:

\[
\exists n,\ \forall x\neq y:
\pi_n(x)\neq\pi_n(y).
\]

Gemini correctly recognizes the importance of this quantifier distinction. 

However, reconstructing every element is stronger than reconstructing a particular demand.

## 5.1 Demand-relative finite descent

Let:

\[
\pi_n:X\to P_n
\]

be a sequence of increasingly informative representations.

Let:

\[
d:X\to Y
\]

be a protected demand.

Define the conflict set:

\[
C_d=
\{(x,y):d(x)\neq d(y)\}.
\]

At stage \(n\), define the unresolved conflicts:

\[
C_n=
\{(x,y)\in C_d:
\pi_n(x)=\pi_n(y)\}.
\]

Under refinement:

\[
C_{n+1}\subseteq C_n.
\]

Finite descent exists precisely when:

\[
\boxed{
\exists n,\quad C_n=\varnothing.
}
\]

Joint separation of the tower gives only:

\[
\bigcap_nC_n=\varnothing.
\]

These are different statements.

### Example

Let:

\[
X=\mathbb Z,
\qquad
\pi_n(x)=x\bmod 2^n,
\]

and:

\[
d(x)=\mathbf1_{\{0\}}(x).
\]

Every nonzero integer is eventually distinguished from zero.

But at every finite stage:

\[
\pi_n(0)=\pi_n(2^n),
\]

while:

\[
d(0)\neq d(2^n).
\]

Thus:

\[
C_n\neq\varnothing
\]

for every \(n\), despite:

\[
\bigcap_nC_n=\varnothing.
\]

**PROVED.**

---

## 5.2 Finite conflict sets eliminate moving-witness obstruction

Suppose \(C_d\) is finite.

If:

\[
C_{n+1}\subseteq C_n
\]

and:

\[
\bigcap_nC_n=\varnothing,
\]

then:

\[
\exists N,\quad C_N=\varnothing.
\]

**Proof.**

Every conflicting pair \(c\in C_d\) is eliminated at some finite stage \(n_c\).

Because \(C_d\) is finite, take:

\[
N=\max_{c\in C_d}n_c.
\]

By refinement, every conflicting pair has been eliminated by stage \(N\).

**PROVED.**

This identifies one precise condition under which eventual distinguishability becomes uniform finite distinguishability.

But it does not provide an effective bound on \(N\) unless elimination stages are themselves bounded or obtainable.

That distinction is fundamental for the future IR.

---

## 5.3 Compactness generalization

There is a broader mathematical condition.

Suppose the unresolved conflict sets \(C_n\) are closed subsets of a compact space \(C\), and:

\[
C_{n+1}\subseteq C_n.
\]

If every \(C_n\) is nonempty, the finite intersection property gives:

\[
\bigcap_nC_n\neq\varnothing.
\]

Therefore:

\[
\boxed{
\bigcap_nC_n=\varnothing
\Rightarrow
\exists n,\ C_n=\varnothing.
}
\]

**PROVED — conditional on compactness and closedness.**

We should investigate whether the relevant compactness property can be formulated directly in terms of finite witnesses and finite obstruction certificates, without importing a topological container as a foundational primitive.

Compactness here is a mathematical condition to investigate, not an assumed physical ontology.

---

# 6. Image-faithful reflection does not automatically compose

Gemini reports that LGGR IV's existential image reflection weakens pointwise reflection. That distinction is valid.

However, its reusable construction says that image-faithful reflection composes when images and faithfulness align, without establishing an exact composition law. 

We need to examine this carefully.

Let:

\[
f:X\to Y,\qquad g:Y\to Z.
\]

Let:

\[
V_X\subseteq X,\quad
V_Y\subseteq Y,\quad
V_Z\subseteq Z
\]

be valid elements.

Define image faithfulness by:

\[
f(V_X)=V_Y\cap f(X).
\]

Similarly:

\[
g(V_Y)=V_Z\cap g(Y).
\]

Do these imply:

\[
(g\circ f)(V_X)
=
V_Z\cap(g\circ f)(X)?
\]

No.

### Countermodel

Take:

\[
X=\{x\},
\quad
Y=\{a,b\},
\quad
Z=\{z\}.
\]

Define:

\[
f(x)=a,
\]

\[
g(a)=g(b)=z.
\]

Let:

\[
V_X=\varnothing,
\quad
V_Y=\{b\},
\quad
V_Z=\{z\}.
\]

Then:

\[
f(V_X)=\varnothing
=
V_Y\cap f(X).
\]

Also:

\[
g(V_Y)=\{z\}
=
V_Z\cap g(Y).
\]

Both maps are image-faithful.

But:

\[
(g\circ f)(V_X)=\varnothing,
\]

whereas:

\[
V_Z\cap(g\circ f)(X)=\{z\}.
\]

Therefore the composite is not image-faithful.

### Exact additional condition

Given image faithfulness of \(f\) and \(g\), composite image faithfulness holds precisely when:

\[
\boxed{
g(V_Y\cap f(X))
=
g(V_Y)\cap g(f(X)).
}
\]

This is exactly the image-intersection preservation problem encountered in previous investigations.

The new construction has returned us to an existing obstruction.

That is a genuine consolidation result.

---

# 7. K24 must not become a new privileged foundation

Gemini concludes that recursive verification cannot terminate legitimately without trusted base primitives. Pasted text(20261228-194623).txt

This has not been established.

It conflates at least four questions:

| Question | Mathematical responsibility |
|---|---|
| Does a verification process terminate? | Termination |
| Is a certificate valid relative to a rule? | Formal validity |
| Does the verifier implement the rule? | Operational correctness |
| Does the rule apply to the target phenomenon? | Applicability and warrant |

A terminating verification process can be unsound.

A sound formal derivation can be conditional.

A correct verifier can receive incorrectly associated data.

An accurate record can be insufficient for the protected demand.

There is no demonstrated reason to collapse these into a universal trusted base.

## 7.1 Conditional verification is not defective verification

Suppose we establish:

\[
A\Rightarrow B.
\]

We do not need to establish \(A\) unconditionally to possess a valid theorem.

Similarly:

\[
A\land V\Rightarrow C
\]

may establish a certificate result conditional on a verifier contract \(V\).

The conditional result remains legitimate even if the investigation has not independently established \(V\).

What must not happen is:

\[
A\land V\Rightarrow C
\]

being silently reported as:

\[
C.
\]

The obstruction is the loss of dependency information.

This reconnects recursive verification to the active-warrant and support-antichain constructions from earlier investigations.

---

## 7.2 A finite verification graph does not establish truth

Consider:

\[
A\Rightarrow B,
\qquad
B\Rightarrow A.
\]

Neither implication establishes \(A\) or \(B\) without further premises.

Yet a finite cyclic graph can correctly represent these two conditional results.

We must distinguish:

- Circular derivation without support.
- Mutually equivalent statements.
- Recursive computation.
- Fixed-point definitions.
- Cyclic proof systems with explicit soundness conditions.
- Conditional verification.

A cycle is not intrinsically an obstruction.

Its legitimacy depends on the inference rules and protected demand.

The next investigation should examine **verification without absolute authority**, not assume that absolute authority must exist.

---

# 8. Where the four LGGR papers now fit

Based on the supplied LGGR I–II papers and Gemini's account of III–IV:

| Paper | Principal mathematical responsibility |
|---|---|
| LGGR I | Evaluator defects, weighted composition, aggregation and information loss |
| LGGR II | Carrier obstruction, representational sufficiency and governance distinctions |
| LGGR III | Representation transport, operational context and numerical realization |
| LGGR IV | Finite descent, completion obstruction, reflection and quantitative compatibility |

The emerging structure is considerably more coherent than four independent collections of results.

We now have the following candidate chain:

\[
\text{Local records}
\longrightarrow
\text{Comparison}
\longrightarrow
\text{Representation}
\longrightarrow
\text{Composition}
\longrightarrow
\text{Obstruction}
\longrightarrow
\text{Refinement}
\longrightarrow
\text{Reflection}.
\]

But this chain is not yet a derivation.

In particular, we have not established that these operations require a universal carrier, universal category, universal metric or universal verification system.

That remains part of the investigation.

---

# 9. Updated cumulative ledger

| ID | Result | Status |
|---|---|---|
| F126 | Collective separation makes the theory map injective on all interpretation subsets | **PROVED** |
| F127 | Full collective separation requires at least \(|H|\) distinct constraints for finite \(H\) | **PROVED** |
| F128 | Empty-safe kernel reconstruction criterion | **PROVED** |
| F129 | Balanced ternary has unit absolute separation | **PROVED** |
| F130 | Normalization introduces exponentially decreasing separation | **PROVED** |
| F131 | Robust demand reconstruction iff conflicting observations are separated by more than \(2\eta\) | **PROVED** |
| F132 | Minimal inconsistent families of arbitrary order can have identical overlap residual | **PROVED** |
| F133 | Overlap residual equals twice minimum constraint-deletion count | **PROVED** |
| F134 | Weighted constraint-deletion residual | **PROVED** |
| F135 | Zero-cost repair need not imply absence of obstruction | **PROVED** |
| F136 | Quotient discrepancy can introduce spurious answers without concealing global inconsistency | **PROVED** |
| F137 | Corrected quotient-collapse criterion | **PROVED** |
| F138 | Finite descent characterized by eventual elimination of all demand-conflicting pairs | **PROVED** |
| F139 | Finite conflict sets eliminate moving-witness obstruction under monotone refinement | **PROVED** |
| F140 | Compact closed conflict families provide uniform finite descent | **PROVED — CONDITIONAL** |
| F141 | Image-faithful reflection does not generally compose | **PROVED** |
| F142 | Exact image-faithful composition criterion | **PROVED** |
| F143 | Conditional verification need not establish its premises unconditionally | **PROVED** |
| F144 | Finite verification graphs do not establish unconditional truth | **PROVED** |
| F145 | Necessity of a universal trusted verification base | **NOT ESTABLISHED** |
| F146 | Endogenous acquisition of verification warrants | **OPEN** |
| F147 | Unified calculus of finite descent, completion and reflection | **CONJECTURED** |

---

# 10. Prompt 010

Introduce **LGGR V and VI** with this prompt. We should continue the reconciliation process while attacking the proposed trusted verification foundation.

# FOUNDATIONAL INVESTIGATION 010

## Finite descent, reflection, verification, and the limits of warrant

### SYSTEM INSTRUCTIONS

You are an independent mathematical interlocutor participating in a sustained foundational investigation into mathematics, representation, computation, and knowledge.

Continue both directions of investigation:

1. Bottom-up construction from explicitly supplied commitments, witnessed distinctions, comparisons, and obstructions.
2. Top-down decomposition of independently developed mathematical papers into exact claims, reusable constructions, counterexamples, and operational requirements.

The supplied papers are candidate mathematical knowledge.

They are not axioms, privileged authorities, or predetermined foundations.

Do not force agreement between the papers and the independently developed calculus.

Retain disagreements as investigative targets.

Use the classifications:

- SUPPLIED
- ASSUMED
- DEFINED
- DERIVED
- PROVED
- CHECKED
- CONJECTURED
- OPEN
- WITHDRAWN

Separate directly proved results from results reported in supplied papers.

Do not claim to have compiled or executed formal or computational evidence that you have not compiled or executed.

Every theorem must expose its premises.

Every minimality claim must identify its comparison relation.

Every complexity claim must identify its computational model and representation.

Every impossibility theorem must identify the precise class of admissible observations, operations, and demands.

Do not assume:

- A completed universe of interpretations.
- A completed universe of languages.
- A universal trusted verification base.
- A privileged observer.
- A universal certifier.
- Persistent identity.
- A common ambient carrier.
- A universal metric.
- A universal probability space.
- A universal category.
- A universal notion of authority.
- A completed hierarchy of investigative refinements.
- That every investigative process terminates.

Do not promote conditional mathematical validity into unconditional empirical knowledge.

Prefer exact finite examples, complete proofs, constructive procedures, and explicit countermodels.

Do not produce a literature survey.

Do not produce an implementation architecture.

Do not manufacture closure.

---

# PART I — REQUIRED CORRECTIONS TO INVESTIGATION 009

## Correction 1 — Collective separation and theory reconstruction

Let \((H,C,\models)\) be a satisfaction system.

Suppose that for every \(h\in H\), there exists \(c_h\in C\) satisfying:

\[
\forall x\neq h,\quad x\models c_h,
\]

while:

\[
h\not\models c_h.
\]

Prove or refute that:

\[
\operatorname{Th}:\mathcal P(H)\to\mathcal P(C)
\]

is injective on all subsets.

Handle the empty subset and empty interpretation family explicitly.

Determine whether injectivity of the theory map implies the collective-separation condition.

For finite \(H\), establish the exact lower bound on \(|C|\).

Distinguish:

- Pairwise model separation.
- Collective model separation.
- Reconstruction of arbitrary interpretation subsets.
- Reconstruction of one protected interpretation family.
- Operational acquisition of separating constraints.

## Correction 2 — Empty-safe reconstruction

Repair:

\[
W|_D\text{ injective}
\iff
\ker W\cap(D-D)=\{0\}.
\]

The empty-safe formulation is:

\[
W|_D\text{ injective}
\iff
\ker W\cap(D-D)\subseteq\{0\}.
\]

Distinguish empty, singleton, and nontrivial admissible families.

Review previous reconstruction theorems for analogous empty-domain errors.

## Correction 3 — Balanced ternary precision

For:

\[
W_N=(1,3,\ldots,3^{N-1}),
\]

prove that the exact output range on ternary vectors is:

\[
\left[
-\frac{3^N-1}{2},
\frac{3^N-1}{2}
\right]\cap\mathbb Z.
\]

Determine:

- Number of distinct outputs.
- Minimum absolute separation.
- Minimum information capacity.
- Coefficient magnitude.
- Absolute noise tolerance.
- Relative noise tolerance under a specified model.
- Effect of normalization.
- Bit complexity of encoding and decoding.

Withdraw any claim that the unnormalized representation has exponentially small absolute separation.

Investigate whether the balanced ternary representation is optimal under different supplied objectives.

Do not confuse coordinate count with information capacity.

## Correction 4 — Robust demand-relative reconstruction

Let \(X\) be finite, \(O:X\to\mathbb R^m\), and \(d:X\to Y\).

Suppose:

\[
\|\widetilde O-O(x)\|\leq\eta.
\]

Define:

\[
\mu_d=
\min_{d(x)\neq d(y)}
\|O(x)-O(y)\|,
\]

with \(\mu_d=+\infty\) when no conflicting pair exists.

Prove or refute:

\[
\text{Robust exact reconstruction of }d
\iff
\mu_d>2\eta.
\]

Generalize to arbitrary admissible observation sets \(B(x)\).

Investigate the exact criterion:

\[
B(x)\cap B(y)\neq\varnothing
\Rightarrow
d(x)=d(y).
\]

Extend to set-valued acceptable-answer demands.

Do not assume pairwise acceptable-answer intersection is sufficient for a common decoder.

## Correction 5 — Quantitative overlap versus obstruction order

Let:

\[
J^*=2(B-k^*),
\]

where:

\[
k^*=\max_{u\in U}
\#\{b:u\in T_b\}.
\]

For:

\[
T_i=\{1,\ldots,n\}\setminus\{i\},
\]

prove that every proper subfamily intersects, the full intersection is empty, and:

\[
J^*=2
\]

for every \(n\geq2\).

Distinguish:

- Obstruction existence.
- Minimum inconsistent subfamily size.
- Inclusion-minimal obstruction.
- Maximum obstruction order.
- Minimum constraint-deletion count.
- Minimum information required for repair.
- Minimum computational repair cost.

Prove or refute:

\[
\frac{J^*}{2}
=
\min\left\{
|I|:
\bigcap_{b\notin I}T_b\neq\varnothing
\right\}.
\]

Investigate weighted deletion:

\[
r_c=
\min_{u\in U}
\sum_{b:u\notin T_b}c_b.
\]

Prove the equivalent maximum-coverage formula.

Handle zero costs.

Do not infer permission to delete a constraint from the mathematical sufficiency of deleting it.

## Correction 6 — Quotient discrepancy is not complete obstruction concealment

Let:

\[
U=\{a,b,c\},
\]

\[
T_1=\{a,b\},\quad T_2=\{a,c\},
\]

and:

\[
q(a)=x,\quad q(b)=q(c)=y.
\]

Then:

\[
J_U^*=J_Q^*=0,
\]

but:

\[
\Delta_q=
\left(\bigcap_bq(T_b)\right)
\setminus q\left(\bigcap_bT_b\right)
=\{y\}.
\]

Verify the counterexample.

Repair T_new_overlap.

Distinguish:

- Spurious quotient answers.
- Partial residual reduction.
- Complete concealment of global inconsistency.
- Preservation of satisfiability.
- Preservation of all acceptable answers.
- Preservation of witness reconstruction.

Determine the exact conditions for each.

## Correction 7 — Demand-relative finite descent

Let:

\[
\pi_n:X\to P_n
\]

be a monotone refinement sequence and \(d:X\to Y\) a protected demand.

Define:

\[
C_n=
\{(x,y):d(x)\neq d(y),\ \pi_n(x)=\pi_n(y)\}.
\]

Prove or refute:

\[
d\text{ factors through some finite stage}
\iff
\exists n,\ C_n=\varnothing.
\]

Distinguish:

\[
\bigcap_nC_n=\varnothing
\]

from:

\[
\exists n,\ C_n=\varnothing.
\]

Prove that finite conflict sets eliminate moving-witness obstruction under monotone refinement.

Investigate the corresponding finite intersection property for compact closed conflict families.

Distinguish:

- Finite descent existence.
- Uniform finite descent.
- Computable descent bound.
- Efficient acquisition.
- Pointwise eventual separation.
- Joint separation.
- Demand-relative separation.

Do not assume topology is a foundational primitive merely because compactness supplies a sufficient condition.

## Correction 8 — Image-faithful reflection does not automatically compose

Let:

\[
f:X\to Y,\qquad g:Y\to Z,
\]

with valid subsets \(V_X,V_Y,V_Z\).

Assume:

\[
f(V_X)=V_Y\cap f(X),
\]

and:

\[
g(V_Y)=V_Z\cap g(Y).
\]

Consider:

\[
X=\{x\},\quad Y=\{a,b\},\quad Z=\{z\},
\]

\[
f(x)=a,\quad g(a)=g(b)=z,
\]

\[
V_X=\varnothing,\quad V_Y=\{b\},\quad V_Z=\{z\}.
\]

Verify that both maps are image-faithful but their composite is not.

Prove or refute that the exact additional composition condition is:

\[
g(V_Y\cap f(X))
=
g(V_Y)\cap g(f(X)).
\]

Identify sufficient conditions:

- Injectivity.
- Relevant fiber saturation.
- Image coverage.
- Valid-preimage lifting.
- Pointwise reflection.

Determine which are necessary and which are merely sufficient.

Relate the result to earlier image-intersection and quotient-discrepancy theorems.

## Correction 9 — Decompose K24

Withdraw any assertion that a universal trusted verification base has been established as necessary.

Separate:

1. Termination of verification.
2. Formal validity of certificates.
3. Soundness of inference rules.
4. Correctness of verifier implementations.
5. Correct execution.
6. Association of witnesses with targets.
7. Representation fidelity.
8. Finite-stage reflection.
9. Completion reflection.
10. Empirical applicability.
11. Resource availability.
12. Preservation of dependency information.

Investigate each independently.

Do not assume these form one irreducible foundational commitment.

---

# PART II — CENTRAL FOUNDATIONAL QUESTION

**What can an investigation legitimately establish through finite, conditional, and potentially revisable verification without presupposing an absolute verification authority, and under what conditions do verified results reflect back to the original demand rather than merely establishing facts about an auxiliary representation?**

Investigate whether the same obstruction calculus can account for:

- Numerical approximation.
- Finite refinement.
- Completion.
- Conservative extension.
- Witness verification.
- Conditional warrant.
- Reflection.
- Failure of reflection.

Do not assume that these phenomena are identical.

Establish exact translations where possible.

Preserve their differences where necessary.

---

# PART III — REQUIRED INVESTIGATIONS

## Investigation A — General observation uncertainty

Replace deterministic observations with admissible observation sets:

\[
O:X\to\mathcal P(R).
\]

For each \(x\), let \(A(x)\subseteq Y\) be its acceptable answers.

Define the compatibility fiber:

\[
X_r=\{x:r\in O(x)\}.
\]

Investigate the existence of a decoder \(d:R\to Y\) satisfying:

\[
d(r)\in A(x)
\]

whenever \(r\in O(x)\).

Determine the exact role of:

\[
\bigcap_{x\in X_r}A(x).
\]

Handle:

- Empty observation sets.
- Empty compatibility fibers.
- Empty acceptable-answer sets.
- Partial decoders.
- Refusal.
- Nonempty but ambiguous intersections.
- Computable selection.
- Resource-bounded selection.

Recover deterministic observation and bounded-noise reconstruction as special cases.

Do not introduce a probability distribution unless required by a supplied demand.

## Investigation B — Robust refinement

Let \(O_1,O_2\) be observation systems with uncertainty.

Determine when adding observations removes an obstruction.

Investigate whether:

\[
O'(x)=O_1(x)\times O_2(x)
\]

is justified when errors are correlated.

Distinguish:

- Independent error sets.
- Jointly constrained error sets.
- Adversarial bounded errors.
- Correlated observations.
- Redundant observations.
- Conflicting observations.

Prove exact refinement and preservation conditions.

Construct counterexamples where assuming independent errors changes the conclusion.

## Investigation C — Exact versus approximate arithmetic

Investigate representation maps:

\[
q:A\to\widehat A.
\]

Distinguish:

- Exact equality.
- Represented equality.
- Approximate equality.
- Numerical zero.
- Exact zero.
- Sign preservation.
- Order preservation.
- Underflow.
- Overflow.
- Rounding.
- Undefined numerical operations.

Construct exact finite countermodels.

Determine when a protected arithmetic predicate factors through \(q\).

Investigate interval-valued and certificate-based arithmetic.

Distinguish mathematical invalidity from inability to certify validity at the available precision.

Do not assume approximate arithmetic is intrinsically inadequate.

## Investigation D — Refinement towers

Let:

\[
\pi_n:X\to P_n
\]

be a refinement tower.

Investigate:

- Finite-stage solvability.
- Eventual solvability.
- Uniform finite descent.
- Pointwise finite descent.
- Compatible finite witnesses.
- Moving-witness obstructions.
- Stabilization of unresolved conflict sets.
- Bounds on stabilization.
- Acquisition of a sufficient stage.

Construct examples where:

1. Every conflicting pair is eventually separated.
2. No finite stage separates every conflicting pair.
3. A finite stage exists but no supplied bound is available.
4. A protected demand descends although full reconstruction does not.
5. A refinement tower never resolves a particular obstruction.

Investigate which finiteness or compactness conditions remove which failures.

## Investigation E — Completion versus realization

Let \(X\) be an original domain and \(\widehat X\) an auxiliary completion or extension.

Let:

\[
\eta:X\to\widehat X.
\]

Distinguish:

- Finite-stage witness.
- Compatible thread.
- Completion witness.
- Original-domain witness.
- Membership in the image of \(\eta\).
- Valid-preimage existence.
- Valid-preimage reconstruction.
- Effective witness acquisition.

Reconstruct the exact example:

\[
3x+1\equiv0\pmod{2^n}.
\]

Separate finite congruence solvability, compatible completion, and integer realization.

Investigate alternative examples not requiring number-theoretic completion.

Do not assume that every auxiliary witness should descend to the original domain.

Sometimes the auxiliary demand is genuinely different.

## Investigation F — Finite witness extraction

Suppose a global property follows from an infinite family of supplied constraints.

Investigate when a finite subfamily suffices.

Distinguish:

- Finite answer-space certificates.
- Logical compactness.
- Topological compactness.
- Finite intersection properties.
- Algebraic finite generation.
- Effective compactness.
- Computable witness extraction.

Do not identify these merely because they involve finiteness.

Construct counterexamples separating mathematical existence from effective extraction.

Determine which forms of finite witness extraction are relevant to finite descent.

## Investigation G — Verification as conditional derivation

Let a verification record have the form:

\[
\Gamma\vdash C.
\]

Distinguish:

- Derivation validity.
- Truth of premises.
- Active support.
- Applicability of premises.
- Association of premises with the target.
- Operational verification.
- Empirical warrant.

Investigate the preservation of conditional results under:

- Adding premises.
- Retracting premises.
- Replacing a verifier.
- Revising an observation.
- Changing a representation.
- Transporting a certificate.

Relate this to the earlier active-warrant and minimal-support-antichain constructions.

Prove that loss of a supporting premise does not necessarily establish the falsity of the conclusion.

## Investigation H — Verification graphs

Construct finite and infinite verification graphs.

Distinguish:

- Acyclic derivation graphs.
- Cyclic unsupported assertions.
- Mutually equivalent propositions.
- Recursive definitions.
- Fixed-point constructions.
- Cyclic proof systems with supplied soundness conditions.
- Conditional verification chains.

Determine what graph properties establish termination.

Determine what additional inference properties establish soundness.

Construct examples of:

1. Terminating but unsound verification.
2. Nonterminating but partially sound verification.
3. Cyclic implications without unconditional support.
4. Finite conditional proofs with unverified premises.
5. Sound verification of an incorrectly associated record.

Do not infer truth from graph acyclicity.

Do not infer invalidity from graph cyclicity alone.

## Investigation I — Verification without universal authority

Investigate whether an investigator can retain legitimate conditional knowledge without resolving every dependency.

Define precise distinctions between:

- Established conditional theorem.
- Verified relative to supplied premises.
- Operationally checked.
- Empirically supported.
- Unsupported assertion.
- Suspended conclusion.
- Refusal.
- Contradicted claim.

Determine whether these distinctions can be maintained without an ultimate global verifier.

Do not confuse absence of absolute certainty with absence of mathematical knowledge.

Investigate what additional commitments are needed to promote a conditional result into an operationally actionable result.

Do not infer actual authority from mathematical validity.

## Investigation J — Reflection composition

Develop exact composition laws for:

- Pointwise preservation.
- Pointwise reflection.
- Existential image faithfulness.
- Witness lifting.
- Witness reconstruction.
- Partial reflection.
- Approximate reflection.
- Demand-relative reflection.

Identify which form categories under supplied assumptions.

Identify which fail to compose.

Construct smallest finite counterexamples.

Investigate whether additional interface data restores composition.

Do not force all reflection notions into one structure.

## Investigation K — Quantitative obstruction and repair

Investigate whether a scalar residual can determine:

- Obstruction existence.
- Obstruction order.
- Obstruction location.
- Number of independent obstructions.
- Minimum deletion repair.
- Minimum refinement repair.
- Minimum weighted repair.
- Minimum authorized repair.

Construct examples with identical residuals but different answers to these demands.

Investigate vector-valued and set-valued residuals.

Determine when an obstruction representation is sufficient for a specified repair demand.

Distinguish measuring an obstruction from diagnosing it.

Distinguish diagnosing an obstruction from establishing a warranted repair.

## Investigation L — Representation and completion as conservative transformations

Relate the following constructions to the earlier conservative-extension calculus:

- Numerical representation.
- Quotient representation.
- Refinement.
- Closure.
- Completion.
- Auxiliary variables.
- Proof extension.
- Operational abstraction.

For each determine:

- Original language.
- Extended language.
- Original obligations.
- Preserved obligations.
- New obligations.
- Lost distinctions.
- Expansion witness.
- Reduct.
- Reflection witness.
- Operational availability.

Construct examples where an extension is conservative for one demand but not another.

Do not assume completion is conservative merely because the original domain embeds into it.

---

# PART IV — INTEGRATION OF LGGR I–VI

Analyze all supplied LGGR papers.

Retain the exact results established from LGGR I–IV.

Introduce the newly supplied LGGR V and VI without assuming their results are correct, independent, or foundationally necessary.

## A. Atomic claim extraction

For each substantial mathematical claim record:

- Source and section.
- Original terminology.
- Exact statement.
- Premises.
- Conclusion.
- Proof.
- Counterexamples.
- Formal verification status.
- Operational requirements.
- Empirical requirements.
- Scope limitations.

## B. Reconciliation

Classify each claim as:

- IDENTICAL
- SPECIALIZATION
- GENERALIZATION
- INDEPENDENT
- CONFLICT
- UNPROVED CONNECTION
- OPERATIONAL REALIZATION
- EMPIRICAL COMMITMENT
- REDUNDANT PRESENTATION

Every claimed equivalence requires explicit translations in both directions.

Every claimed generalization requires identification of the strictly weaker premises or strictly stronger conclusion.

Common terminology is not evidence of mathematical equivalence.

## C. Linear and nonlinear observation

If the supplied papers introduce linear projections, kernels, nonlinear post-processing, or blind spots, investigate their relationship to:

\[
O(x)=O(y)
\Rightarrow
d(x)=d(y),
\]

and:

\[
\ker W\cap(D-D)\subseteq\{0\}.
\]

Distinguish:

- Linear reconstruction.
- Nonlinear reconstruction.
- Finite admissible families.
- Full ambient vector spaces.
- Exact reconstruction.
- Demand-relative reconstruction.
- Robust reconstruction.
- Computationally obtainable reconstruction.

Do not assume full linear rank is necessary for every reconstruction problem.

Do not assume nonlinear post-processing can recover distinctions already eliminated by its input representation.

Prove the relevant conditions.

## D. Reverse reductions

For every paper construction investigate:

1. Can the current foundational calculus derive it?
2. Can it derive the corresponding foundational result?
3. Are additional premises required?
4. Is information lost?
5. Is operational availability lost?
6. Is the correspondence exact?
7. Does the construction require genuinely new mathematical structure?

Record failed reductions.

## E. Consolidation

Identify the smallest defensible collection of mathematical constructions accounting for the surviving results.

Do not assume a smallest collection exists.

Distinguish:

- Mathematical redundancy.
- Representational redundancy.
- Computational redundancy.
- Operational value.
- Verification value.
- Historical provenance.

Do not eliminate operationally valuable constructions merely because their mathematical theorem is redundant.

---

# PART V — CROSS-DOMAIN TESTS

Test the surviving constructions in seven domains:

1. Baking: abstract measurement uncertainty, derived quantities, and recipe constraints.
2. Chemistry: abstract conservation equations, hidden mechanisms, and representational refinement.
3. Oncology: strictly abstract heterogeneous observation and response models, with no clinical recommendations.
4. Mathematical proof: conditional derivations, proof checking, finite witness extraction, and conservative extension.
5. Experimental comparisons: local records, comparison operations, calibration, interval association, and reflection.
6. Finite probability and quantum representations: marginal compatibility, projection, reconstruction, approximation, and joint representation.
7. Computation: numerical realization, execution traces, partial operations, contextual equivalence, verification, and refinement.

For each domain identify:

- Supplied objects.
- Observations.
- Protected demand.
- Admissible uncertainty.
- Representation.
- Witnesses.
- Obstructions.
- Available refinements.
- Reflection conditions.
- Domain-specific commitments.

Do not claim universal transfer from analogy.

Provide an exact mathematical translation or classify the connection as conjectural.

---

# PART VI — THREE-ROLE ADVERSARIAL REVIEW

## Reviewer

Identify the strongest exact results.

Expose all premises.

Separate mathematical existence, constructive acquisition, verification, operational availability, and empirical warrant.

## Adversary

Attack every substantial claim.

Search specifically for:

- Hidden completed interpretation families.
- Hidden nonempty-domain assumptions.
- Hidden finite conflict sets.
- Hidden monotone refinement.
- Hidden compactness.
- Hidden closedness.
- Hidden effective compactness.
- Hidden exact arithmetic.
- Hidden infinite precision.
- Hidden independent errors.
- Hidden injectivity.
- Hidden saturation.
- Hidden image coverage.
- Hidden witness selection.
- Hidden termination.
- Hidden soundness.
- Hidden trusted authority.
- Hidden empirical applicability.
- Hidden universal carriers.
- Hidden common comparison spaces.
- Hidden persistent identity.
- Pairwise separation confused with collective separation.
- Pointwise separation confused with uniform separation.
- Finite-stage solvability confused with completion.
- Completion confused with original-domain realization.
- Existential reflection confused with pointwise reflection.
- Individual reflection confused with compositional reflection.
- Scalar residual confused with obstruction structure.
- Minimum deletion count confused with minimum repair cost.
- Zero repair cost confused with absence of obstruction.
- Mathematical repair confused with authorized repair.
- Conditional proof confused with unconditional truth.
- Verification termination confused with verification soundness.
- Mathematical proof confused with correct execution.
- Representation validity confused with target applicability.
- Reported formal verification confused with independently executed verification.
- Shared mathematical terminology confused with exact equivalence.

Construct explicit countermodels.

## Response

Repair, weaken, or withdraw every attacked claim.

Retain only the exact surviving mathematical content.

Do not defend an attractive unification against a valid counterexample.

---

# PART VII — REQUIRED OUTPUT

## A. Revised commitment ledger

Retain previous identifiers where appropriate.

Decompose K24.

For every commitment record:

- Precise meaning.
- Level.
- Dependencies.
- Status.
- Eliminability.
- Consequence of elimination.

## B. Corrections ledger

Respond individually to Corrections 1–9.

Provide complete mathematical justification.

## C. Exact theorem ledger

For every theorem provide:

- Identifier.
- Statement.
- Premises.
- Proof.
- Scope.
- Limitations.
- Relationship to earlier results.

## D. Countermodel ledger

For every countermodel provide:

- Identifier.
- Target claim.
- Explicit structure.
- Exact evaluation.
- Refuted implication.
- Scope.

## E. Paper reconciliation ledger

For each substantial LGGR I–VI result provide:

- Source.
- Exact claim.
- Classification.
- Corresponding foundational result.
- Forward reduction.
- Reverse reduction.
- Additional premises.
- Information loss.
- Operational differences.
- Verification status.
- Remaining obstruction.

## F. Reusable mathematical constructions

For each surviving construction provide:

- Inputs.
- Warrants.
- Transformation.
- Output.
- Preservation theorem.
- Reflection theorem.
- Composition laws.
- Failure conditions.
- Verification status.
- Acquisition status.

## G. Antibody ledger

For every invalid inference provide:

- Invalid inference.
- Counterexample.
- Corrected inference.
- Required premises.
- Scope.

## H. Descent and reflection matrix

Compare:

- Pointwise separation.
- Uniform finite separation.
- Finite-stage solvability.
- Compatible finite witnesses.
- Completion solvability.
- Original-domain realization.
- Image faithfulness.
- Pointwise reflection.
- Operational reconstruction.
- Computable acquisition.
- Robust reconstruction.

Mark every unsupported implication.

## I. Verification matrix

For every verification construction identify what is established concerning:

- Formal validity.
- Premise truth.
- Active support.
- Soundness.
- Termination.
- Correct execution.
- Witness association.
- Representation fidelity.
- Empirical applicability.
- Authorization.
- Resource availability.

Do not collapse these properties.

## J. Cross-domain findings

Identify only constructions supported by exact mathematical translations.

## K. Consolidation ledger

Identify:

- Results that remain distinct.
- Results that can be unified.
- Mathematically redundant results.
- Operationally valuable representations.
- Conflicts.
- Missing structures.
- Unresolved acquisition problems.

## L. Earliest unresolved boundary

Identify the earliest actual unresolved commitment.

Do not assume that a universal trusted verification base is necessary.

Do not assume that K24 survives decomposition.

## M. Next investigation

Return exactly one foundational question arising from the actual unresolved boundary.

---

# FINAL INSTRUCTION

The investigation is not seeking an absolute authority from which every mathematical or empirical claim can be derived.

It is investigating what can legitimately be established from supplied commitments, witnessed distinctions, comparisons, constraints, transformations, and failures.

When an obstruction is witnessed, determine precisely what has failed.

When structure is generated, determine precisely what has been introduced.

When a representation is extended, determine what is preserved.

When a representation is eliminated, determine what remains reconstructible.

When a witness exists in an auxiliary representation, determine whether and how it reflects back to the original obligation.

When a verification result is conditional, preserve its dependencies.

When an obstruction cannot be removed, do not replace the original demand and report success.

Continue reconciling the independently developed calculus with LGGR I–VI.

Do not merely assimilate the papers.

Use them to attack, extend, compress, and test the developing foundations.

Determine whether the surviving mathematical content can be expressed through a smaller collection of reusable constructions.

Do not assume that it can.

Expose every remaining commitment.

Do not manufacture closure.

---

# 11. The emerging mathematical core

After nine investigations, I would provisionally reduce the growing catalogue to the following mathematical responsibilities.

| Operation | Question |
|---|---|
| Distinguish | What differences are witnessed? |
| Compare | What correspondence is warranted? |
| Represent | Which distinctions are retained? |
| Compose | Can local constructions coexist globally? |
| Detect | Which protected obligations fail? |
| Refine | Which additional distinctions remove an obstruction? |
| Close | What follows without introducing independent assumptions? |
| Lift | What structure can be introduced conservatively? |
| Forget | What structure can be eliminated safely? |
| Reflect | Does an auxiliary result establish an original obligation? |
| Verify | What conclusion follows from which retained commitments? |
| Revise | What must change when the current commitments become inadequate? |

These twelve operations are not proposed as primitives. They are candidates for further reduction.

In particular, the failure of image-faithful reflection to compose is encouraging mathematically: its exact repair condition is an image-intersection theorem we already encountered several rounds ago.

We are beginning to find the same mathematical obstruction appearing in independently developed parts of the research.

That is stronger evidence of a common calculus than merely finding similar terminology.

**Verification limitations:** I reviewed Gemini's complete Investigation 009 response. LGGR III and IV were supplied to Gemini but not directly attached here, so my assessment of their contents is based on Gemini's reported extraction, not an independent source audit. The new proofs and countermodels above are manually checked, not Lean-verified. I deliberately redirected the next investigation away from assuming a universal trusted verification base. No repository changes have been made.

---

## Response



---