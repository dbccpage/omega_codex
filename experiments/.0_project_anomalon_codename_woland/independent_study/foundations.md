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



---
