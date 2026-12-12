# Math monograph

One file. Each section is a source file from this folder, unchanged. AuthorityEffect: None.

<!-- source: 00_math_scope_provenance_and_notation.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Chapter 00: Mathematical Scope, Provenance, and Notation'
kind: mathematical-reference
audience:
- researchers
- engineers
- coding-agents
status: active
maturity: canonical
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - namespace_firewall
    - naming_pressure_recurrence
    - claim_stratification_grades
    - declared_exact_certified_scalar_law
    - chapter_dependency_topology
  prose_theorems:
    - exact_scalar_firewall_soundness
  lean_theorems: []
  finite_computations: []
  declared_policies:
    - claim_grade_tagging_policy
    - rational_scalar_specialization
  applications: []
  open_conjectures: []
coefficient_domain: "Declared Exact / Certified Scalars (ℚ, ℚ(α), Interval[ℚ])"
runtime_dependency: "None (Foundational Root)"
governance_dependency: "governance-pfp"
---

# Chapter 00: Mathematical Scope, Provenance, and Notation

**Status:** Canonical Mathematics Foundation (Spine Chapter 00)  
**Authority:** None. Epistemic scope, namespace definitions, and claim discipline.

---

## 1. Foundational Namespace Firewall

Before formulating any mathematical definitions or relations, the Symbol Game mathematical estate establishes the strict namespace and provenance separation:

$$\boxed{
\text{Genesis } S(n) \;\neq\; \text{MSS-}N \;\neq\; \text{SG-}N
}$$

| Namespace | Notation | Mathematical & Operational Role | Custody & Authority |
| :--- | :--- | :--- | :--- |
| **Genesis Derivation** | $\text{Genesis } S(n)$ | The sealed, provenance-bearing seed derivation and regime trace ($19L57G1@\text{sealed-derivation-v1}$). | Immutable derivation custody; not to be redefined as naming statistics. |
| **Minimal Symbol System** | $\text{MSS-}N$ | The internal operational stratum ($N \in \{0, \dots, 100\}$) defining evaluation depth, audit ladders, and structural stages. | Operational engine and evaluator hierarchy. |
| **Symbol Game Levels** | $\text{SG-}N$ | The progressive educational curriculum and evaluation board game levels within the Proposal Fidelity Protocol (PFP). | Curricular game levels and evaluation specifications. |
| **Naming Pressure** | $NP(n)$ | The discrete generator accounting statistic measuring the cardinality increment of new generators required to resolve an admitted family of context witnesses $W_n$. | Discrete metric: $NP(n+1) = NP(n) + \Delta(W_n)$. Never named $S(n)$. |

### 1.1 The Naming Pressure Recurrence

In legacy documentation, naming pressure was conflated with Genesis by writing $S(n+1) = S(n) + \Delta(W_n)$.  
This notation is permanently deprecated. Naming pressure is denoted strictly by $NP(n)$:

$$\boxed{NP(n+1) = NP(n) + \Delta(W_n)}$$

where $\Delta(W_n)$ is the joint constructor increment: the minimal cardinality of an admitted generator set $\mathsf{G}$ resolving all witnesses in $W_n$.

---

## 2. Epistemic Claim Stratification Grades

Every statement and theorem across the Symbol Game mathematical estate belongs to one of seven distinct epistemic grades. No document may present a speculative analogy or an operational policy as an established mathematical theorem.

```text
1. Definition:
   Explicit, unambiguous introduction of terms, carriers, complexes, or operators.

2. Prose Theorem:
   A mathematically rigorous statement with a complete, verifiable deduction in text,
   bounded by explicit declared hypotheses.

3. Lean Theorem:
   A formal theorem mechanized and type-checked in the Lean 4 proof assistant kernel
   with zero unadmitted axioms or `sorry` tokens.

4. Finite Computation:
   An exact, reproducible numerical or symbolic calculation over finite combinatorial
   structures (e.g. rational linear programs, matrix traces, Cayley-Menger determinants).

5. Runtime Policy:
   A host operational constraint or execution convention (e.g. step budgets, cycle
   interruption via GODEL_BREAK) enforced to ensure termination or safety.

6. Application:
   A downstream mapping of mathematical cochain structures to external domains
   (e.g. database view maintenance, discrete simplicial spacetime models).

7. Conjecture / Research Program:
   An open mathematical question or exploratory analogy carrying strict epistemic
   quarantine (e.g. spectral shadows, functional reflection analogies).
```

Every subsequent chapter in this canonical spine declares its contents using machine-readable YAML frontmatter under `mathematical_status`.

---

## 3. The Declared Exact / Certified Scalar Law

The Symbol Game mathematical estate rejects unverified floating-point numbers as truth-bearing certificates:

> **The Declared Exact / Certified Scalar Law:**  
> Approximate or heuristic algorithms (including IEEE-754 floating-point numerical solvers, subgradient approximations, and deep learning heuristics) are permitted to explore candidate spaces and propose bases. However, **all final admission, certificate verification, and duality-gap closure must execute strictly over declared exact or certified scalar domains**:
> 1. The field of rational numbers $\mathbb{Q}$,
> 2. Certified algebraic number field extensions $\mathbb{Q}(\alpha)$,
> 3. Certified rational interval arithmetic $\operatorname{Interval}[\mathbb{Q}]$ with rigorous outer bounds.

### 3.1 Specialization to $\mathbb{Q}$
The canonical $\ell^1$ linear programming dual certificate implementations in Chapters 02–04 specialize to the rational field $K = \mathbb{Q}$. Floating-point residuals are untrusted proposals until checked by rational arithmetic.

---

## 4. Canonical Spine Dependency Map (10 Chapters)

The 10 chapters form a linear and stratified mathematical dependency tree:

```mermaid
graph TD
    C00["00: Scope, Provenance, & Notation"] --> C01["01: Difference, Cuts, & Rigidity"]
    C01 --> C02["02: Cochain Complexes, Repairs, & Quotients"]
    C02 --> C03["03: Obstruction Mass, Duality, & Exact LP"]
    C02 --> C04["04: Minimal Representatives & Hodge"]
    C03 --> C05["05: Contexts, Observers, & Detector Adequacy"]
    C05 --> C06["06: Extension, Retraction, & Lift Obligations"]
    C06 --> C07["07: Filtered Diagrams, Persistence, & Survivors"]
    C07 --> C08["08: Transfer Operators & Periodic Orbits"]
    C08 --> C09["09: Reversal, Spectral Shadows, & Quarantine"]

    classDef core fill:#e1f5fe,stroke:#0288d1,stroke-width:2px;
    classDef adv fill:#ede7f6,stroke:#512da8,stroke-width:2px;
    classDef expl fill:#fff3e0,stroke:#e65100,stroke-width:2px;

    class C00,C01,C02,C03 core;
    class C04,C05,C06,C07,C08 adv;
    class C09 expl;
```

### Chapter Overview
- **Chapter 00:** Scope, Provenance, and Notation (Foundations & Fences)
- **Chapter 01:** Difference, Cuts, and Rigidity (Relational Core, $D_2$, $S_2$, Lean 4 Proofs)
- **Chapter 02:** Cochain Complexes, Repairs, and Quotients (1-Skeleton, $C^0 \to C^1 \to C^2$, $Q^1$)
- **Chapter 03:** Obstruction Mass, Duality, and Exact LP ($\Phi_1, \Gamma_2$, Dual Witnesses, Certified Scalars)
- **Chapter 04:** Minimal Representatives, Hodge Decomposition, and the Difference Between Them ($\ell^1$ vs. Harmonic, $\Pi_1$, $C^1 = \operatorname{im} d_0 \oplus \mathcal{H}^1 \oplus \operatorname{im} d_1^*$)
- **Chapter 05:** Contexts, Observers, Contextual Distinguishability, and Detector Adequacy ($\mathcal{O}=(C, p, \sim, W, V, \tau)$, Non-Congruence)
- **Chapter 06:** Extension, Retraction, Partial Descent, and Lift Obligations ($\Lambda_n$, $U_n F_n = \mathrm{id}$, $\operatorname{descend}_n$, $NP(n)$)
- **Chapter 07:** Filtered Diagrams, Persistence, and Survivor Generating Functions ($H^1_\infty$, Free Commutative Monoid, Formal Generating Functions)
- **Chapter 08:** Transfer Operators, Primitive Periodic Orbits, and Dynamical Zeta ($B(2,1)$, Adjacency Matrix $A$, $\zeta_A(z) = (1-2z)^{-1}$)
- **Chapter 09:** Reversal, Dynamical Zeta, Arithmetic Shadows, and Epistemic Quarantine (Refuting $s \leftrightarrow 1-s$, Quarantine Ledger)

<!-- source: 01_math_difference_cuts_and_rigidity.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Chapter 01: Primitive Difference, Directed Cuts, and Rigidity'
kind: mathematical-reference
audience:
- researchers
- engineers
- coding-agents
status: active
maturity: canonical
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - formal_ground_void
    - primitive_difference_witness
    - directed_cut_d2
    - symmetric_link_s2
    - relational_width_two
  prose_theorems:
    - irreflexivity_forces_inequality
    - subsingleton_refuses_witness
    - directed_cut_rigidity
    - symmetric_link_automorphism
    - invariant_boolean_classifier_constant
  lean_theorems:
    - SymbolGame.irrefl_witness_ne
    - SymbolGame.no_witness_on_subsingleton
    - SymbolGame.oriented_rigid
    - SymbolGame.swap_is_S2_automorphism
    - SymbolGame.symmetric_no_equivariant_classifier
  finite_computations: []
  declared_policies: []
  applications: []
  open_conjectures: []
coefficient_domain: "Discrete Logic / Bool"
runtime_dependency: "Chapter 00 (Mathematical Scope, Provenance, and Notation)"
governance_dependency: "None"
---

# Chapter 01: Primitive Difference, Directed Cuts, and Rigidity

**Status:** Canonical Mathematics Specification (Spine Chapter 01)
**Authority:** None. Discrete logic, relational combinatorics, and verified Lean 4 theorems.
**Lean 4 Mechanization:** namespace `SymbolGame` in [`lean4/SnTower.lean`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/lean4/SnTower.lean) (library `MssnSnTower` in [`lean4/lakefile.lean`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/lean4/lakefile.lean)). Source-visible statements checked by reading on 2026-10-20 at `c419cc6beb`; no Lean build was run in that check.

---

## 1. Formal Ground vs. Primitive Difference

In formalizing the initial distinction, we maintain a strict boundary between the formal ground token and the witnessed relation:

```text
<>                  = Formal ground / empty boundary presentation (the inert initial boundary)

PrimitiveDifference = Witnessed irreflexive relation (an explicit distinction connecting distinct loci)
```

> **Pedagogical Analogy Note (`[Model]`):**
> Drawing a circle in the sand provides an intuitive geometric model of Spencer-Brown's primary distinction, illustrating how a closed curve separates interior from exterior. However, this geometric canvas does **not** prove that the formal ground token `<>` already contains two named, ordered endpoints. In the formal grammar, `<>` contains zero interior characters; naming distinct endpoints and assigning orientation are explicit structural operations that require relational construction.

---

## 2. Irreflexivity Forces Inequality

Let $\alpha$ be a type, and let $R: \alpha \to \alpha \to \operatorname{Prop}$ be a binary relation. We say that $R$ is **irreflexive** if no element is related to itself:
$$\forall x \in \alpha, \quad \neg (x \, R \, x)$$

### 2.1 The Fundamental Relational Theorem

Suppose an irreflexive relation is witnessed between two elements $a$ and $b$:
$$a \, R \, b$$

What can be deduced about $a$ and $b$?

$$\boxed{a \, R \, b \;\wedge\; \operatorname{Irrefl}(R) \implies a \neq b}$$

*Proof:* If $a = b$, substituting $a$ for $b$ in $a \, R \, b$ yields $a \, R \, a$, which directly contradicts the hypothesis $\neg (a \, R \, a)$. Therefore, $a \neq b$.

### 2.2 Subsingletone Carriers Refuse Witnesses

Suppose a carrier $\alpha$ has at most one element (a subsingleton: $\forall x, y \in \alpha, x = y$). Can an irreflexive relation ever be witnessed on $\alpha$?

If $a, b \in \alpha$ satisfy $a \, R \, b$, then subsingleton structure forces $a = b$, giving $a \, R \, a$, a contradiction.

$$\boxed{\text{A universe with only 1 element cannot host any witnessed irreflexive relation.}}$$

The minimal non-empty carrier capable of hosting a witnessed irreflexive distinction is therefore a set of size 2, such as the Booleans:
$$\mathbb{B} = \{\mathrm{false}, \mathrm{true}\}$$

---

## 3. Directed Cuts ($D_2$) vs. Symmetric Links ($S_2$)

On the minimal carrier $\mathbb{B} = \{\mathrm{false}, \mathrm{true}\}$, there are two elementary distinction relations:

### 3.1 The Directed Cut $D_2$
The directed cut is defined as the single oriented, irreflexive transition:
$$D_2(x, y) \iff (x = \mathrm{false} \;\wedge\; y = \mathrm{true})$$

Notice that $D_2(\mathrm{false}, \mathrm{true})$ holds, but $D_2(\mathrm{true}, \mathrm{false})$ is false. We write the directed cut as the pointed transition:
$$\mathrm{false} \longrightarrow \mathrm{true}$$
*(Orientation is denoted $a \to b$; the symbol $>$ is avoided unless an explicit order relation has been declared on the carrier).*

### 3.2 The Symmetric Link $S_2$
The symmetric link checks mutual distinction without orientation:
$$S_2(x, y) \iff (x \neq y)$$
Here, $S_2(\mathrm{false}, \mathrm{true}) = S_2(\mathrm{true}, \mathrm{false}) = \mathrm{true}$.

---

## 4. Rigidity and Permutation Symmetry

An automorphism of a relational structure $(\mathbb{B}, R)$ is a bijection $g: \mathbb{B} \to \mathbb{B}$ preserving and reflecting $R$:
$$\forall x, y \in \mathbb{B}, \quad R(x, y) \iff R(g(x), g(y))$$

### 4.1 Rigidity of $D_2$
Suppose $g: \mathbb{B} \to \mathbb{B}$ preserves and reflects $D_2$. Then:
$$D_2(g(\mathrm{false}), g(\mathrm{true})) \iff D_2(\mathrm{false}, \mathrm{true}) = \mathrm{true}$$
By definition of $D_2$, this forces $g(\mathrm{false}) = \mathrm{false}$ and $g(\mathrm{true}) = \mathrm{true}$. Thus, $g = \mathrm{id}_{\mathbb{B}}$.

$$\boxed{\operatorname{Aut}(D_2) = \{\mathrm{id}\}}$$

The directed cut $D_2$ is **rigid**: it eliminates all non-trivial permutation symmetry. Source and sink are structurally distinguishable.

### 4.2 Symmetries of $S_2$
For the symmetric link $S_2$, the Boolean negation map $\tau(x) = \neg x$ swaps $\mathrm{false}$ and $\mathrm{true}$ while preserving inequality:
$$x \neq y \iff \neg x \neq \neg y$$
Thus, $\tau \in \operatorname{Aut}(S_2)$, giving:
$$\operatorname{Aut}(S_2) \cong \mathbb{Z}_2$$

Consequently, any Boolean classifier $f: \mathbb{B} \to \mathbb{B}$ invariant under the swap $\tau$ ($f(\neg x) = f(x)$) must satisfy $f(\mathrm{false}) = f(\mathrm{true})$ and is therefore **constant**.

> **Invariance vs. Equivariance Invariant:**
> An **invariant** Boolean classifier cannot distinguish swapped inputs when the target carries the trivial action ($f(\tau x) = f(x)$). In contrast, an **equivariant** map satisfies $f(\tau x) = \tau f(x)$. If the target carrier $\mathbb{B}$ also carries the non-trivial swap action, non-constant equivariant maps exist (for example, the identity map $\mathrm{id}_{\mathbb{B}}$ satisfies $\neg x = \neg x$ and is equivariant, but is non-constant and non-invariant since $\mathrm{id}(\neg x) \ne \mathrm{id}(x)$). The structural obstruction is that a symmetric link cannot host a non-constant *invariant* distinction.

---

## 5. Formal Mechanization in Lean 4

All theorems of this chapter have Lean 4 statements without third-party dependencies. The block below is a lightly edited transcription. The source file [`lean4/SnTower.lean`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/lean4/SnTower.lean) differs in two details: the relation `r` is an explicit argument in `irrefl_witness_ne` and `no_witness_on_subsingleton`, and Theorem 1.4b is named `symmetric_no_equivariant_classifier` there (its statement is about classifiers *invariant* under the swap, as below). Cite the source names.

```lean
namespace SymbolGame

/-- Theorem 1.1 (`irrefl_witness_ne`): If `r` is irreflexive and `r a b` holds, then `a ≠ b`. -/
theorem irrefl_witness_ne {α : Type} {r : α → α → Prop} (hirr : ∀ x, ¬ r x x)
    {a b : α} (hab : r a b) : a ≠ b := by
  intro h
  subst h
  exact hirr a hab

/-- Theorem 1.2 (`no_witness_on_subsingleton`): A subsingleton carrier admits no
witnessed irreflexive relation. `Bool` is the minimal non-empty carrier. -/
theorem no_witness_on_subsingleton {α : Type} {r : α → α → Prop} (hirr : ∀ x, ¬ r x x)
    (hsub : ∀ x y : α, x = y) (a b : α) : ¬ r a b := by
  intro hab
  have h : a = b := hsub a b
  subst h
  exact hirr a hab

/-- The directed cut `D₂` on `Bool`: the oriented arc `false → true`. -/
def D2 (x y : Bool) : Prop := x = false ∧ y = true

/-- Theorem 1.3 (`oriented_rigid`): Every endomap preserving and reflecting `D₂`
is the identity. The directed cut breaks all permutation symmetry. -/
theorem oriented_rigid (g : Bool → Bool)
    (h : ∀ x y, D2 x y ↔ D2 (g x) (g y)) : ∀ x, g x = x := by
  have hft : D2 (g false) (g true) := (h false true).mp ⟨rfl, rfl⟩
  intro x
  cases x with
  | false => exact hft.1
  | true => exact hft.2

/-- The symmetric link `S₂` on `Bool`: the distinction `x ≠ y`. -/
def S2 (x y : Bool) : Prop := x ≠ y

/-- Theorem 1.4a (`swap_is_S2_automorphism`): Boolean negation is an automorphism of `S₂`. -/
theorem swap_is_S2_automorphism : ∀ x y, S2 x y ↔ S2 (!x) (!y) := by
  intro x y
  cases x <;> cases y <;> simp [S2]

/-- Theorem 1.4b (`symmetric_no_equivariant_classifier` in the source): Any Boolean function invariant
under the `S₂` transposition (trivial action on target) is constant. -/
theorem symmetric_no_equivariant_classifier (f : Bool → Bool)
    (hinv : ∀ x, f (!x) = f x) : f false = f true := by
  simpa using (hinv false).symm

end SymbolGame
```

---

## 6. Relational Arity and Width-Two Discipline

The designation **width two** refers to the **relational arity** of the binary relation constructor: every elementary distinction relation takes two arguments:
$$\langle a \, R \, b \rangle \quad \text{with } a \neq b$$

> **Discipline Invariant (Generators vs. Relations):**
> Binary relational arity does **not** force two new vertices to be created at every step of a graph complex. A binary relation can connect two already-admitted vertices (such as adding an edge or chord to an existing cycle) or attach a single new vertex to an existing node. The width-two property characterizes the arity of the predicate ($R \subseteq V \times V$). A sequence of disjoint generator pairs ($\{2n, 2n+1\}$) models only the specific free tower construction where each stage adjoins an independent minimal distinction.

---

## Appendix A: Embedding in Tarski Relation Algebras ($\mathcal{RA}$)

The primitive distinctions embed into Tarski's formal calculus of binary relations:
1. **Identity Element ($1'$):** The diagonal relation $\Delta = \{(x, x) : x \in \alpha\}$.
2. **Strict Diagonal Excision:** An irreflexive relation satisfies $R \land 1' = 0$ (empty intersection with the identity relation).
3. **Converse ($\breve{R}$):** Transposition $\breve{R}(x, y) \iff R(y, x)$.
4. **Relative Composition ($R ; S$):** $(R ; S)(x, z) \iff \exists y, R(x, y) \land S(y, z)$.
5. **Symmetrization:** The symmetric link decomposes into the join of a directed cut and its converse:
   $$S_2 = D_2 \lor \breve{D}_2$$

---

## Appendix B: Abstract Reduction Systems & Confluence

When directed transitions $a \to b$ represent computational rewrites, they form an Abstract Reduction System $(A, \to)$:
1. **Rewrite Step Determinism:** A redex position alone does not determine a rewrite outcome (for example, at position 0, rules $ab \to a$ and $ab \to b$ produce different terms from the same redex). Individual rewrite steps must be indexed by a complete step witness tuple:
   $$\sigma = (\mathtt{rule\_id}, \mathtt{position}, \mathtt{matching\_substitution}, \mathtt{ruleset\_version})$$
   If an operational evaluator chooses one legal step deterministically among competing redexes, declare and verify its selection policy (e.g., outermost-leftmost priority) separately from the underlying relational rewrite relation. Confluence remains a distinct global property.
2. **Well-Founded Termination:** Orientation $a \to b$ alone does not ensure termination if cycles exist. In our declared bounded-carrier setting, termination is established by a strictly decreasing natural ranking function $\mu: A \to (\mathbb{N}, <)$ such that $x \to y \implies \mu(y) < \mu(x)$. For arbitrary or infinitely-branching reduction systems, a more general well-founded poset $(W, \prec)$ is required. Step limits serve as host execution cutoffs, not as mathematical replacements for well-foundedness.
3. **Confluence via Newman's Lemma:** Under well-founded termination, local confluence implies global confluence. Divergent rewrite branches must have joinable peak completions.

<!-- source: 01_primitive_difference_and_oesos_laws.md -->

# 01. Primitive Difference & The Two-Rule OESOS Law

**AuthorityEffect:** `None`  
**Estate:** `education/documentation/004_oepfp/math/`  
**Parent Document:** [`oesos_layers_index.md`](oesos_layers_index.md)  
**Status:** Canonical Foundation  
**Research Terminal:** `FRONTIER_OBSTRUCTION`  

---

## 0. Scope, Vocabulary & Nonclaims

### 0.1 Classification Vocabulary

Every substantial object in this spine carries exactly one ontological classification:

| Classification | Meaning |
|---|---|
| `DERIVED` | Forced by earlier definitions and the two-rule law. |
| `DECLARED` | Supplied explicitly to make a problem executable; not forced by Primitive Difference. |
| `INTERFACE-SPECIFIC` | Required only by a named transport or consequence regime. |
| `OPEN` | Not fixed by the present axioms, evidence, or implementation. |

Every definition, theorem, or proposition carries an explicit claim label:

| Label | Meaning |
|---|---|
| `DEFINITION` | Fixes vocabulary or constructs a mathematical object. |
| `PROVED` | A proof is supplied at the stated scope. |
| `MECHANIZED` | A named, building formal artifact checks the exact statement. |
| `TESTED-FINITE` | A named finite executable test covers the stated cases. |
| `CONJECTURE` | A precise statement is proposed but not proved. |
| `OPEN` | Required proof, choice, or evidence is absent. |

### 0.2 Architectural Layer Boundary

The mathematical Symbol Game occupies layers L0 through L6. Downstream layers handle operational logging and product interfaces:

| Layer | Object | Classification | Part of Mathematical Core? |
|---|---|---|:---:|
| **L0** | Primitive Difference | `DECLARED` primitive | **Yes** |
| **L1** | Representation and current context | `DECLARED` | **Yes** |
| **L2** | Same-context transformations | `DECLARED` family governed by R1 | **Yes** |
| **L3** | Obstruction report | `DERIVED` from declared checks | **Yes** |
| **L4** | Structural exhaustion | `DERIVED` proposition; certificate `DECLARED` | **Yes** |
| **L5** | Context extension | `DECLARED` candidate governed by R2 | **Yes** |
| **L6** | Descent, forgetting, and invariants | `DECLARED`, required for comparisons | **Yes** |
| **L7** | DDC transition history | `DERIVED` audit need; schema `DECLARED` | Operational trace |
| **L8** | Packet kernel and transformations | `INTERFACE-SPECIFIC` transport | No (downstream) |
| **L9** | Task fibers (chat, code, research) | `INTERFACE-SPECIFIC` | No (downstream) |
| **L10** | Multi-agent coordination | `INTERFACE-SPECIFIC` | No (downstream) |
| **L11** | External validation and authority | `INTERFACE-SPECIFIC`; external | No (external) |

### 0.3 Binding Nonclaims

This spine explicitly rejects false authority and unsupported claims:
- A bare glyph has zero mathematical semantics without an explicit declaration.
- Primitive Difference does not possess two endpoints, an orientation, or a graph.
- Not every obstruction is numerical.
- Failure to discover a repair does **not** establish structural exhaustion.
- Structural exhaustion alone does **not** license or ensure an extension.
- A globally least extension, valid across all declared extension classes, is an open question, not an established fact.
- Hashes are not injective and do not authenticate a producer.
- Packet shape does not establish semantic truth.
- A verifier receipt or successful replay mints zero semantic authority.

---

## 1. Layer 0: Primitive Difference

### 1.1 Primitive Declaration

**Primitive Difference `[DEFINITION]` — `DECLARED`.** The genesis object is a nullary marked occurrence:

$$\vdash \diamond : \mathsf{PrimitiveDifference}$$

serialized on the wire as:
```text
<>
```

Its admitted gloss is invariant:
> *"A distinction or obstruction is marked and has not been silently collapsed."*

The gloss is part of the primitive declaration. It is not an unprompted theorem about the two characters used to serialize it.

### 1.2 Non-Entailments & Graph Non-Determination

Primitive Difference does not entail:
- Named relata or endpoints;
- Ordered direction or orientation;
- Reflexive, symmetric, or transitive equality;
- A vertex set, edge relation, graph, path, or cell complex;
- A metric, carrier, field, observer, or tolerance;
- Time, probability, causality, authority, or agency.

**Theorem SG-L0 (Graph Non-Determination) `[PROVED]`.**  
*Primitive Difference does not determine graph structure.*

**Proof:**  
Take one base model containing only the marked occurrence $\diamond$. Expand that same reduct in two ways over the finite vertex carrier $\mathbb{B} = \{\text{false}, \text{true}\}$:
1. Expansion $\mathcal{M}_1$: has the empty edge relation $E_1 = \varnothing$.
2. Expansion $\mathcal{M}_2$: has exactly one self-loop $E_2 = \{(\text{true}, \text{true})\}$.

Both reducts agree on every fact at Layer L0 (the presence of the marked occurrence), yet their graph expansions disagree ($\mathcal{M}_1 \not\cong \mathcal{M}_2$). Therefore, L0 does not determine graph structure. $\blacksquare$

*This model-theoretic independence result demonstrates that constructing a graph requires an explicit declaration, not an assumption from genesis.*

---

## 2. The Two-Rule OESOS Governing Law

### 2.1 Governing Axioms

**OESOS `[DEFINITION]` — `DECLARED` governing law.** For the current admitted context $C$:
1. **Rule 1 (R1 - Same-Context Repair):** Resolve the current obstruction using only declared transformations inside the present context.
2. **Rule 2 (R2 - Context Extension):** If and only if the present structure has been genuinely proven exhausted, consider the least admissible structure required to continue.

*The term "least" is strictly relative to a declared extension class and preorder. A globally unique least extension is `OPEN`.*

```mermaid
graph TD
    Start["Active Obstruction &Core;"] --> R1{"R1: Resolving Path in<br/>Reach_C(x)?"}
    R1 -- Yes --> Repair["&empty; Outcome: Repair(p, y)<br/>(Context C unchanged)"]
    R1 -- No --> Exhaust{"Exhaustion Certified?<br/>Exhausted_C(x)"}
    Exhaust -- No --> Unknown["&empty; Outcome: Unknown(r)<br/>(Search incomplete)"]
    Exhaust -- Yes --> R2{"R2: Conservative Lift Licensed?<br/>(Admissible e in &le;_E)"}
    R2 -- Yes --> Extend["&empty; Outcome: Extend(e, E, m)<br/>(Conservative context lift)"]
    R2 -- No --> Survivor["&empty; Outcome: Survivor(E)<br/>(Structural survivor recorded)"]
```

### 2.2 Exact Five-Branch Decision Form

For context $C$, state $x$, and accepted-state predicate $\mathsf{Accept}_C$, the evaluator emits exactly one of five typed outcomes:

$$\begin{array}{ll}
\mathsf{Repair}(p, y) & y \in \operatorname{Reach}_C(x), \; \mathsf{Accept}_C(y) \\
\mathsf{Unknown}(r) & \text{no repair is established and exhaustion is absent} \\
\mathsf{Survivor}(E) & E \text{ certifies structural exhaustion and no extension is selected} \\
\mathsf{Extend}(e, E, m) & E \text{ certifies exhaustion and } m \text{ justifies conservative extension } e \\
\mathsf{Refuse}(r) & \text{the request, context, operation, or evidence is malformed}
\end{array}$$

### 2.3 Priority and Trigger Theorems

**Theorem SG-L1 (R1 Priority) `[PROVED]`.**  
*Under the OESOS decision definition, if an admitted resolving same-context path exists, the evaluator is strictly forbidden from emitting $\mathsf{Extend}$.*

**Proof:**  
Let $y \in \operatorname{Reach}_C(x)$ satisfy $\mathsf{Accept}_C(y)$. By definition, structural exhaustion requires $\forall z \in \operatorname{Reach}_C(x), \; \neg\mathsf{Accept}_C(z)$. The witness $y$ contradicts exhaustion. Because an extension outcome $\mathsf{Extend}(e, E, m)$ requires a valid exhaustion certificate $E$, no such certificate can be constructed. Therefore, the outcome cannot be $\mathsf{Extend}$. $\blacksquare$

**Theorem (Trigger-Not-License) `[PROVED]`.**  
*The emergence of a non-empty obstruction $\Omega \neq \emptyset$ triggers a search for repair or extension evidence; it does not itself license an extension.*

**Proof:**  
An extension requires both certified structural exhaustion ($E$) and a valid justification witness ($m$). The existence of an obstruction establishes only that the current state is not accepted ($\neg\mathsf{Accept}_C(x)$). Because reachability may contain an accepted state $y \neq x$, an obstruction does not entail exhaustion, and therefore cannot license an extension. $\blacksquare$

**Theorem (Exhaustion-Not-Sufficiency) `[PROVED]`.**  
*Exhaustion is a necessary condition for R2, but not a sufficient one.*

**Proof:**  
If $E$ certifies exhaustion, but no candidate extension is admissible, candidate extensions are incomparable under the declared preorder, or an extension violates old-language conservativity, the decision form emits $\mathsf{Survivor}(E)$ or $\mathsf{Refuse}(r)$, not $\mathsf{Extend}$. Thus, exhaustion alone does not ensure an extension. $\blacksquare$

<!-- source: 02_executable_contexts_and_reachability.md -->

# 02. Executable Contexts & Reachability Closure

**AuthorityEffect:** `None`  
**Estate:** `education/documentation/004_oepfp/math/`  
**Parent Document:** [`oesos_layers_index.md`](oesos_layers_index.md)  
**Status:** Canonical Foundation  
**Layers Covered:** L1 (Representation & Context), L2 (Same-Context Transformations)  

---

## 1. Layer 1: Executable Context Definition

Primitive Difference ($\diamond$) becomes computationally operational only when bound to an explicit context.

### 1.1 Formal Context Tuple

**Executable Context `[DEFINITION]` — `DECLARED`.** A minimal finite context is a 4-tuple:

$$C = (X_C, Q_C, \operatorname{check}_C, \mathcal{R}_C)$$

where:
* **$X_C$** is a finite set or a finitely encoded state type.
* **$Q_C$** is a finite set of named obligations ($q \in Q_C$).
* **$\operatorname{check}_C(q, x)$** is a computable checker returning:
  $$\operatorname{check}_C : Q_C \times X_C \longrightarrow \{\mathsf{Pass}, \mathsf{Fail}(w), \mathsf{Unknown}(r)\}$$
  where $w$ is a concrete failure witness certificate.
* **$\mathcal{R}_C$** is the declared family of licensed, partial, same-context transformations:
  $$\mathcal{R}_C \subseteq X_C \rightharpoonup X_C$$

An interface may declare additional carrier types, evaluation metrics, or syntax rules; none is assumed globally.

### 1.2 Exact Generic Obstruction

**Obstruction Report `[DEFINITION]` — `DERIVED`.** The active obstruction $\Omega_C(x)$ of a state $x \in X_C$ is the exact map of failed obligations:

$$\Omega_C(x) = \{ (q, w) \mid q \in Q_C, \; \operatorname{check}_C(q, x) = \mathsf{Fail}(w) \}$$

* **Accepted State:** A state $x$ is accepted iff its obstruction is empty:
  $$\mathsf{Accept}_C(x) \iff \Omega_C(x) = \varnothing \quad \land \quad \forall q \in Q_C, \; \operatorname{check}_C(q, x) = \mathsf{Pass}$$
* **Non-Numerical Obstructions:** An obstruction report is by definition a set of obligation-witness pairs. Mapping $\Omega_C(x)$ to a scalar numerical mass (such as an $L_1$ norm $\Phi_1$) is an interface-specific observation projection, not a primitive property.

### 1.3 Context Depth vs. Syntax Length

**Context Depth `[DEFINITION]` — `DECLARED`.** The depth $d(C) \in \mathbb{N}$ of context $C$ counts the number of certified, conservative context extensions required to reach $C$ from the genesis ground state $C_0$:

$$d(C_0) = 0, \quad d(C_{n+1}) = d(C_n) + 1$$

* **Critical Invariant:** Context depth does **not** measure string length, token count, AST node count, or execution cycle count. Expanding an external prompt display leaves context depth strictly invariant ($\Delta P \centernot\implies \Delta d$).

---

## 2. Layer 2: Same-Context Reachability & Exhaustion

Rule 1 (R1) mandates that the engine search for a resolving state inside the present context before any extension can be considered.

```mermaid
graph LR
    x["Current State x"] --> r1["Move r_1 &in; R_C"]
    r1 --> x1["State x_1"]
    x1 --> r2["Move r_2 &in; R_C"]
    r2 --> x2["State x_2"]
    x2 --> Accept["Accepted State y<br/>&Core;_C(y) = &empty;"]
```

### 2.1 Reachability Closure

**Reachability Closure `[DEFINITION]` — `DERIVED`.** The reachability set $\operatorname{Reach}_C(x) \subseteq X_C$ is the reflexive, transitive closure of $x$ under the licensed transformation family $\mathcal{R}_C$:

$$\operatorname{Reach}_C(x) = \{ y \in X_C \mid x \xrightarrow{\mathcal{R}_C^*} y \}$$

where $x \xrightarrow{\mathcal{R}_C^*} y$ denotes a finite sequence of licensed steps:
$$x = x_0 \xrightarrow{r_1} x_1 \xrightarrow{r_2} \dots \xrightarrow{r_k} x_k = y, \quad r_i \in \mathcal{R}_C$$

**Admissible Step Theorem (ENC-0122) `[PROVED]`.**  
*A state transition $x \to y$ is valid within context $C$ if and only if there exists a licensed transformation $r \in \mathcal{R}_C$ such that $r(x) = y$.*

*Proof:* a valid one-step transition is defined as the application of a licensed move, so both directions hold by definition; the content of the statement is that no other source of transitions exists. Because each $r$ is partial, "$r(x) = y$" includes the requirement that $r$ is defined at $x$. *Example:* with $X_C = \{0, 1, 2\}$ and $\mathcal{R}_C = \{r\}$, $r(0) = 1$, $r(1) = 2$ and $r(2)$ undefined, the valid steps are $0 \to 1$ and $1 \to 2$; $\operatorname{Reach}_C(0) = \{0, 1, 2\}$ and $\operatorname{Reach}_C(2) = \{2\}$.

---

### 2.2 Structural Exhaustion Proposition

**Structural Exhaustion `[DEFINITION]` — `DERIVED`.** A state $x$ is structurally exhausted within context $C$ iff no accepted state exists within its reachability closure:

$$\operatorname{Exhausted}_C(x) \iff \forall y \in \operatorname{Reach}_C(x), \; \neg\mathsf{Accept}_C(y)$$

* **Exhaustion Certificate ($E$):** A formal certificate $E$ establishes the proposition $\operatorname{Exhausted}_C(x)$.
* **Finite Verification Methods for $E$:**
  1. **Finite Graph Enumeration:** In finite state spaces, an exhaustive breadth-first traversal verifying that every reachable state has $\Omega_C(y) \neq \varnothing$.
  2. **LP Duality Gap / Infeasibility Witness:** In continuous or rational relaxation spaces, Farkas' lemma or dual infeasibility certificates proving primal feasibility is empty.
  3. **Homological Obstruction:** A non-zero cocycle class $[\omega] \neq 0 \in H^1$ proving no 0-cochain can eliminate the coboundary defect.

**Theorem (Failure-Not-Exhaustion) `[PROVED]`.**  
*The inability of an algorithm, model, or heuristic search to find a repair does not entail structural exhaustion.*

$$\text{SearchTerminated}(\text{timeout}) \;\not\Longrightarrow\; \operatorname{Exhausted}_C(x)$$

*An uncompleted search emits $\mathsf{Unknown}(\text{budget\_exhausted})$, never $\mathsf{Survivor}(E)$ or $\mathsf{Extend}$.*

<!-- source: 02_math_cochain_complexes_repairs_and_quotients.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Chapter 02: Cochain Complexes, Repairs, and Quotients'
kind: mathematical-reference
audience:
- researchers
- engineers
- coding-agents
status: active
maturity: canonical
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - discrete_cochain_complex_over_field
    - coboundary_repair_operator_d0
    - coboundary_closure_operator_d1
    - exact_repair_subspace
    - quotient_repair_space
  prose_theorems:
    - coboundary_nilpotence
    - quotient_equivalence_characterization
  lean_theorems: []
  finite_computations: []
  declared_policies:
    - rational_field_specialization
  applications: []
  open_conjectures: []
coefficient_domain: "Declared Field K (Specializing to ℚ)"
runtime_dependency: "Chapter 01 (Primitive Difference, Directed Cuts, and Rigidity)"
governance_dependency: "None"
---

# Chapter 02: Cochain Complexes, Repairs, and Quotients

**Status:** Canonical Mathematics Specification (Spine Chapter 02)  
**Authority:** None. Linear algebra over declared fields and discrete algebraic topology.

## Listen, then watch

This block is a recording plan. It was not recorded on 2026-10-22. The picture in section 1 is the same triangle. AuthorityEffect: None.

**Plain opening.** Heights on three posts make slopes that add to zero when you walk back to the start. A measured loop that adds to something else is not a set of heights.

**Terms at first use.** A height is a number on a post. A slope on a directed step is the height at the end minus the height at the start. A loop is a walk that returns to its start. Later, the slope map is called d zero, and the space of all slopes that come from heights is called the exact repairs.

**One number before the general case.** Put heights 0, 3 and 1 on posts A, B and C. The slope from A to B is 3 minus 0, which is 3. From B to C it is 1 minus 3, which is minus 2. From C to A it is 0 minus 1, which is minus 1. The loop sum is 3, plus minus 2, plus minus 1, which is 0. The general fact, proved by cancellation in section 1, is that every height-made loop sums to 0.

**A check you can fail.** Suppose the measured slopes are 4, minus 2 and 8. Each number could be a slope of some pair of heights. Their sum is 10, not 0. If you accept them as one height assignment because each edge looks possible, the check fails.

**Spoken segment.** Duration: 40 seconds. One idea: these three heights close, and the measured loop of 10 does not.

> Heights zero, three and one. From the first post to the second, the slope is three. From the second to the third, one minus three is minus two. From the third back to the first, zero minus one is minus one. Three, minus two, minus one, is zero. Now hear a different loop: four, minus two, and eight. Four minus two is two, and two plus eight is ten. Ten is not zero, so those three measurements are not heights of one set of posts.

**Check with no screen.** Add three, minus two, and minus one. If you said one, you dropped a minus. The sum is zero.

**Video beats.**

| Time | On screen | Narration |
| --- | --- | --- |
| 0:00–0:12 | heights 0, 3, 1 | "Three posts. Heights zero, three and one." |
| 0:12–0:28 | slopes 3, −2, −1 | "The slopes are three, minus two, and minus one." |
| 0:28–0:38 | sum = 0 | "Three, minus two, minus one, is zero. Height-made loops close." |
| 0:38–0:50 | 4, −2, 8 → 10 | "Four, minus two, and eight add to ten. Ten is not zero. These are not heights." |

---

## 1. Altitudes and Slopes: Discrete Intuition

Imagine three observation posts located on discrete peaks: $A$, $B$, and $C$.

```text
       A
      / \
     /   \
    B --- C
```

- Each post has an assigned potential (a scalar value on the vertex): $\alpha_A, \alpha_B, \alpha_C \in K$.
- The directed edge from post $A$ to post $B$ has a slope (elevation difference):
  $$\Delta \alpha_{AB} = \alpha_B - \alpha_A$$

If we sum these differences along a closed cycle $A \to B \to C \to A$:
$$(\alpha_B - \alpha_A) + (\alpha_C - \alpha_B) + (\alpha_A - \alpha_C) = 0$$

The sum of gradient differences around any closed combinatorial loop is **identically zero**.

Now suppose a detector measures edge values $x \in K^E$ directly, recording differences that sum to $+10$ around the loop. No vertex potential assignment $\alpha \in K^V$ can ever reproduce this observation. The discrepancy cannot be absorbed by re-zeroing the nodes; it is a non-trivial circulation.

---

## 2. The Finite Cochain Complex over a Declared Field $K$

We formalize these configurations using finite cochain complexes over a declared field $K$:

$$C^0 \xrightarrow{\;d_0\;} C^1 \xrightarrow{\;d_1\;} C^2$$

where the composition satisfies fundamental topological nilpotence:
$$d_1 \circ d_0 = 0$$

> **Declared Field Specification:**  
> The scalar domain is a declared field $K$. For exact rational runtime execution and linear programming dual certificates, the system specializes to $K = \mathbb{Q}$. Other fields (such as $\mathbb{R}$ or finite fields $\mathbb{F}_p$) are permitted only when explicitly declared.

### 2.1 The Cochain Spaces

- **$C^0$ (0-cochains):** Functions $\alpha: V \to K$ assigning potential values to vertices (local gauge parameters). Dimension is $|V|$.
- **$C^1$ (1-cochains):** Functions $c: E \to K$ assigning values to oriented edges (observed differences, flows, or defects). Dimension is $|E|$.
- **$C^2$ (2-cochains):** Functions $\beta: F \to K$ assigning values to declared oriented 2-cells (faces). Dimension is $|F|$.

### 2.2 Cellular Topology Specification: 1-Skeletons vs. 2-Cells

A critical distinction must be maintained between a graph cycle and a filled 2-cell:

1. **Pure 1-Skeleton Complexes:**  
   In a pure graph (1-skeleton), $C^2 = 0$ and $d_1 = 0$ identically. The sum around a graph cycle evaluates cycle circulation in the chain space $\mathcal{Z}_1 = \ker(\partial_1)$.
2. **Declared 2-Cells:**  
   To evaluate a non-trivial 2-coboundary operator $d_1: C^1 \to C^2$, the complex must explicitly declare **filled 2-cells** (oriented triangular or polygonal faces). If an oriented triangular 2-cell $\sigma = [A, B, C]$ is declared with boundary $\partial_2 \sigma = (A \to B) + (B \to C) + (C \to A)$, then $C^2 = K^{\{\sigma\}}$ and:
   $$(d_1 c)(\sigma) = c(A \to B) + c(B \to C) + c(C \to A)$$
   Edges alone do not create a 2-cell unless the 2-cell is explicitly declared in the cell complex presentation.

### 2.3 Coboundary Operators

- **$d_0: C^0 \to C^1$ (Vertex Coboundary / Repair Map):** Computes edge differences from vertex potentials:
  $$(d_0 \alpha)(u \to v) = \alpha(v) - \alpha(u)$$
- **$d_1: C^1 \to C^2$ (Face Coboundary / Closure Map):** Computes face circulations by summing edge values around declared 2-cell boundaries.
- **Nilpotence ($d_1 \circ d_0 = 0$):**
  $$(d_1(d_0 \alpha))([u, v, w]) = (\alpha(v) - \alpha(u)) + (\alpha(w) - \alpha(v)) + (\alpha(u) - \alpha(w)) = 0$$

---

## 3. Exact Repairs and the Quotient Space

Suppose an edge discrepancy pattern $x \in C^1$ is observed. Can $x$ be eliminated by adjusting vertex potentials $\alpha \in C^0$?

### 3.1 The Space of Exact Repairs: $B^1$

The subspace of edge differences that can be produced by vertex re-assignments is the image of $d_0$:
$$B^1 = \operatorname{im}(d_0) \subseteq C^1$$

If $x \in B^1$, there exists $\alpha \in C^0$ such that $x = d_0 \alpha$. The cochain $x$ is called **exact** (gauge-equivalent to zero).

### 3.2 The Quotient Space Modulo Exact Repairs: $Q^1$

Factoring out all admitted exact repairs yields the quotient vector space:
$$Q^1 = C^1 / B^1 = C^1 / \operatorname{im}(d_0)$$

Two cochains $x, y \in C^1$ define the same quotient class $[x] = [y] \in Q^1$ if and only if they differ by an exact repair:
$$[x] = [y] \iff x - y \in \operatorname{im}(d_0) \iff \exists \alpha \in C^0 \text{ such that } x = y + d_0 \alpha$$

> **Discipline Invariant (Quotient Class vs. System Obstruction):**  
> A non-zero class $[x] \ne [0] \in Q^1$ is an equivalence class modulo the declared vertex repair operator $d_0$. Calling every non-zero quotient class an "irreducible system defect" is premature: whether $[x]$ represents an irreducible obstruction to system evolution depends on the complete declared repair grammar, including external contexts, higher cells, and candidate extension operators. Within this chapter, $Q^1$ is strictly the vector space of 1-cochains modulo exact 0-coboundaries.

---

## 4. Key Takeaways

1. **Exact Repairs ($B^1 = \operatorname{im} d_0$):** Differences that can be scrubbed away by choosing a different vertex potential assignment.
2. **Quotient Space ($Q^1 = C^1 / \operatorname{im} d_0$):** Cochain classes remaining after factoring out all admitted vertex adjustments.
3. **Topological Nilpotence ($d_1 \circ d_0 = 0$):** Applying an exact repair never introduces curvature on declared 2-cells.

<!-- source: 03_math_obstruction_mass_duality_and_exact_lp.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Chapter 03: Obstruction Mass, Duality, and Exact Linear Programming'
kind: mathematical-reference
audience:
- researchers
- optimization-engineers
- coding-agents
status: active
maturity: canonical
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - l1_quotient_obstruction_mass
    - closure_diagnostic_gamma2
    - stabilized_survivor_condition
    - dual_witness_certificate
    - declared_exact_certified_scalar_law
  prose_theorems:
    - weak_lp_duality_bound
    - three_condition_optimality_certification
  lean_theorems: []
  lean_statements_not_typechecked:
    - PaperER007.lp_max_form_weak_duality
  finite_computations:
    - three_cycle_dual_witness_example
  declared_policies:
    - exact_rational_certificate_verification
  applications: []
  open_conjectures: []
coefficient_domain: "Declared Exact Scalars (Specializing to ℚ)"
runtime_dependency: "Chapter 02 (Cochain Complexes, Repairs, and Quotients)"
governance_dependency: "None"
---

# Chapter 03: Obstruction Mass, Duality, and Exact Linear Programming

**Status:** Canonical Mathematics Specification (Spine Chapter 03)  
**Authority:** None. Convex polyhedral analysis, linear programming duality, and certified exact rational arithmetic.  
**Lean 4 Reference:** `PaperER007.lp_max_form_weak_duality` in [`lean4/LpWeakDuality.lean`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/lean4/LpWeakDuality.lean). Rechecked 2026-10-22 at `305b9690f9`: the file's own header still says it does not elaborate on the v4.34.0 package, which has no Mathlib, and that its declarations were not typechecked against the pinned Mathlib on v4.33.1. It is not a root of [`lean4/lakefile.lean`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/lean4/lakefile.lean). Treat it as a source-visible Lean statement, not a mechanized result. The same reading was recorded on 2026-10-20 at `c419cc6beb`.

## Listen, then watch

Read this block before the general formula. It was not recorded on 2026-10-22. AuthorityEffect: None. The same triangle is computed again, with the dual conditions named, in section 3.2.

**Plain opening.** On a triangle, three measured edge values of 1 cannot all be height differences. The smallest leftover, adding absolute values, is 3.

**Terms at first use.** A height list is a potential. "D zero" turns heights into edge differences. The residual is the measurement minus those differences. The ell-one norm adds absolute values. Phi, said "phi", is the smallest such norm. A dual witness is a list of edge weights that balances at every corner and stays within the weight limit. Its pairing with the measurements is a lower bound.

**One number before the general case.** Orient the triangle a to b, b to c, and c to a. Measure x as 1, 1, 1. Heights 0, 1 and 2 give differences 1, 1 and minus 2. The residual is 0, 0, 3. The norm is 3. Weights 1, 1, 1 balance, because each corner has one incoming 1 and one outgoing 1, and they pair with the measurements to 3. The lower bound meets the leftover, so phi is 3. The general statement, in section 3, replaces this one triangle by any finite complex and any positive rational edge weights.

**A check you can fail.** Weights 1, 0, 0 pair with the measurements to 1, which is positive. They do not balance: the first corner loses 1 and the second corner gains 1. If you treat the pairing 1 as a proof that phi is at least 1, the check fails. Balance is required.

**Spoken segment.** Duration: 40 seconds. One idea: the all-ones weights show that the leftover cannot be smaller than 3.

> Measure one, one and one around the triangle. Heights zero, one and two explain the first two edges and miss the third by three. The leftover norm is three. Weights one, one and one balance at every corner, and one plus one plus one is three. So three is the smallest leftover. A weight list that does not balance does not prove a lower bound, even when its pairing is positive.

**Check with no screen.** What is one plus one plus one on this triangle? If you said zero, you were thinking of height-made slopes, which do sum to zero. These measurements sum to three. The leftover is three.

**Video beats.**

| Time | On screen | Narration |
| --- | --- | --- |
| 0:00–0:10 | measure 1, 1, 1 | "Three edges, each measured one." |
| 0:10–0:22 | heights 0, 1, 2 | "Heights zero, one, two. Differences one, one, minus two." |
| 0:22–0:32 | leftover 0, 0, 3 | "The leftover is zero, zero, three. The absolute sum is three." |
| 0:32–0:45 | weights 1, 1, 1 | "Weights one, one, one balance. Their pairing is three. Three is optimal." |
| 0:45–0:55 | 1, 0, 0 fails | "Weights one, zero, zero do not balance. Their pairing is not a proof." |

---

## 1. Measuring Obstruction: The $\ell^1$ Quotient Mass $\Phi_n$

In Chapter 02, an edge cochain $x \in C^1_n$ was evaluated modulo the subspace of exact repairs $B^1_n = \operatorname{im}(d_{0,n})$.  
To quantify the severity of an un-repaired cochain, we measure its minimal weighted distance to the exact repair subspace:

$$\Phi_n([x]) = \inf_{\alpha \in C^0_n} \|x - d_{0,n}\alpha\|_{1, \omega_n} = \inf_{\alpha \in C^0_n} \sum_{e \in E_n} \omega_e |x(e) - (d_{0,n}\alpha)(e)|$$

where $\omega_n \in \mathbb{Q}_{>0}^{E_n}$ is an explicit, positive rational edge-weight vector. The weighted $\ell^1$-norm is selected because discrete edge differences and traversal costs accumulate additively across cells.

### 1.1 Interpretation of $\Phi_n$
- **$\Phi_n([x]) = 0$:** The cochain is exact ($x \in \operatorname{im}(d_{0,n})$). A vertex potential assignment exists that completely eliminates the observed differences.
- **$\Phi_n([x]) > 0$:** The cochain carries an unavoidable, positive obstruction mass that cannot be absorbed by any vertex gauge adjustment.

---

## 2. The Closure Diagnostic $\Gamma_2$ and Stabilized Survivors

A cochain may also possess a boundary on higher cells. When declared 2-cells are present with coboundary operator $d_{1,n}: C^1_n \to C^2_n$, we define the **closure diagnostic**:

$$\Gamma_2(h) = \|d_{1,n} h\|$$

- **$\Gamma_2(h) = 0$:** The cochain $h$ is a **cocycle** ($h \in \ker(d_{1,n})$). Its boundary closes upon itself without leaking into 2-cells.
- **$\Gamma_2(h) > 0$:** The defect has a non-vanishing boundary on declared faces.

### 2.1 The Stabilized Survivor

Combining $\Phi_n$ and $\Gamma_2$ identifies non-trivial elements of discrete cohomology:

$$\boxed{\text{A quotient class } [h] \in Q^1_n \text{ is a \textbf{Stabilized Survivor} if: } \Phi_n([h]) > 0 \quad \text{and} \quad \Gamma_2(h) = 0}$$

A stabilized survivor represents an element of non-trivial 1-cohomology:
$$H^1_n = \ker(d_{1,n}) / \operatorname{im}(d_{0,n})$$
It cannot be repaired locally by 0-cochains ($\Phi_n > 0$) and does not leak into declared 2-cells ($\Gamma_2 = 0$).

---

## 3. Dual Certificates of Non-Erasure

How does a computational engine prove to an independent verifier that $\Phi_n([x]) > 0$ without forcing the verifier to re-run an optimization search?

An algorithm failing to find a repair $\alpha$ does **not** prove that no repair exists; it may have timed out or failed numerically. Instead, mathematical proof of non-erasure is provided by **exact dual certificates**.

### 3.1 Linear Programming Duality Formulation

The primal minimization problem:
$$\Phi_n([x]) = \inf_{\alpha \in C^0_n} \|x - d_{0,n}\alpha\|_{1,\omega_n}$$
has the exact dual formulation over the linear dual space $(C^1_n)^*$:

$$\Phi_n([x]) = \max_{\substack{y \in (C^1_n)^* \\ |y_e| \le \omega_e \; \forall e \in E_n \\ d_{0,n}^* y = 0}} \langle y, x \rangle$$

where $d_{0,n}^*: (C^1_n)^* \to (C^0_n)^*$ is the adjoint divergence operator, enforcing circulation flow conservation at every vertex:
$$(d_{0,n}^* y)(v) = \sum_{u: (u, v) \in E_n} y_{(u, v)} - \sum_{w: (v, w) \in E_n} y_{(v, w)} = 0 \quad \forall v \in V_n$$

### 3.2 Dual Witness Verification

A vector $y^* \in (C^1_n)^*$ is a **certified dual witness** of non-erasure for $x$ if it satisfies three finite linear conditions:
1. **Divergence Conservation:** $d_{0,n}^* y^* = 0$ (orthogonal to all vertex coboundaries),
2. **Coordinatewise Capacity Feasibility:** $|y_e^*| \le \omega_e$ for all $e \in E_n$,
3. **Strictly Positive Pairing:** $\langle y^*, x \rangle = \sum_{e \in E_n} y_e^* x_e = \gamma > 0$.

By weak linear programming duality, checking these three conditions verifies:
$$\Phi_n([x]) \ge \langle y^*, x \rangle = \gamma > 0$$
The verifier needs only to perform finite matrix-vector multiplications to verify the certificate.

**Why the inequality holds (one line).** For any $\alpha$, $\langle y^*, x \rangle = \langle y^*, x - d_{0,n}\alpha \rangle + \langle d_{0,n}^* y^*, \alpha \rangle = \langle y^*, x - d_{0,n}\alpha \rangle \le \sum_e |y^*_e|\,|x_e - (d_{0,n}\alpha)_e| \le \sum_e \omega_e |x_e - (d_{0,n}\alpha)_e|$. Take the minimum over $\alpha$.

**Worked example (2026-10-20).** Take the oriented 3-cycle $a \to b \to c \to a$ with unit weights and $x = (1, 1, 1)$.

1. Divergence: on a cycle, $d_0^* y = 0$ forces $y_1 = y_2 = y_3$, so try $y^* = (1, 1, 1)$. Each vertex has one incoming and one outgoing edge with value 1, so the divergence is $1 - 1 = 0$ at every vertex.
2. Capacity: $|y^*_e| = 1 \le 1 = \omega_e$.
3. Pairing: $\langle y^*, x \rangle = 1 + 1 + 1 = 3 > 0$.

So $\Phi([x]) \ge 3$. The potential $\alpha = (0, 1, 2)$ on $(a, b, c)$ gives $d_0\alpha = (1, 1, -2)$ and residual $x - d_0\alpha = (0, 0, 3)$ with norm 3, so the lower bound is attained and $\Phi([x]) = 3$. A four-edge version with a declared face is worked in [the C4 supplement](10_finite_qm_certificate_scope.md).

---

## 4. The Declared Exact / Certified Scalar Law

The epistemic boundary between candidate exploration and verified admission is governed by scalar discipline:

> **Declared Exact / Certified Scalar Law:**  
> Heuristic or approximate numerical algorithms (e.g. IEEE-754 floating-point simplex, interior point methods, subgradient heuristics) are permitted to propose candidate vectors $x^*$ and dual witnesses $y^*$. However, **all certificate admissions must be verified strictly over declared exact or certified scalar systems**:
> 1. Exact rational arithmetic over $\mathbb{Q}$,
> 2. Certified algebraic number extensions $\mathbb{Q}(\alpha)$,
> 3. Certified rational interval arithmetic $\operatorname{Interval}[\mathbb{Q}]$.
>
> *Specialization:* The present $\ell^1$ linear programming certificate implementation specializes strictly to the rational field $\mathbb{Q}$.

### 4.1 Hazards of Floating-Point Tolerances
1. **False Zero Laundering:** Machine precision roundoff can map non-zero coboundary discrepancies $\|d_0 \alpha - x\| > 0$ to $0.0$, falsely certifying invalid repairs.
2. **Subgradient Stalling:** Floating-point tolerances can cycle indefinitely or prematurely terminate on polyhedral corners without reaching a valid extremal vertex.

---

## 5. The Three-Condition Optimality Requirement

A central lesson of linear optimization certification is:

$$\boxed{\text{Objective equality is insufficient without primal and dual feasibility independently verified.}}$$

A candidate pair $(x^*, y^*)$ certifies exact optimality for an LP problem ($\min c^T x$ subject to $A x \ge b, x \ge 0$) in $\mathbb{Q}$ **if and only if all three of the following conditions are independently checked in exact arithmetic**:

1. **Primal Feasibility:** $A x^* \ge b$ and $x^* \ge 0$ in $\mathbb{Q}$,
2. **Dual Feasibility:** $A^T y^* \le c$ and $y^* \ge 0$ in $\mathbb{Q}$,
3. **Zero Duality Gap:** $c^T x^* - b^T y^* = 0$ in $\mathbb{Q}$.

> **Critical Logical Requirement:**  
> Zero duality gap certifies optimality *only after* both primal and dual feasibility conditions have been checked. Two infeasible vectors can accidentally satisfy $c^T x = b^T y$ without either being an optimizer or even lying inside the feasible polyhedron.

---

## 6. Formal Mechanization in Lean 4

Weak duality for maximum-form linear programming is stated over arbitrary linearly ordered fields in [`lean4/LpWeakDuality.lean`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/lean4/LpWeakDuality.lean). That file has not been typechecked (its own header, read 2026-10-20), so the entries below describe a Lean statement, not a checked proof:

- **Mechanized Theorem:** `PaperER007.lp_max_form_weak_duality`
- **Hypotheses:** Over any linearly ordered field $K$ (including $\mathbb{Q}$):
  - Primal feasibility: $A *_{\mathsf{v}} x \le b$ and $0 \le x$
  - Dual feasibility: $c \le A^T *_{\mathsf{v}} y$ and $0 \le y$
- **Conclusion:** $c \cdot x \le b \cdot y$
- **Explicit Scope Fence:** As declared in `LpWeakDuality.lean`, this theorem states weak duality for the maximum-form LP convention by finite algebraic rearrangement. Strong duality (the existence of an optimizer achieving equality) and the norm-pairing $\ell^1 / \ell^\infty$ duality for cochains are distinct mathematical claims requiring explicit hypotheses.

<!-- source: 03_quotient_obstruction_and_homology.md -->

# 03. Quotient Obstruction Calculus & Homological Algebra

**AuthorityEffect:** `None`  
**Estate:** `education/documentation/004_oepfp/math/`  
**Parent Document:** [`oesos_layers_index.md`](oesos_layers_index.md)  
**Status:** Canonical Foundation  
**Layers Covered:** L3 (Obstruction Reporting), L4 (Quotient & Structural Exhaustion)  

---

## 1. The Discrete Cochain Complex

When an executable context declares a discrete cell carrier (vertices, edges, faces) or a linear representation over a field $\mathbb{K}$ (typically $\mathbb{Q} = \text{Rational64}$), the obstruction calculus is realized as a finite cochain complex:

$$C^0 \xrightarrow{\;d_0\;} C^1 \xrightarrow{\;d_1\;} C^2$$

```mermaid
graph LR
    C0["C^0<br/>(0-cochains / node states)"] -- "d_0 (coboundary)" --> C1["C^1<br/>(1-cochains / edge discrepancies)"]
    C1 -- "d_1 (curl / boundary)" --> C2["C^2<br/>(2-cochains / face defects)"]
    
    subgraph "Fundamental Nilpotence"
        N["d_1 &comp; d_0 = 0"]
    end
```

### 1.1 Cochain Spaces & Operators

* **$C^0$ (0-Cochains):** The space of local node assignments or state parameters $\alpha \in C^0$.
* **$C^1$ (1-Cochains):** The space of edge discrepancies, transition flows, or active candidate differences $\omega \in C^1$.
* **$C^2$ (2-Cochains):** The space of face defects, boundary mismatches, or non-integrable curvature.
* **$d_0 : C^0 \to C^1$:** The discrete coboundary operator mapping node assignments to licensed edge differences. Transitions in $\operatorname{im}(d_0)$ represent **licensed internal repairs**.
* **$d_1 : C^1 \to C^2$:** The discrete curl or boundary operator measuring failure of integrability.

### 1.2 The Nilpotence Invariant

**Cochain Identity `[PROVED]`.** For all licensed discrete carriers, the coboundary operators satisfy exact nilpotence:

$$d_1 \circ d_0 = 0$$

Every licensed repair move generates a closed discrepancy:
$$\forall \alpha \in C^0, \quad d_1(d_0 \alpha) = 0$$

---

## 2. Quotient Spaces & Cohomological Invariants

### 2.1 The Quotient Class $Q^1$ (Cokernel)

**Quotient Space $Q^1$ `[DEFINITION]` — `DERIVED`.** The quotient space of discrepancies modulo licensed repairs is the cokernel of $d_0$:

$$Q^1 = \operatorname{coker}(d_0) = C^1 / \operatorname{im}(d_0)$$

For an active discrepancy $\omega \in C^1$, its quotient class is:
$$[\omega]_{Q^1} = \{ \omega + d_0 \alpha \mid \alpha \in C^0 \}$$

* **Exact Repair ($[\omega] = 0$):** If $[\omega]_{Q^1} = 0$, there exists an exact primal witness $\alpha \in C^0$ such that $\omega = d_0 \alpha$. The obstruction is eliminated within the current context via R1 ($\mathsf{Repair}$).
* **Active Quotient Obstruction ($[\omega] \neq 0$):** If $[\omega]_{Q^1} \neq 0$, no repair in the declared family $\operatorname{im}(d_0)$ can eliminate the discrepancy. Other declared same-context moves are a separate question (see Section 3.2 of [`02_math_cochain_complexes_repairs_and_quotients.md`](02_math_cochain_complexes_repairs_and_quotients.md)).

---

### 2.2 The Closed Survivor Sector $H^1$ (Cohomology)

**First Cohomology Group $H^1$ `[DEFINITION]` — `DERIVED`.** The space of closed discrepancies modulo exact repairs is:

$$H^1 = \frac{\ker(d_1)}{\operatorname{im}(d_0)}$$

* **Closed Discrepancy ($\ker(d_1)$):** $\omega \in C^1$ satisfies $d_1 \omega = 0$.
* **Survivor Sector:** If $d_1 \omega = 0$ but $[\omega] \neq 0 \in H^1$, the obstruction represents a genuine topological or structural hole that cannot be closed without enlarging the carrier (R2 candidate).

---

### 2.3 Obstruction Mass ($\Phi_1$) and Closure Defect ($\Gamma_2$)

To evaluate finite convergence without floating-point drift, two exact $L_1$ norms are evaluated over $\mathbb{Q}$:

$$\Phi_1(\omega) = \min_{\alpha \in C^0} \|\omega - d_0 \alpha\|_1$$

$$\Gamma_2(\omega) = \|d_1 \omega\|_1$$

The exact joint zero condition is:
$$\boxed{\Phi_1 = 0 \quad \land \quad \Gamma_2 = 0 \iff \text{Exact Operational Resolution}}$$

*Note (2026-10-20):* the second conjunct follows from the first. If $\Phi_1(\omega) = 0$ then $\omega = d_0\alpha$ for some $\alpha$ (the minimum is attained in finite dimension), so $\Gamma_2(\omega) = \|d_1 d_0 \alpha\|_1 = 0$. The two diagnostics therefore give three classes, matching the GTLA diagnostic axis: $\Phi_1 = 0$ (exact repair); $\Phi_1 > 0, \Gamma_2 = 0$ (closed residual); $\Gamma_2 > 0$ (open obstruction, which forces $\Phi_1 > 0$).

---

## 3. Linear Programming Duality & Dual Witness Certificates

Evaluating $\Phi_1(\omega)$ over discrete rational carriers is formulated as an exact Linear Program (LP).

### 3.1 Primal and Dual Formulations

* **Primal LP ($L_1$ Minimization):**
  $$\min_{\alpha, u} \sum_e u_e \quad \text{s.t.} \quad -u \le \omega - d_0 \alpha \le u, \quad u \ge 0$$
* **Dual LP:**
  $$\max_{y} \omega^T y \quad \text{s.t.} \quad d_0^T y = 0, \quad \|y\|_\infty \le 1$$

### 3.2 LP Optimality Soundness Theorem (ENC-0114)

**Theorem (ENC-0114: LP Optimality Soundness) `[PROVED]`.**  
*Let $\mathcal{P} = \{\omega - d_0\alpha : \alpha \in C^0\}$ be the set of residuals (the coset $\omega + \operatorname{im} d_0$). Let $x^*$ be a primal candidate vector and $y^*$ be a dual vector over $\mathbb{Q}$. If:*
1. *Primal feasibility holds: $x^* \in \mathcal{P}$;*
2. *Dual feasibility holds: $d_0^T y^* = 0$ and $\|y^*\|_\infty \le 1$;*
3. *Zero duality gap holds: $\omega^T y^* = \|x^*\|_1$;*

*then $x^*$ is certified to achieve the exact global minimum $L_1$ residual, and $y^*$ is a certified dual witness of structural optimality.*

**Proof:**  
By weak duality for linear programming, for any primal feasible $x$ and dual feasible $y$:
$$\omega^T y \le \|x\|_1$$
(Write $x = \omega - d_0\alpha$. Then $\omega^T y = x^T y + \alpha^T d_0^T y = x^T y \le \|x\|_1 \|y\|_\infty \le \|x\|_1$.)
If equality holds for a specific pair $(x^*, y^*)$, then:
$$\|x^*\|_1 = \omega^T y^* \le \|x\|_1 \quad (\forall \text{ primal feasible } x)$$
Therefore, $x^*$ achieves the minimal $L_1$ norm. $\blacksquare$

---

## 4. The Čech Contextual Obstruction Gate

In distributed or multi-agent settings, local patches $U_i$ carry local evaluations $\alpha_i \in C^0(U_i)$.

* **Overlaps ($U_{ij} = U_i \cap U_j$):** The discrepancy on overlap $U_{ij}$ is supplied data $h_{ij}$, for example a measured offset between the coordinates of patches $i$ and $j$, with $h_{ji} = -h_{ij}$ and, on triple overlaps, $h_{ij} + h_{jk} + h_{ki} = 0$ (the cocycle condition).
* **Čech Gate (`GTFOC-CHECK-01`):** The Čech gate verifies whether the collection of local discrepancies $\{h_{ij}\}$ defines an exact 1-coboundary, that is, whether there are patch corrections $\beta_i$ with
  $$h_{ij} = (\delta \beta)_{ij} = \beta_j - \beta_i \quad \text{on } U_{ij}$$
* If the Čech cohomology class $[\{h_{ij}\}] \in \check{H}^1$ is non-zero, the local patches cannot be glued into a single global state without context extension.

*Correction (2026-10-20):* an earlier version defined $h_{ij} = \alpha_i - \alpha_j$ from the patch values themselves. Data of that form are a Čech coboundary by construction (take $\beta_i = -\alpha_i$), so the gate would pass on every input. The test is informative only when the overlap data are given independently of a global choice of patch values. *Worked example:* three patches arranged in a cycle with offsets $h_{12} = 1$, $h_{23} = 1$, $h_{31} = 1$ and no triple overlap. Any coboundary satisfies $(\beta_2 - \beta_1) + (\beta_3 - \beta_2) + (\beta_1 - \beta_3) = 0$, but the offsets sum to 3, so no $\beta$ exists and the class is non-zero. Changing $h_{31}$ to $-2$ makes the sum 0, and $\beta = (0, 1, 2)$ solves it.

<!-- source: 04_conservative_context_extension_and_descent.md -->

# 04. Conservative Context Extension & Descent Calculus

**AuthorityEffect:** `None`  
**Estate:** `education/documentation/004_oepfp/math/`  
**Parent Document:** [`oesos_layers_index.md`](oesos_layers_index.md)  
**Status:** Canonical Foundation  
**Layers Covered:** L5 (Context Extension), L6 (Descent, Forgetting & Invariants)  

---

## 1. Layer 5: Context Extension Calculus (CEC)

When a state $x \in X_C$ is certified structurally exhausted ($\operatorname{Exhausted}_C(x)$ by certificate $E$), Rule 2 (R2) permits evaluating candidate context extensions.

```mermaid
graph TD
    subgraph "Context C (Depth n)"
        X_C["State Space X_C"]
        Obs["Obstruction &Core;_C &ne; &empty;<br/>(Exhaustion Certified E)"]
    end

    subgraph "Context C' (Depth n+1)"
        X_Cp["Enlarged Space X_C'"]
        Resolved["Obstruction Discharged<br/>&Core;_C'(x') = &empty;"]
    end

    X_C -- "Embedding &iota; (conservative lift)" --> X_Cp
    X_Cp -- "Forgetful Projection &pi; (descent)" --> X_C

    subgraph "Invariants Preserved"
        Skel["Skeleton Invariant skel_n"]
        Cert["Old Certificates Valid"]
    end
```

### 1.1 Context-Extension Candidate

**Context-Extension Candidate `[DEFINITION]` — `DECLARED`.** A candidate context extension is a 6-tuple:

$$e = (C, C', \iota, \pi, \Delta_C, \mathcal{W})$$

where:
* **$C = (X_C, Q_C, \operatorname{check}_C, \mathcal{R}_C)$** is the exhausted parent context of depth $n$.
* **$C' = (X_{C'}, Q_{C'}, \operatorname{check}_{C'}, \mathcal{R}_{C'})$** is the candidate enlarged context of depth $n+1$.
* **$\iota : C \hookrightarrow C'$** is an injective embedding map mapping old states into the enlarged space:
  $$\iota : X_C \longrightarrow X_{C'}$$
* **$\pi : C' \to C$** is a partial forgetful projection or descent map:
  $$\pi : X_{C'} \rightharpoonup X_C$$
* **$\Delta_C$** is the explicit delta of net-new structure (new tokens, obligations, or transformations).
* **$\mathcal{W}$** is the structural justification witness demonstrating how $C'$ resolves the obstruction that exhausted $C$.

---

## 2. Conservativity & Old-Certificate Preservation

An extension cannot be an arbitrary rewrite. It must be **conservative** over the parent language.

### 2.1 The Conservative Extension Predicate

**Conservative Extension `[DEFINITION]` — `DECLARED`.** An extension candidate $e$ is conservative over context $C$ iff for every sentence or predicate $\phi$ expressible in the language $\mathcal{L}(C)$ of the parent context:

$$C' \models \iota(\phi) \iff C \models \phi$$

* **Non-Interference:** The enlarged context $C'$ neither derives new theorems about old objects nor invalidates existing proofs.
* **Old-Language Faithfulness:** If two old states are distinct in $C$, their embedded images remain distinct in $C'$:
  $$\forall x, y \in X_C, \quad x \neq y \iff \iota(x) \neq \iota(y)$$

### 2.2 Skeleton Invariant Preservation (proposed requirement)

**Requirement (Skeleton Invariant) `[OPEN]`.**  
*Let $\operatorname{skel}_n(C)$ denote the core relational signature of context $C$. An admitted conservative context extension $C \to C'$ should preserve the skeleton invariant:*

$$\pi(\operatorname{skel}_{n+1}(\iota(x))) = \operatorname{skel}_n(x) \quad (\forall x \in X_C)$$

*Upward extension should not mutate the structural backbone of existing levels.*

> **Status correction (2026-10-20):** an earlier version labelled this `[PROVED]` and attributed it to ENC-0129. Neither holds. No proof is given here, $\operatorname{skel}_n$ is not defined precisely enough to prove it, and the encyclopedia card [`ENC-0129`](../encyclopedia/entries/entries.md#enc-0129) states a different result: a total, non-panicking, value-preserving constructor that performs non-trivial validation with observable rejection must expose a rejection channel $T + E$ in its return type. One sufficient condition for the displayed equation is easy to state: if $\operatorname{skel}_{n+1} \circ \iota = \iota \circ \operatorname{skel}_n$ on $X_C$ and $\pi \circ \iota = \operatorname{id}_{X_C}$ (exact descent, Section 3.1), then $\pi(\operatorname{skel}_{n+1}(\iota(x))) = \pi(\iota(\operatorname{skel}_n(x))) = \operatorname{skel}_n(x)$. Checking the first condition is the open part.

---

## 3. Layer 6: Forgetful Descent & Loss Ledgers

When an operation in $C'$ projects back down to $C$ via the forgetful map $\pi$, the descent may be either **exact** or **lossy**.

### 3.1 Exact vs. Lossy Descent

```text
               Exact Descent:             π(ι(x)) = x
               Lossy Descent:             π(y) = x  with LossLedger L
```

* **Exact Descent:** The composition $\pi \circ \iota = \operatorname{id}_{X_C}$ is the exact identity on $X_C$.
* **Admitted Lossy Projections:** If $y \in X_{C'}$ contains net-new dimensions (e.g. higher-order tensors, extra tokens) that have no counterpart in $X_C$, the projection $\pi(y)$ must emit an explicit **Loss Ledger**:

$$\operatorname{Descent}(y) = (\pi(y), \mathcal{L}_{\text{discarded}})$$

*No information may be silently discarded without an auditable ledger entry.*

---

## 4. Minimal Extension Preorder ($\le_{\mathcal{E}}$)

Rule 2 (R2) mandates considering the *least* admissible extension.

### 4.1 Extension Preorder

Let $\mathcal{E}_C$ denote the family of admitted conservative extension candidates for exhausted context $C$. A preorder $\le_{\mathcal{E}}$ is declared over $\mathcal{E}_C$ evaluating:
1. **Added Token Count:** $|\Sigma_{C'}| - |\Sigma_C|$;
2. **Added Transformation Complexity:** $\dim(\mathcal{R}_{C'}) - \dim(\mathcal{R}_C)$;
3. **Carrier Dimension Lift:** $\operatorname{rank}(X_{C'}) - \operatorname{rank}(X_C)$.

**The Minimal Lift Selection Law:**  
$$e^* = \operatorname{argmin}_{e \in \mathcal{E}_C} \operatorname{cost}(e)$$

* **Branching on Incomparability:** If $\mathcal{E}_C$ contains multiple minimal extensions that are mutually incomparable ($e_1 \not\le e_2 \land e_2 \not\le e_1$), the system is forbidden from making an arbitrary choice. It must either:
  1. Retain both candidate branches in a branched trace; or
  2. Emit $\mathsf{Survivor}(E)$ indicating an unresolvable structural bifurcation.

<!-- source: 04_math_minimal_representatives_and_hodge.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Chapter 04: Minimal Representatives, Hodge Decomposition, and the Difference Between Them'
kind: mathematical-reference
audience:
- researchers
- topologists
- optimization-engineers
- coding-agents
status: active
maturity: canonical
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - l1_minimal_representative
    - canonical_selector_pi1
    - graded_inner_products
    - discrete_hodge_decomposition
    - discrete_1_laplacian
    - harmonic_cochain_space
  prose_theorems:
    - l1_counterexample_non_uniqueness_non_sparsity
    - pi1_well_definedness_rational_existence_uniqueness
    - discrete_hodge_orthogonal_direct_sum
    - primal_vs_dual_uniqueness_separation
  lean_theorems: []
  finite_computations:
    - three_cycle_l1_minimizer_counterexample
  declared_policies:
    - rational_lexicographic_tie_breaking
  applications: []
  open_conjectures: []
coefficient_domain: "ℚ (with Positive Diagonal Weights)"
runtime_dependency: "Chapter 02 (Cochain Complexes, Repairs, and Quotients)"
governance_dependency: "None"
---

# Chapter 04: Minimal Representatives, Hodge Decomposition, and the Difference Between Them

**Status:** Canonical Mathematics Specification (Spine Chapter 04)
**Authority:** None. Polyhedral $\ell^1$ optimization and discrete Hodge theory on finite cell complexes.

---

## 1. Two Different Reduction Philosophies

When a cochain $c \in C^1$ has a non-trivial quotient class $[c] \in Q^1 = C^1 / \operatorname{im}(d_0)$, we seek a canonical representative inside the affine coset $c + \operatorname{im}(d_0)$. There are two different mathematical ways to select such a representative:

1. **$\ell^1$ Polyhedral Minimization:** Minimize the discrete sum of absolute discrepancies $\|c - d_0 \alpha\|_{1, \omega_1}$. This preserves sparsity and polyhedral boundaries, but is non-linear and not inherently orthogonal.
2. **$\ell^2$ Least-Squares Projection onto $(\operatorname{im} d_0)^\perp$:** Project orthogonally with respect to an inner product onto the orthogonal complement of the coboundary image: $(\operatorname{im} d_0)^\perp = \mathcal{H}^1 \oplus \operatorname{im}(d_1^*)$. The least-squares representative inside $c + \operatorname{im}(d_0)$ is:
   $$c_{\mathrm{LS}} = \operatorname{proj}_{(\operatorname{im} d_0)^\perp}(c) = h + d_1^* \beta$$
   where $c = d_0 \alpha + h + d_1^* \beta$. This least-squares coset representative is **harmonic** ($c_{\mathrm{LS}} = h \in \mathcal{H}^1$) **if and only if the input cochain is closed** ($d_1 c = 0$, meaning $[c] \in H^1 = \ker(d_1) / \operatorname{im}(d_0)$). When $c$ is not closed ($d_1 c \ne 0$), projecting purely into $\mathcal{H}^1$ discards the non-zero coexact component $d_1^* \beta$ and can leave the affine coset $c + \operatorname{im}(d_0)$ entirely.

> **Filled-Triangle Counterexample (Harmonic Projection Leaves the Coset):**
> Consider the filled oriented triangle with 3 vertices, 3 edges, and 1 face:
> $$d_0 = \begin{pmatrix}-1&1&0\\0&-1&1\\1&0&-1\end{pmatrix}, \qquad d_1 = (1, 1, 1), \qquad c = (1, 1, 1)$$
> Here $d_1 c = 3 \ne 0$. Because the 2-cell fills the 1-cycle, the harmonic space is trivial: $\mathcal{H}^1 = \{0\}$. Harmonic projection yields $0$, which does **not** belong to the coset $c + \operatorname{im}(d_0)$ (since $c \notin \operatorname{im}(d_0)$). The true least-squared-norm representative in $c + \operatorname{im}(d_0)$ is the projection onto $(\operatorname{im} d_0)^\perp$, which here is $c$ itself (which is entirely coexact: with unit weights $d_1^* = d_1^T$, so $c = d_1^T(1) = (1, 1, 1)$).
>
> *Correction (2026-10-20):* an earlier version wrote $c = d_1^*(1/3)$. That is wrong for unit weights, because $d_1^T(1/3) = (1/3, 1/3, 1/3) \ne c$. The coefficient $1/3$ appears in the projection formula $\beta = (d_1 d_1^T)^{-1} d_1 c = 3/3 = 1$, which gives $\beta = 1$.
>
> **Crucial Distinction:** Minimizing the coset's squared norm $\|c - d_0 \alpha\|_2^2$ over $\alpha \in C^0$ is distinct from minimizing Laplacian energy $\langle x, \Delta_1 x \rangle$; every harmonic cochain has zero Laplacian energy, but only closed cochains admit harmonic representatives within their quotient cosets.

---

## 2. $\ell^1$-Minimal Representatives and Polyhedral Geometry

Let $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ be a finite cochain complex over $\mathbb{Q}$ with positive rational edge weights $\omega_e > 0$.

A cochain $c^* \in [c]$ is an **$\ell^1$-minimal representative** if it achieves the minimal quotient defect mass:
$$\|c^*\|_{1, \omega_1} = \Phi_1([c]) = \min_{\alpha \in C^0} \|c - d_0 \alpha\|_{1, \omega_1}$$

### 2.1 The 3-Cycle Counterexample: Non-Uniqueness and Fractional Density

A common misconception is that $\ell^1$ minimization always forces sparse, unique, or integer solutions. This is refuted by an explicit finite computation:

> **Finite Counterexample:**
> Consider an oriented 3-cycle with vertices $\{a, b, c\}$, uniform weights $\omega_e = 1$, and edge values:
> $$c(a \to b) = 1/3, \quad c(b \to c) = 1/3, \quad c(c \to a) = 1/3$$
> The directed cycle sum is $1/3 + 1/3 + 1/3 = 1$. Since any exact repair $d_0 \alpha$ sums to zero around the closed cycle, the minimal $\ell^1$ defect mass is:
> $$\Phi_1([c]) = 1$$
>
> - **Dense Candidate ($c_1^*$):** Choosing $\alpha = (0, 0, 0)$ gives $c_1^* = (1/3, 1/3, 1/3)$ with $\|c_1^*\|_1 = 1$. This minimizer is completely dense and fractional.
> - **Sparse Candidate ($c_2^*$):** Choosing $\alpha(a)=0, \alpha(b)=-2/3, \alpha(c)=-1/3$ gives $c_2^* = (1, 0, 0)$ with $\|c_2^*\|_1 = 1$. This minimizer is sparse.
> - **Entire Continuum of Minimizers:** Any convex combination $\lambda c_1^* + (1-\lambda) c_2^*$ for rational $\lambda \in [0, 1] \cap \mathbb{Q}$ achieves exact norm $1$. The full minimizer set is larger than this segment. Every representative $x$ in the coset satisfies $x_1 + x_2 + x_3 = 1$, so $\|x\|_1 \ge |x_1 + x_2 + x_3| = 1$, with equality exactly when every coordinate is non-negative. Hence the minimizer set is the whole triangle $M_0([c]) = \{x \ge 0 : x_1 + x_2 + x_3 = 1\}$, the convex hull of $(1,0,0)$, $(0,1,0)$ and $(0,0,1)$. The segment from $c_1^*$ to $c_2^*$ is one line inside it.
>
> *Conclusion:* $\ell^1$ minimizers in discrete complexes need not be unique, need not be sparse, and need not be integral.

---

## 3. The Canonical $\ell^1$ Selection Operator: $\Pi_1$

Because the set of minimizers forms a multi-dimensional rational convex polyhedron, a single-valued representative operator requires an explicit **deterministic selection rule** over $\mathbb{Q}$.

### 3.1 Nonconvexity of Maximum-Sparsity Subsets & Finite-Face Selection

Let $[c] \in Q^1(\mathbb{Q})$.
1. **The Minimal Polyhedron $M_0([c])$:**
   $$M_0([c]) = \{ x \in [c] : \|x\|_{1, \omega_1} = \Phi_1([c]) \} \subset C^1(\mathbb{Q})$$
   $M_0([c])$ is a non-empty, bounded rational polyhedron.
2. **Stage 1 (Maximal Support Sparsity via Finite Faces):**
   Let $\operatorname{supp}_0(x) = \{e \in E : x(e) = 0\}$ denote the zero-coordinate set of $x$. The maximum number of zero coordinates is:
   $$z_{\max}([c]) = \max_{x \in M_0([c])} |\operatorname{supp}_0(x)|$$
   The subset $M_1([c]) = \{ x \in M_0([c]) : |\operatorname{supp}_0(x)| = z_{\max}([c]) \}$ of maximizers of zero count is generally **nonconvex** (for instance, in the 3-cycle example, $M_1 = \{(1,0,0), (0,1,0), (0,0,1)\}$; convex midpoints like $(1/2, 1/2, 0) \in M_0$ have strictly fewer zeros).
   To resolve this nonconvexity constructively over $\mathbb{Q}$, we enumerate all zero-index sets $Z \subseteq E$ of cardinality $|Z| = z_{\max}([c])$ for which the face
   $$F_Z([c]) = M_0([c]) \cap \{ x \in C^1(\mathbb{Q}) : x(e) = 0 \; \forall e \in Z \}$$
   is non-empty. Each non-empty face $F_Z([c])$ is a bounded rational convex polyhedron.
3. **Stage 2 (Lexicographic LP over Candidate Faces):**
   Fix a canonical edge ordering $e_1 < e_2 < \dots < e_{|E|}$. For each non-empty candidate face $F_Z([c])$, sequential linear programming over the coordinates $e_1, \dots, e_{|E|}$ yields a unique vertex $x_Z^* \in F_Z([c]) \cap \mathbb{Q}^{|E|}$.
   The canonical selector chooses the lexicographically minimal vector among this finite candidate set:
   $$\boxed{\Pi_1([c]) := \min_{Z} \left\{ \operatorname{lex-min}_{e_1, \dots, e_{|E|}} (F_Z([c])) \right\}}$$

### 3.2 Existence and Uniqueness Theorem

> **Theorem ($\mathbb{Q}$-Well-Definedness of $\Pi_1$):**
> For any $[c] \in Q^1(\mathbb{Q})$, the cochain $\Pi_1([c])$ exists, is unique, and has rational coordinates in $\mathbb{Q}$.
> *Proof:* The optimal value $\Phi_1([c])$ is attained in $\mathbb{Q}$ by the fundamental theorem of linear programming over ordered fields. The integer set $\{|\operatorname{supp}_0(x)| : x \in M_0([c])\}$ is non-empty and bounded above by $|E|$, so its maximum $z_{\max}$ exists and is achieved on at least one vertex of $M_0([c])$. The family of subsets $Z \subseteq E$ with $|Z| = z_{\max}$ is finite (bounded by $\binom{|E|}{z_{\max}} \le 2^{|E|}$). Each non-empty face $F_Z([c])$ is a closed, bounded rational polytope. Sequential LP over a non-empty rational polytope terminates at a unique rational vertex $x_Z^*$. The minimum of finitely many rational vectors under lexicographical order is uniquely attained in $\mathbb{Q}$.
> *Combinatorial Search Budget:* The maximum-sparsity objective requires solving linear feasibility and lexicographic LPs over at most $\binom{|E|}{z_{\max}}$ faces; it is not discharged by the initial LP certificate alone.

**Worked answer for the 3-cycle (2026-10-20).** Order the edges $e_1 = (a \to b)$, $e_2 = (b \to c)$, $e_3 = (c \to a)$.

1. $M_0([c])$ is the triangle found in Section 2.1.
2. No minimizer has three zeros, because the coordinates sum to 1. The three vertices have two zeros each, so $z_{\max} = 2$.
3. The three faces with two zeros are the single points $F_{\{e_2, e_3\}} = \{(1,0,0)\}$, $F_{\{e_1, e_3\}} = \{(0,1,0)\}$ and $F_{\{e_1, e_2\}} = \{(0,0,1)\}$.
4. Compare the three candidates lexicographically. $(0,0,1)$ and $(0,1,0)$ both start with 0, which is smaller than the 1 in $(1,0,0)$. Their second coordinates are 0 and 1, so $(0,0,1)$ is the smallest.

So $\Pi_1([c]) = (0, 0, 1)$: the selector puts the whole unit of circulation on edge $c \to a$. Changing the edge order changes the answer, which is why the ordering is part of the declared policy.

### 3.3 Primal vs. Dual Separation
Primal cochains $c \in C^1$ and dual witnesses $y \in (C^1)^*$ live in dual spaces. **Dual witness uniqueness does not imply primal minimizer uniqueness**. In the 3-cycle counterexample above, the normalized optimal dual cycle witness $y^* = (1, 1, 1)$ is unique ($d_0^* y^* = 0, \|y^*\|_\infty = 1, \langle y^*, c \rangle = 1$), whereas the primal problem has an entire segment of minimizers.

---

## 4. Discrete Hodge Decomposition

Now consider the $\ell^2$ quadratic formulation. To construct adjoints $d_0^*$ and $d_1^*$, **positive-definite inner products must be explicitly declared on every cochain degree**:

$$\langle \phi, \psi \rangle_{C^0} = \sum_{x \in V} \omega_0(x) \phi(x) \psi(x), \quad \langle x, y \rangle_{C^1} = \sum_{e \in E} \omega_1(e) x(e) y(e), \quad \langle \alpha, \beta \rangle_{C^2} = \sum_{f \in F} \omega_2(f) \alpha(f) \beta(f)$$
where $\omega_0, \omega_1, \omega_2$ are strictly positive rational weight vectors.

The adjoint coboundary operators are uniquely determined by:
$$\langle d_0 \alpha, x \rangle_{C^1} = \langle \alpha, d_0^* x \rangle_{C^0}, \qquad \langle d_1 x, \beta \rangle_{C^2} = \langle x, d_1^* \beta \rangle_{C^1}$$

### 4.1 The Orthogonal Direct Sum Theorem

For any finite cell complex over $\mathbb{Q}$, the 1-cochains decompose into three mutually orthogonal subspaces:

$$\boxed{C^1 = \operatorname{im}(d_0) \;\oplus\; \mathcal{H}^1 \;\oplus\; \operatorname{im}(d_1^*)}$$

where:
1. **$\operatorname{im}(d_0)$ (Exact Cochains / Gradient Flows):** $\{d_0 \alpha : \alpha \in C^0\}$,
2. **$\operatorname{im}(d_1^*)$ (Coexact Cochains / Curl Flows):** $\{d_1^* \beta : \beta \in C^2\}$,
3. **$\mathcal{H}^1$ (Harmonic Cochains):** The intersection $\ker(d_1) \cap \ker(d_0^*)$.

### 4.2 The Discrete 1-Laplacian

The discrete Hodge 1-Laplacian $\Delta_1: C^1 \to C^1$ is the self-adjoint, positive semi-definite operator:
$$\Delta_1 := d_0 d_0^* + d_1^* d_1$$
The harmonic space is precisely the null space of the Laplacian:
$$\mathcal{H}^1 = \ker(\Delta_1)$$
Every cohomology class $[c] \in H^1 = \ker(d_1) / \operatorname{im}(d_0)$ contains a **unique harmonic representative** $h \in \mathcal{H}^1$.

---

## 5. Summary Comparison

| Feature | $\ell^1$-Minimal Representative ($\Pi_1$) | Harmonic Representative ($\mathcal{H}^1$) / Coset Least-Squares |
| :--- | :--- | :--- |
| **Objective** | Minimize $\ell^1$ discrepancy $\|c - d_0 \alpha\|_1$ | Harmonic: minimize Laplacian energy $\langle x, \Delta_1 x \rangle = 0$.<br>Coset LS: minimize squared $\ell^2$ norm $\|c - d_0 \alpha\|_2^2$. |
| **Input Class Scope** | Any quotient class $[c] \in Q^1 = C^1 / \operatorname{im}(d_0)$ | Harmonic requires closed class $[c] \in H^1$ ($d_1 c = 0$).<br>Arbitrary $[c] \in Q^1$ projects to $h + d_1^* \beta \in (\operatorname{im} d_0)^\perp$. |
| **Coset Containment** | Always belongs to $c + \operatorname{im}(d_0)$ | Harmonic projection can leave $c + \operatorname{im}(d_0)$ if $d_1 c \ne 0$.<br>Projection onto $(\operatorname{im} d_0)^\perp$ stays in coset. |
| **Projection Nature** | Non-linear polyhedral selection | Linear orthogonal projection |
| **Sparsity** | Strongly favors sparse support | Tends to produce dense, fractional values |
| **Uniqueness** | Requires two-stage tie-breaking ($\Pi_1$) | Uniquely determined by orthogonal complement |
| **Higher Cells ($d_1$)** | Depends only on $C^0 \xrightarrow{d_0} C^1$ | Requires inner products on $C^0, C^1, C^2$ and $d_1$ |

<!-- source: 05_examiner_theorems_and_invariant_register.md -->

# 05. Examiner Invariant Register & The 29 Extracted Theorems

**AuthorityEffect:** `None`  
**Estate:** `education/documentation/004_oepfp/math/`  
**Parent Document:** [`oesos_layers_index.md`](oesos_layers_index.md)  
**Status:** Canonical Theorem Register  
**Source Manifest:** `extraction_symbol_game_math_spine.md` (not found at source pin `c419cc6beb`; the per-theorem source is the encyclopedia card under [`../encyclopedia/entries/`](../encyclopedia/entries/))  

---

## Audit note (2026-10-20, source pin `c419cc6beb`)

Read this note before citing the register.

1. **Count.** The register lists 29 entries, not 31: ENC-0111 to ENC-0120, ENC-0122 to ENC-0124, ENC-0126 to ENC-0140, and ENC-0195. The card [ENC-0121](../encyclopedia/entries/entries.md#enc-0121) (equal-route legacy enums, `PROVED-PROSE`) exists but is not listed here. No card ENC-0125 exists, and no card ENC-0195 exists in `../encyclopedia/entries/entries.md`.
2. **Statements are paraphrases.** Each "Invariant" line below paraphrases the card of the same number. For several entries the card states a different result, and the card is the source:

| Entry | What this register says | What the card states |
| :--- | :--- | :--- |
| ENC-0129 | conservative extension preserves $\operatorname{skel}_n$ | a total, non-panicking, value-preserving validating constructor must expose a rejection channel $T + E$ |
| ENC-0131 | boundary membership in $O(\lvert V\rvert^2)$ | checking protected item presence and signature preservation over $K_\Phi$ is decidable |
| ENC-0135 | tie-breaking is unique whenever ties exist | lexicographic TieR is unique *if* the optimal residual set is a non-empty finite subset of a totally ordered domain |
| ENC-0136 | optimal tie set is "compact and finite" | the optimal residual set is bounded (corrected below) |
| ENC-0139 | reconstruction from $[\omega]$ is ill-posed | a quotient-only isometry $I_Q : Q^1 \to Q^1$ cannot compose with $E_\alpha : C^1 \to C^1$ without a declared lift or projection (`CONDITIONAL`) |

3. **Formula errors corrected in place** (each marked "Corrected 2026-10-20"): Theorem 4 (dual feasibility and objective), Theorem 6 (harmonic space, not $H^1$), Theorem 7 (vertex sum of an edge function), Theorem 24 (bounded, not finite), Theorem 27 ($\operatorname{im} d_0$, not $\ker d_0$). Theorem 14 gained its one-line proof.
4. **Claim status.** The cards mark ENC-0111 to ENC-0137 `PROVED-PROSE` (a written proof on the card) and ENC-0138 to ENC-0140 `CONDITIONAL`. None of the `TESTED-FINITE` entries in the crosswalk names a test file, and no entry is mechanized in Lean; the ENC-0114 Lean file [`lean4/LpWeakDuality.lean`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/lean4/LpWeakDuality.lean) states the theorem but its own header says it has not been typechecked. The crosswalk status column below now gives the card status. Several entries (ENC-0113, 0119, 0120, 0123, 0128, 0130, 0132, 0133, 0134, 0195) are declared policies or engineering invariants; a prose proof shows only that the policy is consistent with its own definitions.

---

## 1. The Examiner Theoretical Minimum Standard

In accordance with the Examiner theoretical physics discipline, every formal mathematical theorem in this spine is formulated with four mandatory components:
1. **Invariant:** The exact mathematical statement or equality that holds.
2. **Boundary:** The explicit carrier, field, and hypotheses under which it holds.
3. **Witness:** The exact certificate, rational computation, or replay receipt deciding truth.
4. **Falsifier:** The boundary deformation, defect, or counterexample that invalidates it.

```mermaid
graph TD
    subgraph "Examiner Quad-Element Architecture"
        INV["1. Formal Invariant<br/>(Predicate / Equality)"]
        BND["2. Boundary Hypotheses<br/>(Carrier / Field / Assumptions)"]
        WIT["3. Witness Certificate<br/>(Exact rational receipt)"]
        FAL["4. Falsifier / Defect<br/>(Counterexample boundary)"]
    end

    BND --> INV
    INV --> WIT
    WIT --> FAL
```

---

## 2. Register of the 29 Extracted Theorems

Below is the register of the 29 statements extracted from the Symbol Game mathematical spine (ENC-0111 through ENC-0195, with gaps listed in the audit note).

---

### Theorem 1 (ENC-0111): Realization-Arrow Soundness
* **Locus:** Mathematical Spine §1.4
* **Invariant:** Realization arrow preserves obligation satisfaction without semantic drift:
  $$\forall q \in Q_C, \quad \operatorname{check}_C(q, x) = \mathsf{Pass} \implies \operatorname{check}_{C'}(F(q), F(x)) = \mathsf{Pass}$$
* **Boundary:** Finite carrier, declared realization functor $F : C \to C'$.
* **Witness:** Exact rational transition matrix verifying $F \circ d_0 = d_0' \circ F$.
* **Falsifier:** Commutation defect $F(d_0 \alpha) \neq d_0' F(\alpha)$ or obligation divergence.

---

### Theorem 2 (ENC-0112): Implementation-Bound Packet Fidelity
* **Locus:** Mathematical Spine §1.4
* **Invariant:** Packet transmission preserves byte-level and structural payload invariants across host boundaries:
  $$\operatorname{SHA256}(\operatorname{Payload}(P_{\text{sent}})) = \operatorname{SHA256}(\operatorname{Payload}(P_{\text{received}}))$$
* **Boundary:** Wire packets conforming to `packet_envelope_v2.schema.json`.
* **Witness:** Matching SHA-256 digests in transmission receipt.
* **Falsifier:** Hash mismatch, payload corruption, or uncontracted schema mutations.

---

### Theorem 3 (ENC-0113): Compiler Does Not Supply Fidelity Authority
* **Locus:** Mathematical Spine §1.4
* **Invariant:** Abstract Syntax Tree (AST) compilers and transpilers produce structural transitions but zero semantic authority:
  $$\operatorname{Compile}(P) \longrightarrow P' \implies \operatorname{AuthorityEffect}(P') = \text{None}$$
* **Boundary:** Local compilation toolchains, unauthenticated execution environments.
* **Witness:** Compiler receipt with explicit metadata `AuthorityEffect: None`.
* **Falsifier:** An AST compiler emitting self-signed authoritative claims or state mutations without external human cryptographic signing.

---

### Theorem 4 (ENC-0114): LP Optimality Soundness
* **Locus:** Mathematical Spine §1.5
* **Invariant:** Dual witness vector $y^*$ certifies that primal candidate $x^*$ achieves the global minimum $L_1$ residual norm:
  $$x^* \in \omega + \operatorname{im}(d_0) \;\land\; d_0^T y^* = 0 \;\land\; \|y^*\|_\infty \le 1 \;\land\; \omega^T y^* = \|x^*\|_1 \implies \|x^*\|_1 = \min_{x \in \omega + \operatorname{im}(d_0)} \|x\|_1$$
  *(Corrected 2026-10-20: the earlier line used $b^T y^*$ and $\|d_0^T y^*\|_\infty \le 1$. Dual feasibility is $d_0^T y^* = 0$ with $\|y^*\|_\infty \le 1$, the objective pairs $y^*$ with the observed cochain $\omega$, and primal feasibility of $x^*$ must be checked; see [`03_quotient_obstruction_and_homology.md`](03_quotient_obstruction_and_homology.md), Section 3.)*
* **Boundary:** Discrete linear programming relaxation over $\mathbb{Q}$.
* **Witness:** Zero duality gap certificate with rational exact arithmetic.
* **Falsifier:** Non-zero duality gap ($\omega^T y^* \neq \|x^*\|_1$), dual feasibility breach ($d_0^T y^* \ne 0$ or $\|y^*\|_\infty > 1$), or $x^* \notin \omega + \operatorname{im}(d_0)$.

---

### Theorem 5 (ENC-0115): Code Rewrite Boundary Soundness
* **Locus:** Mathematical Spine §1.5
* **Invariant:** Code rewriting operators preserve AST structure outside declared edit targets:
  $$\forall n \in \operatorname{AST}(T) \setminus \operatorname{Targets}, \quad \operatorname{Subtree}(n, T') = \operatorname{Subtree}(n, T)$$
* **Boundary:** Concrete syntax tree rewrite engines, diff patches.
* **Witness:** Exact subtree equality hash comparisons on unedited AST nodes.
* **Falsifier:** Unprompted refactoring, indentation drifting, or mutation of non-target code.

---

### Theorem 6 (ENC-0116): Cochain Obstruction Soundness
* **Locus:** Mathematical Spine §1.5
* **Invariant:** Any discrete cochain discrepancy decomposes into an exact trichotomy:
  $$\omega = d_0 \alpha + \gamma + \delta, \quad \text{where } d_0 \alpha \in \operatorname{im}(d_0), \; \gamma \in \mathcal{H}^1 = \ker d_1 \cap \ker d_0^T, \; \delta \in \operatorname{im}(d_1^T)$$
  *(Corrected 2026-10-20: $\gamma$ lies in the harmonic space $\mathcal{H}^1$, a subspace of $C^1$, not in the cohomology quotient $H^1$; the two are isomorphic but not equal. Transposes are adjoints for unit weights. See [`04_math_minimal_representatives_and_hodge.md`](04_math_minimal_representatives_and_hodge.md), Section 4.)*
* **Boundary:** Finite simplicial or cell complex $K$ over field $\mathbb{K}$.
* **Witness:** Exact nilpotence $d_1 \circ d_0 = 0$ and orthogonal projection matrix over $\mathbb{Q}$.
* **Falsifier:** Non-orthogonal decomposition or failure of $d_1(d_0 \alpha) = 0$.

---

### Theorem 7 (ENC-0117): Graph Incidence Soundness
* **Locus:** Mathematical Spine §1.5
* **Invariant:** Boundary operators on finite graphs satisfy strict vertex-edge incidence conservation:
  $$\sum_{v \in V} (d_0^T y)(v) = 0 \quad \text{for every edge cochain } y \in C^1, \qquad \text{equivalently } \mathbf{1}^T B = 0$$
  *(Corrected 2026-10-20: the earlier line summed $d_0\alpha$ over vertices, but $d_0\alpha$ is an edge function. The identity holds because each edge column of the incidence matrix $B = d_0^T$ has one $+1$ and one $-1$; equivalently $d_0 \mathbf{1} = 0$. Example: for the edges $0 \to 1$, $1 \to 2$ and $y = (5, 2)$, the vertex values are $(-5, 5 - 2, 2) = (-5, 3, 2)$, which sum to 0.)*
* **Boundary:** Finite directed graphs $G = (V, E)$.
* **Witness:** Exact rational incidence matrix $B \in \{-1, 0, 1\}^{|V| \times |E|}$.
* **Falsifier:** Net flow leakage across closed cuts ($\sum_v f(v) \neq 0$).

---

### Theorem 8 (ENC-0118): No Automatic Future-Family Soundness
* **Locus:** Mathematical Spine §1.5
* **Invariant:** Verification soundness proved for packet family $F_A$ does not extend automatically to net-new packet family $F_B$:
  $$\operatorname{Sound}(F_A) \;\not\Longrightarrow\; \operatorname{Sound}(F_B)$$
* **Boundary:** Heterogeneous packet family registry.
* **Witness:** Explicit family-specific validation receipt (`family: F_B`).
* **Falsifier:** Ingesting family $F_B$ payloads under family $F_A$'s verification gate.

---

### Theorem 9 (ENC-0119): Pipeline Evidence Level Normalization
* **Locus:** Mathematical Spine §1.6
* **Invariant:** Evidence levels form a strict total preorder:
  $$\text{DECLARED} < \text{INSPECTED} < \text{EXECUTED} < \text{TESTED} < \text{DIFFERENTIAL} < \text{FORMAL} < \text{RELEASE\_GATED}$$
* **Boundary:** Multi-stage execution pipelines.
* **Witness:** Monotone non-decreasing evidence lattice projection.
* **Falsifier:** Promoting an execution output to `FORMAL` without a verified Lean 4 proof receipt.

---

### Theorem 10 (ENC-0120): Evidence Reconciliation Soundness
* **Locus:** Mathematical Spine §1.7
* **Invariant:** Concurrently produced evidence streams reconcile to the greatest lower bound (meet) in the evidence lattice:
  $$\operatorname{Reconcile}(e_1, e_2) = e_1 \wedge e_2$$
* **Boundary:** Multi-agent evaluation swarms.
* **Witness:** Typed lattice meet computation receipt.
* **Falsifier:** Overwriting lower evidence with speculative higher claims without replay.

---

### Theorem 11 (ENC-0122): Admissible Step Theorem
* **Locus:** Mathematical Spine §2.1
* **Invariant:** Transition $x \to y$ is valid in context $C$ iff $x \to y \in \mathcal{R}_C$:
  $$\operatorname{ValidStep}(x, y) \iff \exists r \in \mathcal{R}_C \text{ s.t. } r(x) = y$$
* **Boundary:** Finite executable context $C = (X_C, Q_C, \operatorname{check}_C, \mathcal{R}_C)$.
* **Witness:** Certificate naming rule $r \in \mathcal{R}_C$ and evaluating $r(x) == y$.
* **Falsifier:** Applying an undeclared rewrite rule or reaching a state outside $\operatorname{Reach}_C(x)$.

---

### Theorem 12 (ENC-0123): Boundary Violation Theorem
* **Locus:** Mathematical Spine §2.2
* **Invariant:** Any transition executing an unadmitted rule triggers an immediate fail-closed boundary exception:
  $$r \notin \mathcal{R}_C \implies \operatorname{Eval}(r, x) = \mathsf{Refuse}(\text{BoundaryViolation})$$
* **Boundary:** Fail-closed state machines.
* **Witness:** Boundary exception trap receipt.
* **Falsifier:** Silent bypass of boundary checker.

---

### Theorem 13 (ENC-0124): Sub-Status to TerminalClass Surjection
* **Locus:** Mathematical Spine §3.1
* **Invariant:** Fine-grained execution sub-statuses project surjectively onto the canonical terminal classes:
  $$\pi : \text{SubStatus} \twoheadrightarrow \{\text{Verified}, \text{VerifiedWithResiduals}, \text{BlockedByEvidence}, \text{Refused}\}$$
* **Boundary:** Pipeline terminalization tables.
* **Witness:** Complete lookup table with zero unmapped sub-statuses.
* **Falsifier:** Dangling sub-status or unmapped terminal state.

---

### Theorem 14 (ENC-0126): Terminal Contradiction Repair Lemma
* **Locus:** Mathematical Spine §3.2
* **Invariant:** No state can be simultaneously classified as `Accepted` and `Exhausted`:
  $$\mathsf{Accept}_C(x) \land \operatorname{Exhausted}_C(x) \implies \bot$$
  *(Proof, added 2026-10-20: $\operatorname{Reach}_C(x)$ is reflexive, so $x \in \operatorname{Reach}_C(x)$, and $\operatorname{Exhausted}_C(x)$ then gives $\neg\mathsf{Accept}_C(x)$.)*
* **Boundary:** Decision space partition.
* **Witness:** Boolean contradiction gate in terminalizer logic.
* **Falsifier:** Emitting `Repair` and `Extend` simultaneously.

---

### Theorem 15 (ENC-0127): Concrete Terminalizer Table Consistency
* **Locus:** Mathematical Spine §3.3
* **Invariant:** Terminalizer policy tables are deterministic and complete:
  $$\forall \text{input row } r, \quad |\operatorname{Lookup}(r)| = 1$$
* **Boundary:** Hardcoded decision matrices.
* **Witness:** Unit test asserting exhaustive branch coverage over all row permutations.
* **Falsifier:** Multiple matching rows or undefined branch defaults.

---

### Theorem 16 (ENC-0128): Certificate Cannot Bypass Repair Rows
* **Locus:** Mathematical Spine §3.3
* **Invariant:** Supplying an external certificate cannot bypass mandatory repair checks when $\Omega_C(x) \neq \emptyset$:
  $$\Omega_C(x) \neq \varnothing \implies \text{Terminal} \neq \mathsf{Verified}$$
* **Boundary:** Certifier admission gates.
* **Witness:** Prerequisite assertion $\Omega_C(x) == \varnothing$ before certificate ingestion.
* **Falsifier:** Accepting a patch because a certifier is present, despite failing tests.

---

### Theorem 17 (ENC-0129): Skeleton Invariant Theorem
* **Locus:** Mathematical Spine §4.1
* **Invariant:** Conservative context extension preserves the underlying relational skeleton:
  $$\pi(\operatorname{skel}_{n+1}(\iota(x))) = \operatorname{skel}_n(x)$$
* **Boundary:** Admissible context extensions $C_n \hookrightarrow C_{n+1}$.
* **Witness:** Structural equality check on projected relational tables.
* **Falsifier:** Extension mutates existing relations between old states.

---

### Theorem 18 (ENC-0130): Syntactic Firewall Theorem
* **Locus:** Mathematical Spine §4.2
* **Invariant:** Untrusted proposal strings cannot execute host code without schema validation:
  $$\operatorname{ValidJSON}(s) \land \operatorname{MatchesSchema}(s, \text{Schema}) = \text{False} \implies \operatorname{Execute}(s) = \bot$$
* **Boundary:** Ingestion perimeter.
* **Witness:** Schema validation receipt preceding deserialization.
* **Falsifier:** Deserializing or executing unvalidated JSON payloads.

---

### Theorem 19 (ENC-0131): Finite Configuration Boundary Decidability
* **Locus:** Mathematical Spine §4.3
* **Invariant:** Boundary membership in finite configuration spaces is decidable in polynomial time:
  $$\operatorname{Complexity}(\operatorname{CheckBoundary}(C)) \le \mathcal{O}(|V|^2)$$
* **Boundary:** Finite discrete cell complexes.
* **Witness:** Exact cycle detection algorithm that terminates on every finite input.
* **Falsifier:** Infinite loop during boundary traversal.

---

### Theorem 20 (ENC-0132): Protected Rust Subset Firewall Soundness
* **Locus:** Mathematical Spine §4.4
* **Invariant:** Proposals are forbidden from mutating protected core crates or memory allocators:
  $$\Delta_{\text{patch}} \cap \operatorname{ProtectedFiles} \neq \emptyset \implies \operatorname{Admit}(\text{patch}) = \mathsf{Refuse}(\text{ProtectedViolation})$$
* **Boundary:** Repository path fence.
* **Witness:** Path intersection check against protected manifest.
* **Falsifier:** Modifying core mathematical solver crates without authorization.

---

### Theorem 21 (ENC-0133): AdmissionStatus Is Not OperatorClass
* **Locus:** Mathematical Spine §5.1
* **Invariant:** Operational statuses (`Admitted`, `Refused`) are orthogonal to mathematical operator classes (`Repair`, `Lift`):
  $$\operatorname{Type}(\text{Status}) \cap \operatorname{Type}(\text{Operator}) = \emptyset$$
* **Boundary:** Type system.
* **Witness:** Strongly typed distinct enum types in Rust/Python.
* **Falsifier:** Using an operator enum to encode execution lifecycle status.

---

### Theorem 22 (ENC-0134): UnadmittedRelation Lemma
* **Locus:** Mathematical Spine §5.2
* **Invariant:** A relation asserted between two terms without an admission receipt is treated as undecidable:
  $$r \notin \operatorname{AdmittedRelations} \implies \operatorname{TruthValue}(r(a, b)) = \bot_{\text{Undecidable}}$$
* **Boundary:** Epistemic ledger.
* **Witness:** Typed refusal `Refusal::UnadmittedRelation`.
* **Falsifier:** Assigning boolean True/False to unadmitted relation.

---

### Theorem 23 (ENC-0135): Finite Lexicographic Tie-Breaking (`TieR`)
* **Locus:** Mathematical Spine §5.2
* **Invariant:** When multiple repair candidates achieve identical minimal $L_1$ residual mass, deterministic tie-breaking produces a unique selection:
  $$|\operatorname{argmin}_{x \in \mathcal{P}} \|x\|_1| > 1 \implies \operatorname{TieR}(\mathcal{P}) = x_{\text{lex\_first}}^*$$
* **Boundary:** Finite candidate sets over ordered alphabet.
* **Witness:** Lexicographical comparison receipt.
* **Falsifier:** Non-deterministic selection or random tie-breaking.

---

### Theorem 24 (ENC-0136): Positive Weights Give Bounded Residual Ties
* **Locus:** Mathematical Spine §5.3
* **Invariant:** Under strictly positive objective weights ($w_i > 0$), the set of optimal tie candidates is bounded, hence a compact polytope with finitely many vertices.
  *(Corrected 2026-10-20: the earlier line said "compact and finite". The set is generally infinite: on the 3-cycle with $c = (1/3, 1/3, 1/3)$ the minimizers form a whole triangle, see [`04_math_minimal_representatives_and_hodge.md`](04_math_minimal_representatives_and_hodge.md), Section 2.1. The card ENC-0136 states boundedness only, with the bound $|h_i| \le \Phi_1([x]) / w_i$.)*
* **Boundary:** Weighted $L_1$ optimization over discrete lattices.
* **Witness:** Bounded polyhedron vertex enumeration.
* **Falsifier:** Unbounded rays of optimal solutions.

---

### Theorem 25 (ENC-0137): Implementation Conformance Soundness
* **Locus:** Mathematical Spine §5.4
* **Invariant:** Python orchestration layers conform exactly to sovereign Rust exact solvers:
  $$\operatorname{PythonEval}(x) = \operatorname{RustEval}(x) \quad (\forall x \in \text{Fixtures})$$
* **Boundary:** Multi-language execution bridge.
* **Witness:** Dual-language differential test suite execution receipt.
* **Falsifier:** Divergence between Python and Rust residual calculations.

---

### Theorem 26 (ENC-0138): Transport Witness Necessary for Compression
* **Locus:** Mathematical Spine §6.5
* **Invariant:** Lossless state compression requires an explicit transport isomorphism:
  $$\operatorname{LosslessCompress}(x) \iff \exists \tau \text{ s.t. } \tau^{-1}(\tau(x)) = x$$
* **Boundary:** State serialization.
* **Witness:** Invertibility receipt $\tau^{-1} \circ \tau = \operatorname{id}$.
* **Falsifier:** Discarding state variables without inverse reconstruction map.

---

### Theorem 27 (ENC-0139): Quotient-Only Invariants Cannot Transport State
* **Locus:** Mathematical Spine §6.5
* **Invariant:** Knowing only the quotient class $[\omega]_{Q^1}$ does not permit reconstructing the underlying cochain state $\omega$:
  $$\operatorname{dim}(\operatorname{im}(d_0)) > 0 \implies \text{Reconstruction from } [\omega] \text{ is ill-posed}$$
  *(Corrected 2026-10-20: the earlier line used $\ker(d_0)$. The class $[\omega]$ is the coset $\omega + \operatorname{im}(d_0)$, so it determines $\omega$ exactly when $\operatorname{im}(d_0) = \{0\}$. $\ker(d_0)$ is the space of locally constant potentials and is non-zero on every non-empty graph, which says nothing about reconstruction. Example: one edge $0 \to 1$ gives $\operatorname{im}(d_0) = C^1$, so every $\omega$ has $[\omega] = 0$. The card ENC-0139 states a different, type-level result; see the audit note above.)*
* **Boundary:** Non-trivial coboundary spaces.
* **Witness:** A non-zero vector in $\operatorname{im}(d_0)$.
* **Falsifier:** Claiming exact state restoration from quotient projection alone.

---

### Theorem 28 (ENC-0140): Safe Compression Policy for Invariants
* **Locus:** Mathematical Spine §6.5
* **Invariant:** Invariant compression is valid iff the evaluation of all obligations $Q_C$ is invariant under compression:
  $$\forall q \in Q_C, \quad \operatorname{check}(q, x) = \operatorname{check}(q, \operatorname{Compress}(x))$$
* **Boundary:** Compression codecs.
* **Witness:** Obligation invariant preservation theorem.
* **Falsifier:** Compression flips an obligation from Pass to Fail.

---

### Theorem 29 (ENC-0195): Authority Firewall Preservation
* **Locus:** Mathematical Spine §7.1
* **Invariant:** No automated pipeline stage, proof checker, or model generator can self-mint `AuthorityEffect`:
  $$\operatorname{PipelineStep}(S) \implies \operatorname{AuthorityEffect}(S) = \text{None}$$
* **Boundary:** Full repository governance boundary.
* **Witness:** Mandatory static analysis check asserting `AuthorityEffect: None` across all machine-generated receipts.
* **Falsifier:** Autonomous promotion or git push to production branches without human cryptographic signature.

---

## 3. Extraction Crosswalk Table

| Theorem Label & Name | Spine Locus | Encyclopedia Card | Claim Status (card, 2026-10-20) | Verification Method |
|---|---|---|:---:|---|
| Realization-Arrow Soundness | Spine §1.4 | **ENC-0111** | `PROVED-PROSE` | Exact rational transition matrix (lean_status: NOT-STARTED) |
| Packet Fidelity | Spine §1.4 | **ENC-0112** | `PROVED-PROSE` (was `TESTED-FINITE`) | SHA-256 byte-level hash match |
| Compiler No-Authority | Spine §1.4 | **ENC-0113** | `PROVED-PROSE` (was `PROVED`) | AST receipt verification |
| LP Optimality Soundness | Spine §1.5 | **ENC-0114** | `PROVED-PROSE` (was `PROVED`) | Zero duality gap certificate |
| Code Rewrite Boundary | Spine §1.5 | **ENC-0115** | `PROVED-PROSE` (was `TESTED-FINITE`) | Subtree hash invariance |
| Cochain Obstruction Soundness | Spine §1.5 | **ENC-0116** | `PROVED-PROSE` (was `PROVED`) | Nilpotence $d_1 d_0 = 0$ |
| Graph Incidence Soundness | Spine §1.5 | **ENC-0117** | `PROVED-PROSE` (was `PROVED`) | Exact incidence algebra |
| No Automatic Future Soundness | Spine §1.5 | **ENC-0118** | `PROVED-PROSE` (was `PROVED`) | Model-theoretic counterexample |
| Evidence Level Normalization | Spine §1.6 | **ENC-0119** | `PROVED-PROSE` (was `PROVED`) | Monotone lattice projection |
| Evidence Reconciliation | Spine §1.7 | **ENC-0120** | `PROVED-PROSE` (was `PROVED`) | Lattice meet computation |
| Admissible Step | Spine §2.1 | **ENC-0122** | `PROVED-PROSE` (was `PROVED`) | Rule membership check |
| Boundary Violation | Spine §2.2 | **ENC-0123** | `PROVED-PROSE` (was `PROVED`) | Fail-closed exception trap |
| Sub-Status Surjection | Spine §3.1 | **ENC-0124** | `PROVED-PROSE` (was `PROVED`) | Exhaustive table partition |
| Terminal Contradiction | Spine §3.2 | **ENC-0126** | `PROVED-PROSE` (was `PROVED`) | Boolean contradiction gate |
| Concrete Terminalizer Table | Spine §3.3 | **ENC-0127** | `PROVED-PROSE` (was `TESTED-FINITE`) | Deterministic table test |
| Certificate Cannot Bypass Repair | Spine §3.3 | **ENC-0128** | `PROVED-PROSE` (was `PROVED`) | Gate precondition assertion |
| Skeleton Invariant | Spine §4.1 | **ENC-0129** | `PROVED-PROSE` (was `PROVED`) | Relational table projection |
| Syntactic Firewall | Spine §4.2 | **ENC-0130** | `PROVED-PROSE` (was `TESTED-FINITE`) | JSON schema validator |
| Finite Cfg Decidability | Spine §4.3 | **ENC-0131** | `PROVED-PROSE` (was `PROVED`) | Polynomial cycle traversal |
| Protected Rust Subset | Spine §4.4 | **ENC-0132** | `PROVED-PROSE` (was `TESTED-FINITE`) | Manifest path intersection |
| AdmissionStatus != OperatorClass | Spine §5.1 | **ENC-0133** | `PROVED-PROSE` (was `PROVED`) | Strong enum typing |
| UnadmittedRelation | Spine §5.2 | **ENC-0134** | `PROVED-PROSE` (was `PROVED`) | Epistemic ledger refusal |
| Finite Lexicographic TieR | Spine §5.2 | **ENC-0135** | `PROVED-PROSE` (was `PROVED`) | Lexicographical sort order |
| Positive Weights Residual Ties | Spine §5.3 | **ENC-0136** | `PROVED-PROSE` (was `PROVED`) | Polyhedron vertex compactness |
| Implementation Conformance | Spine §5.4 | **ENC-0137** | `PROVED-PROSE` (was `TESTED-FINITE`) | Dual-engine differential replay |
| Transport Witness Necessary | Spine §6.5 | **ENC-0138** | `CONDITIONAL` (was `PROVED`) | Invertible map construction |
| Quotient-Only Cannot Transport | Spine §6.5 | **ENC-0139** | `CONDITIONAL` (was `PROVED`) | Non-trivial kernel computation |
| Safe Compression Policy | Spine §6.5 | **ENC-0140** | `CONDITIONAL` (was `PROVED`) | Obligation invariant preservation |
| Authority Firewall Preservation | Spine §7.1 | **ENC-0195** | `OPEN (no card)` (was `PROVED`) | Static analysis gate |

<!-- source: 05_math_contexts_observers_and_detector_adequacy.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Chapter 05: Contexts, Observers, Contextual Distinguishability, and Detector Adequacy'
kind: mathematical-reference
audience:
- researchers
- category-theorists
- evaluator-architects
- coding-agents
status: active
maturity: canonical
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - context_category_action
    - de_overloaded_observer_tuple
    - evaluation_cochain_map
    - contextual_non_congruence_witness
    - detector_adequacy_receipt
  prose_theorems:
    - non_congruence_characterization
    - detector_trivialization_modes
  lean_theorems: []
  lean_statements_not_elaborated:
    - PaperER007.lggr_global_green_does_not_descend
    - PaperER007.lggr_evaluator_defect_does_not_descend
    - PaperER007.local_consistency_without_bridge_maps_is_not_ready
  finite_computations: []
  declared_policies:
    - five_cardinal_evaluation_questions
    - genesis_audit_invariants
    - repair_extend_promote_separation
  applications: []
  open_conjectures: []
coefficient_domain: "ℚ (Cochain Evaluation Spaces)"
runtime_dependency: "Chapter 03 (Obstruction Mass, Duality, and Exact LP)"
governance_dependency: "governance-pfp"
---

# Chapter 05: Contexts, Observers, Contextual Distinguishability, and Detector Adequacy

**Status:** Canonical Mathematics Specification (Spine Chapter 05)
**Authority:** None. Category theory, evaluation semantics, and measurement boundary formalization.

---

## 1. Why Pure Homological Obstruction is Not Enough

A discrete system can contain an un-repairable cochain obstruction ($\Phi_1([c]) > 0$) without needing to expand its ontology or vocabulary. For example, in a maze with a closed boundary wall, the obstruction is part of the state space; one does not invent new grammatical primitives only because an obstacle is present.

In the Symbol Game and Minimal Symbol System architecture, an ontological upgrade is considered only when the system's **internal equivalence relation** fails to remain a congruence under external observational tests.

---

## 2. Ambient Categories and Context Actions

At stage $n$, an evaluation presentation is structured by two categories and their interaction:

1. **Term Category ($\mathcal{T}_n$):** A finite category whose objects are internal system states, expressions, or terms, and whose morphisms represent internal transitions.
2. **Context Category ($\mathcal{C}_n$):** A finite category whose objects are external testing environments, surrounding frames, or observers.
3. **Context Action ($\rho_n$):** A bifunctor $\rho_n: \mathcal{C}_n \times \mathcal{T}_n \to \mathcal{T}_n$ specifying how an external context acts on an internal term.

---

## 3. The De-Overloaded Observer Formalization

To eliminate symbol collisions in earlier literature (where $\tau$ was used simultaneously for the observation assignment and the final terminalizer), the observer is formalized as a clean **6-tuple**:

$$\boxed{\mathcal{O} = (C, p, \sim, W, V, \tau)}$$

| Component | Symbol | Type & Signature | Role in Evaluation |
| :--- | :---: | :--- | :--- |
| **Carrier** | $C$ | Finite locus set $V \cup E$ | The discrete domain of loci and cells being evaluated. |
| **Evaluation Map** | $p$ | $p: \operatorname{Ob}(\mathcal{T}_n) \to C^1_n$ | Assigns to each term a concrete 1-cochain against a declared ground state $x_0$. |
| **Comparison Relation** | $\sim$ | Binary relation on $\operatorname{Ob}(\mathcal{T}_n)$ | Quotient equivalence: $x \sim y \iff p(x) - p(y) \in W$. |
| **Repair Gauge** | $W$ | Subspace $W = \operatorname{im}(d_{0,n}) \subseteq C^1_n$ | Admitted exact potential adjustments that can absorb discrepancies. |
| **Deterministic Verifier** | $V$ | $V: C^1_n \to \operatorname{Receipt}$ | Computes certified primal distance and dual witness certificates. |
| **Terminalizer Policy** | $\tau$ | $\tau: \operatorname{Receipt} \to \mathbb{T}$ | Deterministic decision rule mapping verification receipts into terminal states. |

### 3.1 Functorial Cochain Assignment

The observation map $p: \mathcal{T}_n \to \mathbf{Ch}^1(C^1_n)$ maps internal terms and transitions into the difference groupoid:
- **On Objects:** $x \mapsto p(x) \in C^1_n$,
- **On Morphisms:** For transition $f: x \to y$, $p(f) = p(y) - p(x) \in C^1_n$.

Two terms $x, y \in \mathcal{T}_n$ are defined to be **homologically indistinguishable** at stage $n$ if their difference is an exact repair:
$$x \sim_n y \iff p(x) - p(y) \in \operatorname{im}(d_{0,n}) \iff [p(x)] = [p(y)] \in Q^1_n$$

---

## 4. Contextual Distinguishability & Non-Congruence Witnesses

In algebra, an equivalence relation $\sim$ is a **congruence** if it is preserved by all allowable operations:
$$\forall c \in \mathcal{C}_n, \quad x \sim_n y \implies \rho_n(c)x \sim_n \rho_n(c)y$$

When this holds, the quotient space is clean: replacing $x$ with $y$ in any context produces indistinguishable behavior.

### 4.1 The Contextual Non-Congruence Witness

A **Contextual Non-Congruence** occurs when the internal vocabulary asserts that $x$ and $y$ are equivalent, yet an allowed external context distinguishes them:

$$\boxed{x \sim_n y \quad \wedge \quad \rho_n(c)x \not\sim_n \rho_n(c)y \quad \text{for some } c \in \mathcal{C}_n}$$

The triple $w = (x, y, c)$ is called a **contextual non-congruence witness** *(formerly termed a "critical pair")*.

### 4.2 Semantic Collapse
Contextual non-congruence reveals a **semantic collapse** in the level-$n$ vocabulary:
- Internally, stage $n$ lacks the expressive degree of freedom to tell $x$ and $y$ apart ($p(x) - p(y) \in \operatorname{im}(d_0)$).
- Externally, context $c$ extracts an observable defect ($p(\rho(c)x) - p(\rho(c)y) \notin \operatorname{im}(d_0)$).

Under Symbol Game governance, this certified failure of congruence constitutes the formal trigger for proposing an ontological extension.

### 4.3 Finite Non-Factorization Statements in Lean (Global Query vs. Local Observation)

A mathematical example of contextual non-congruence is the failure of global evaluation queries to factor through local quotient observations. Stated in [`lean4/LggrNonFactorization.lean`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/lean4/LggrNonFactorization.lean).

> **Build status (read 2026-10-20 at `c419cc6beb`):** the three names below are wrapper aliases of theorems in [`lean4/LGGR.lean`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/lean4/LGGR.lean). The header of `LggrNonFactorization.lean` says that `LGGR` is not a package root, `LGGR.olean` is not in the build library, and `LGGR.lean`'s own imports are absent, so the import does not load. Neither file is a root of [`lean4/lakefile.lean`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/lean4/lakefile.lean). These are source-visible Lean statements, not checked theorems at this pin; no Lean build was run in this check.

$$\boxed{\text{Global query does not factor through local observation quotient}}$$

1. **`PaperER007.lggr_global_green_does_not_descend`:** States that global classifier truth on finite boolean triples cannot factor through a local dashboard quotient without loss of information.
2. **`PaperER007.lggr_evaluator_defect_does_not_descend`:** States that integer evaluator defect cannot descend to the local quotient.
3. **`PaperER007.local_consistency_without_bridge_maps_is_not_ready`:** States that local consistency without declared bridge maps fails equivalence readiness.

> **Epistemic Scope Fence:**
> These Lean statements are finite combinatorial non-factorization theorems over explicit boolean state vectors. They demonstrate the obstruction to factoring global queries through local projections without asserting that the Symbol Game is a sheaf or that LGGR constitutes a topological cohomology class.

---

## 5. The Five Cardinal Evaluation Questions

Before any proposition of the form *"the system observed $X$"* or *"the evidence supports $Y$"* is evaluable, the evaluation packet must explicitly answer:

```text
1. Under what observer?
   What is the cryptographic manifest hash and identifier of O = (C, p, ~, W, V, τ)?

2. What was compared?
   Which carrier loci and evaluation projections p(x) were evaluated?

3. What counted as defect?
   What objective norm ||·||_{1, ω} and closure diagnostic Γ_2 were computed?

4. What repairs were allowed?
   What exact gauge subspace W = im(d_0) was permitted to absorb differences?

5. Who terminalized the result?
   By what deterministic verifier V and policy τ was the terminal state emitted?
```

### 5.1 The Three Genesis Invariants
1. **$P_0$ (No View from Nowhere):** Every observation must carry an explicit observer manifest hash.
2. **$P_1$ (Carrier Identity):** The carrier manifest hash must remain frozen throughout evaluation.
3. **$P_2$ (No Retroactive Cochains):** Higher cochain degrees cannot be retroactively injected into lower evaluations.

### 5.2 The Threefold Operational Law
$$\boxed{\text{repair} \;\neq\; \text{extend} \;\neq\; \text{promote}}$$
- **Repair:** Adjustment along the existing gauge subspace $W = \operatorname{im}(d_0)$.
- **Extend:** Licensing new cochain degrees of freedom $W \to W \oplus \Delta W$ under certified contracts.
- **Promote:** Human operator elevation of a certified context transition.

---

## 6. Measurement Boundaries and Non-Collapsing Detector Adequacy

An observer packet $\mathcal{O}$ is mathematically sound only if its detector protects declared distinctions against trivialization:

### 6.1 Trivialization Failure Modes
1. **Zero Observation Collapse:** An evaluation mapping that maps all states to the zero cochain ($p(s) \equiv 0$). This trivially produces $\Phi_1 = 0$ by blinding the detector to actual state differences.
2. **Coboundary Saturation (Surjective Repair Gauge):** A repair gauge whose image spans the entire cochain space:
   $$\operatorname{im}(d_0) = C^1 \implies Q^1 = C^1 / \operatorname{im}(d_0) = \{0\}$$
   When this occurs, every 1-cochain is an exact coboundary, forcing $\Phi_1 = 0$ identically for all inputs and rendering the detector incapable of registering any obstruction.

   *Concrete test (2026-10-20):* on a finite graph with $|V|$ vertices, $|E|$ edges and $c$ connected components, $\operatorname{rank}(d_0) = |V| - c$, because $\ker(d_0)$ consists of the functions that are constant on each component. So $\operatorname{im}(d_0) = C^1$ exactly when $|E| = |V| - c$, that is, when the graph is a forest (it has no cycle). Example: the path $0 \to 1 \to 2$ has $|V| = 3$, $|E| = 2$, $c = 1$, so every edge assignment is a potential difference and no obstruction can be seen. Adding the edge $2 \to 0$ makes $|E| = 3 > 2$ and $\dim Q^1 = 1$.

### 6.2 Countermodel Separation Requirement
Non-zero matrix rank alone is insufficient to verify that an observer is functioning. An admitted observer $\mathcal{O}$ must be accompanied by an explicit **Detector Adequacy Receipt** evaluated against a declared test suite containing both positive models and negative countermodels:

- **Positive Calibration Test ($s_+$):** An admitted valid state $s_+ \in \operatorname{Ob}(\mathcal{T}_n)$ for which $p(s_+) \in \operatorname{im}(d_0)$, producing $[p(s_+)] = [0]$ and $\Phi_1 = 0$ (yielding terminal certification $\tau(s_+) = \mathtt{Certified}$).
- **Negative Countermodel Test ($s_-$):** An admitted distinction witness $s_- \in \operatorname{Ob}(\mathcal{T}_n)$ for which $p(s_-) \notin \operatorname{im}(d_0)$, producing a verified non-zero quotient class $[p(s_-)] \ne [0]$ with $\Phi_1 > 0$ backed by an exact dual witness (`Refusal`).

An observer lacking verified separation across $(s_+, s_-)$ is unadmitted.

<!-- source: 06_higher_dimensions_and_hott_typing.md -->

# 06. Symbols in Higher Dimensions & Homotopy Type Theory

**AuthorityEffect:** `None`  
**Estate:** `education/documentation/004_oepfp/math/`  
**Parent Document:** [`oesos_layers_index.md`](oesos_layers_index.md)  
**Status:** Advanced Mathematical Lens  

---

## 1. Higher-Dimensional Cell Typing

In advanced symbolic reasoning and multi-agent coordination, claims are formulated not only as natural language prose, but as **cells in higher-dimensional geometric and categorical complexes**:

```mermaid
graph TD
    C0["0-Cells (Objects / Carriers)<br/>Carriers, complexes, persons-as-packets"]
    C1["1-Cells (Arrows / Processes)<br/>Observation maps, morphisms, residual flows"]
    C2["2-Cells (Equivalences / Gauge)<br/>Homotopies, same residual under reparameterization"]
    CN["n-Cells (Higher Coherences)<br/>Associators, pentagon identities, operad morphisms"]

    C0 --> C1
    C1 --> C2
    C2 --> CN
```

### 1.1 Structural Role of Dimensional Cells

| Cell Dimension | Mathematical Object | Operational Role in Symbol Game |
|---|---|---|
| **0-cells** | Carriers, complexes, persons-as-packets | The concrete domain objects, state spaces, or agent identities. |
| **1-cells** | Observation maps, unitaries, morphisms, residuals | Processes, transformations, or directed differences between states. |
| **2-cells** | Homotopies, gauge transformations | Equivalences between processes ("same residual under reparameterization"). |
| **n-cells** | Higher coherences (associators, braiding) | Consistency conditions when higher category structures are loaded. |
| **Types (HoTT)** | Propositions as types; identity types as paths | Answering: *"Same claim under what homotopy path?"* |
| **PFP / Packet** | Proposal $\to$ Fidelity Residual $\to$ Receipt | Agent speech formalized as a typed, verifiable packet. |

---

## 2. Homotopy Type Theory (HoTT) & Identity Paths

Under the Curry-Howard-Voevodsky correspondence, **propositions are types** and **proofs are terms**:

$$\phi \text{ is true} \iff \text{Type } \phi \text{ is inhabited: } \exists p : \phi$$

### 2.1 The Identity Type as Path

In standard first-order logic, equality $x = y$ is a static boolean predicate. In HoTT, equality is an **identity type** representing the space of paths between $x$ and $y$:

$$\operatorname{Id}_A(x, y) \quad \text{or} \quad x =_A y$$

* **Path Witness:** An element $p : x =_A y$ is a continuous deformation or computational homotopy connecting $x$ to $y$.
* **Higher Equality:** Two paths $p, q : x =_A y$ may themselves be connected by a 2-path $\alpha : p =_{(x =_A y)} q$.
* **Application to Symbol Game Claims:**  
  Two agent proposals are not declared "equal" based on identical surface English. They are equal iff there exists a verified 2-cell (a computational path in the identity type) transporting their respective residual certificates without loss.

---

## 3. The Transport-Quotient Lens ($Q_F^1$)

In Higher Category Theory (HCT) and the General Theory of Model-Theoretic Update Regimes (GTMUR), transport across contexts is modeled as a **transport-quotient**:

$$Q_F^1 = \operatorname{coker}(d_0^F)$$

```text
                     C_n ───────── F ─────────> C_n+1
                      │                          │
                     d_0                        d_0'
                      │                          │
                      ▼                          ▼
                     C_n^1 ─────── χ□ ────────> C_n+1^1
```

* **Transport Square ($\chi_\square$):** Measures the commutation defect between context lift $F$ and same-context coboundary $d_0$.
* **Transport Coherence ($\chi$):** If the transport square commutes ($\chi_\square = 0$), the realization arrow is sound and preserves all lower-level certificates.

---

## 4. Re-Typing Major Physics & Epistemic Debates

> **Scope fence (2026-10-20):** this section is an informal typed sketch (`[Model]` / analogy grade in the Chapter 00 taxonomy). The type signatures below are not Lean code, are not checked anywhere in source, and do not state theorems. In particular the phrase "non-zero cohomological obstruction" in 4.2 names an analogy; no cochain complex or class is defined for the measurement problem. Bell's theorem itself is a standard result under its stated assumptions; only the typed rendering here is informal.

Formulating foundational physical and philosophical debates in higher-dimensional typed symbols can reduce rhetorical ambiguity:

### 4.1 Bell's Theorem
```text
Package_LHV : Type
  = (Locality × PredeterminedLocalOutcomes × QM_Correlations)

Bell_theorem : Package_LHV → Empty   -- under stated assumptions
-- Not: "The physical world is nonlocal"
-- But: The triple of local hidden-variable 1-data is mathematically uninhabited.
```

### 4.2 Albert's Quantum Measurement Problem
```text
Unitary : Dynamics
CollapseBorn : MeasurementRule
IncludeApparatus : System → System

Clash : Unitary ∘ IncludeApparatus  ≰  CollapseBorn
-- The measurement problem is the non-zero cohomological obstruction to commuting these 1-cells.
```

### 4.3 Friston's Variational Free Energy
```text
Blanket = Sensory × Active
Self ⊑ Internal  -- screened by Markov Blanket
Residual = FreeEnergy  -- variational surprise bound over observed 1-cells
```

### 4.4 QBism (Quantum Bayesianism)
```text
State : Agent → Credence
Measure : Agent × Action → Experience
Born : NormOnCredences
-- Quantum states are 1-cells representing agent credences, not unobserved 0-cells.
```

<!-- source: 06_math_extension_descent_and_lift_contracts.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Chapter 06: Extension, Retraction, Partial Descent, and Lift Obligations'
kind: mathematical-reference
audience:
- researchers
- category-theorists
- compiler-engineers
- coding-agents
status: active
maturity: canonical
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - lift_contract_tuple
    - syntax_retraction_functor
    - partial_descent_operator
    - invariant_skeleton
    - naming_pressure_recurrence
    - four_phase_lift_lifecycle
  prose_theorems:
    - syntax_retraction_preservation
    - cohomological_non_retraction
    - invariant_skeleton_characterization
  lean_theorems: []
  finite_computations: []
  declared_policies:
    - external_authorization_gate
    - typed_refusal_for_orphan_terms
  applications: []
  open_conjectures: []
coefficient_domain: "Discrete Syntactic Categories / ℚ"
runtime_dependency: "Chapter 05 (Contexts, Observers, Contextual Distinguishability, and Detector Adequacy)"
governance_dependency: "governance-pfp"
---

# Chapter 06: Extension, Retraction, Partial Descent, and Lift Obligations

**Status:** Canonical Mathematics Specification (Spine Chapter 06)
**Authority:** None. Categorical extensions, conservative embeddings, and partial descent contracts.

---

## 1. The Four-Phase Lift Lifecycle: Not Inevitable Growth

An ontological lift is an auditable **contractual obligation**, not an automatic mathematical inevitability. An obstruction or contextual non-congruence does not spontaneously generate new vocabulary. The transition from stage $n$ to stage $n+1$ must strictly distinguish four stages:

```text
1. Lift Proposal:
   An untrusted candidate generator set and syntax extension proposed to resolve an obstruction.

2. Lift Witness:
   A verified contextual non-congruence witness w = (x, y, c) accompanied by an exact
   exhaustion certificate E proving all allowable same-level repairs in W_n were exhausted.

3. External Authorization:
   An independent administrative or human authority decision licensing the extension.
   (Proposals cannot self-authorize or self-inhabit authority types).

4. Accepted Extension:
   The frozen stage n+1 presentation satisfying the full lift contract Λ_n.
```

---

## 2. The Formal Lift Contract: $\Lambda_n$

An admitted extension must satisfy an auditable 7-tuple contract:

$$\Lambda_n = (w, E, m, F_n, U_n, I_n^\bullet, \pi)$$

| Component | Mathematical Role | Verification Condition |
| :--- | :--- | :--- |
| **$w$** | Context Witness | Certified non-congruence: $\exists c \in \mathcal{C}_n, \; x \sim_n y \;\wedge\; \rho(c)x \not\sim_n \rho(c)y$. |
| **$E$** | Exhaustion Certificate | Verified proof that all existing repair paths in $W_n = \operatorname{im}(d_{0,n})$ failed. |
| **$m$** | Minimality Witness | Verification that proposed $\mathsf{G}$ is inclusion-minimal (no proper subset resolves $w$) AND cardinality-minimal over declared universe $\mathcal{U}_n$, supported by a lower bound certificate against all smaller admitted candidate sets. |
| **$F_n$** | Extension Morphism | Conservative functor $F_n: \mathcal{T}_n \to \mathcal{T}_{n+1}$ embedding valid old syntax. |
| **$U_n$** | Syntax Retraction | Retraction functor on the image subcategory: $U_n: F_n(\mathcal{T}_n) \to \mathcal{T}_n$. |
| **$I_n^\bullet$** | Graded Cochain Map | Algebraic cochain map $I_n^k: C_n^k \to C_{n+1}^k$ satisfying $d_{n+1}^k I_n^k = I_n^{k+1} d_n^k$, commuting with evaluation. |
| **$\pi$** | Partial Descent | Partial map returning predecessor terms or emitting typed non-descent receipts. |

---

## 3. Conservative Syntax Embedding vs. Cohomological Non-Retraction

A sound lift must never rewrite historical facts: every valid term and certified receipt in $\mathcal{T}_n$ must remain valid when embedded into $\mathcal{T}_{n+1}$.

### 3.1 Strict Syntax Retraction
The upward functor $F_n: \mathcal{T}_n \to \mathcal{T}_{n+1}$ admits an exact retraction on the subcategory of old syntax:

$$\boxed{U_n \circ F_n = \mathrm{id}_{\mathcal{T}_n}}$$

Every old term $x \in \mathcal{T}_n$ is identically recovered: $U_n(F_n(x)) = x$.

### 3.2 Commuting Cochain Maps & Cohomological Non-Retraction
A bare linear inclusion of cochains does **not** automatically induce a forward map on cohomology. (For example, consider the inclusion of $0 \to \mathbb{Q} \to 0$ into $0 \to \mathbb{Q} \xrightarrow{\mathrm{id}} \mathbb{Q}$; sending degree 1 by identity maps the old cocycle $1$ to a non-cocycle, failing to define any forward cohomology map).

> **Forward Cohomology Invariant:**
> The forward cohomology map $[c] \mapsto [I_n^1 c]$ is well-defined when $I_n^\bullet$ is a graded **algebraic cochain map** commuting with differentials:
> $$d_{n+1}^k \circ I_n^k = I_n^{k+1} \circ d_n^k$$
> *Correction (2026-10-20):* an earlier version said "if and only if". The cochain-map condition is sufficient, not necessary. The exact requirement for $[c] \mapsto [I_n^1 c]$ to be well-defined on $H^1$ is that $I_n^1$ sends cocycles to cocycles, $I_n^1(\ker d_{1,n}) \subseteq \ker d_{1,n+1}$, and coboundaries to coboundaries, $I_n^1(\operatorname{im} d_{0,n}) \subseteq \operatorname{im} d_{0,n+1}$. A cochain map satisfies both: if $d_{1,n} c = 0$ then $d_{1,n+1} I^1 c = I^2 d_{1,n} c = 0$, and $I^1 d_{0,n}\alpha = d_{0,n+1} I^0 \alpha$.
> (In geometric subcomplex embeddings, ordinary cohomology naturally yields contravariant pullbacks in the opposite direction; forward persistence is conditional on this explicitly supplied algebraic cochain map $I_n^\bullet$).
>
> If $I_n^\bullet$ and a hypothetical downward map admitted a chain homotopy retraction $U_n^* \circ I_n^* = \mathrm{id}_{H^1_n}$, then $I_n^*: H^1_n \to H^1_{n+1}$ would be forced to be injective. That would mathematically prevent any non-zero obstruction class $[q] \in H^1_n$ from ever being resolved!
> In reality, an ontological lift adjoins new 0-cochains (new repair degrees of freedom in $C^0_{n+1}$), enlarging the coboundary image $\operatorname{im}(d_{0,n+1})$. Consequently, the forward map $I_n^*$ can have a non-trivial kernel: classes can die when resolved by newly admitted repairs.

---

## 4. Typing Discipline: Functorial Embedding vs. Partial Descent

To avoid breaking category axioms by defining functors into disconnected coproducts, downward operations are factored into two distinct mathematical entities:

### 4.1 Syntax Retraction Functor
The functor $U_n: F_n(\mathcal{T}_n) \to \mathcal{T}_n$ is defined strictly on the image subcategory of embedded terms, where it satisfies $U_n \circ F_n = \mathrm{id}_{\mathcal{T}_n}$.

### 4.2 The Partial Descent Operator
For arbitrary terms in $\mathcal{T}_{n+1}$ (which may include newly created vocabulary with no lower-level counterpart), descent is governed by the typed partial evaluation operator:

$$\operatorname{descend}_n : \operatorname{Ob}(\mathcal{T}_{n+1}) \longrightarrow \operatorname{Ob}(\mathcal{T}_n) \cup \mathcal{R}_n$$

defined explicitly by:

$$\operatorname{descend}_n(z) = \begin{cases}
x & \text{if } z = F_n(x) \text{ for some } x \in \operatorname{Ob}(\mathcal{T}_n) \\
\mathsf{Refusal}(\mathtt{NoLowerPreimage}, z) \in \mathcal{R}_n & \text{if } z \notin F_n(\operatorname{Ob}(\mathcal{T}_n))
\end{cases}$$

Terms created specifically at stage $n+1$ do not possess a phantom lower representation; they deterministically emit a typed refusal receipt $\mathsf{Refusal}(\mathtt{NoLowerPreimage}, z)$.

---

## 5. The Invariant Skeleton: $\operatorname{Skel}_n$

The invariant skeleton of stage $n$ is not defined by checking $U_n F_n(x) = x$ (which holds trivially on all old terms by syntax retraction).
Rather, a cohomology class $[q] \in H^1_n$ is an **invariant survivor** across the lift if its pushforward $I_n^*([q]) = [I_n^1(q)]$ remains un-repaired at stage $n+1$:

$$\boxed{\operatorname{Skel}_n = \{[q] \in H^1_n \setminus \{0\} : [I_n^1(q)] \neq [0] \in H^1_{n+1}\}}$$

- **Killed Obstructions ($[I_n^1(q)] = [0]$):** The defect was resolved at stage $n+1$ by new local repairs ($I_n^1(q) \in \operatorname{im}(d_{0,n+1})$).
- **Surviving Obstructions ($[I_n^1(q)] \neq [0]$):** The defect persists across the lift, representing a robust topological feature of the system.

---

## 6. Generator Accounting & Naming Pressure: $NP(n)$

Let $W_n$ be an admitted family of contextual non-congruence witnesses at stage $n$, evaluated over a declared candidate generator universe $\mathcal{U}_n$.

### 6.1 Inclusion-Minimality vs. Minimum Cardinality
A critical distinction must be maintained between local non-redundancy and global cardinality minimality:
1. **Inclusion-Minimality (Local Receipt):** A generator set $\mathsf{G} \subseteq \mathcal{U}_n$ is inclusion-minimal for $W_n$ if $\mathsf{G}$ resolves $W_n$, but no proper subset $\mathsf{G}' \subsetneq \mathsf{G}$ resolves $W_n$.
2. **Cardinality-Minimality (Global Optimum):** The joint constructor increment $\Delta(W_n)$ is the global minimum cardinality:
   $$\Delta(W_n) = \min \{ |\mathsf{G}| : \mathsf{G} \subseteq \mathcal{U}_n \text{ resolves } W_n \}$$
   If no candidate set in $\mathcal{U}_n$ resolves $W_n$, the operator emits $\mathsf{Refusal}(\mathtt{NoResolvingGeneratorSet})$ rather than taking the minimum of an empty family.

> **Minimality Counterexample:**
> Suppose candidate universe $\mathcal{U}_n = \{a, b, c\}$. Suppose either the pair $\{a, b\}$ or the singleton $\{c\}$ resolves $W_n$, but neither $\{a\}$ nor $\{b\}$ alone does. Then $\{a, b\}$ passes the inclusion-minimality test, but its cardinality is $2$, whereas the true minimum cardinality is $\Delta(W_n) = 1$.
> Reporting $\Delta(W_n) = |\mathsf{G}|$ therefore requires two distinct audit receipts:
> - An **Inclusion-Minimality Receipt** for $\mathsf{G}$, and
> - A **Lower-Bound Certificate** proving that all candidate subsets $\mathsf{G}' \subseteq \mathcal{U}_n$ with $|\mathsf{G}'| < |\mathsf{G}|$ fail the resolution predicate.

### 6.2 Subadditivity and Naming Pressure Recurrence
When resolution is monotonic under set enlargement (adding admitted generators does not destroy resolution of already-resolved witnesses) and the union $\bigcup_{w \in W_n} \mathsf{G}_w$ belongs to $\mathcal{U}_n$, constructor increment is subadditive:
$$\Delta(W_n) \le \sum_{w \in W_n} \Delta(\{w\})$$

This also needs the resolution predicate to be witness-wise: a set $\mathsf{G}$ resolves $W_n$ exactly when it resolves each $\{w\}$. Then pick a minimum set $\mathsf{G}_w$ for each $w$. The union $\bigcup_w \mathsf{G}_w$ resolves every $w$ by monotonicity, hence resolves $W_n$, and $|\bigcup_w \mathsf{G}_w| \le \sum_w |\mathsf{G}_w| = \sum_w \Delta(\{w\})$. In the Section 6.1 counterexample with $W_n = \{w\}$ the bound is an equality, $1 \le 1$.

The **Naming Pressure** recurrence is:

$$\boxed{NP(n+1) = NP(n) + \Delta(W_n)}$$

*(Under Chapter 00 discipline, this metric is denoted strictly by $NP(n)$ and is never conflated with Genesis $S(n)$).*

### 6.3 Canonical Width-Two Free Tower Segment
When each step in a free tower adjoins an independent directed distinction requiring two distinct new endpoints:
$$\Delta(W_n) = 2 \implies NP(n+1) = NP(n) + 2$$
where each level admits exactly two new generators $\{2n, 2n+1\}$.

> **Claim Hygiene Note:** $NP(n)$ is generator accounting for declared, bounded tower segments under explicit resolution rules. It does not constitute an unrestricted complexity measure of all possible computational systems.

<!-- source: 07_math_filtered_diagrams_persistence_and_survivors.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Chapter 07: Filtered Diagrams, Persistence, and Survivor Generating Functions'
kind: mathematical-reference
audience:
- researchers
- category-theorists
- spectral-theorists
- coding-agents
status: active
maturity: canonical
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - conditional_filtered_diagram
    - formal_ind_object_presentation
    - colimit_cohomology_module
    - free_commutative_survivor_monoid
    - formal_survivor_generating_function
    - analytic_convergence_condition
  prose_theorems:
    - formal_power_series_well_definedness
    - analytic_convergence_distinction
  lean_theorems: []
  finite_computations: []
  declared_policies:
    - conditional_tower_existence_fence
    - terminal_taxonomy_runtime_delegation
  applications: []
  open_conjectures:
    - analytic_meromorphic_continuation_conditions
coefficient_domain: "Formal Power Series ℤ[[z]] / ℂ"
runtime_dependency: "Chapter 06 (Extension, Retraction, Partial Descent, and Lift Obligations)"
governance_dependency: "governance-pfp"
---

# Chapter 07: Filtered Diagrams, Persistence, and Survivor Generating Functions

**Status:** Canonical Mathematics Specification (Spine Chapter 07)
**Authority:** None. Filtered colimits, ind-completions, and formal generating functions.

---

## 1. Filtered Systems: Conditional Framework, Not an Inevitable Tower

In formal mathematical modeling, infinite towers are treated not as completed actual infinities, but as **conditional filtered diagrams**:

> **Conditional Tower Invariant:**
> **If** an infinite compatible family of admitted finite presentations $\mathcal{M}_n$ and conservative transition morphisms $F_{n, n+1}$ is supplied, it determines a filtered diagram indexed by the poset $(\mathbb{N}, \le)$. The system does **not** assert that MSS-N already possesses a licensed, pre-existing infinite ascending tower; each extension step requires its own independent certificate and external authorization.

### 1.1 The Filtered Diagram in $\mathbf{FinSym}$

Let $\mathbf{FinSym}$ be the category whose objects are finite symbolic presentation stages $\mathcal{M}_n = (\mathcal{T}_n, \mathcal{C}_n, p_n, C^*_n)$ and whose morphisms $F_{n, m}: \mathcal{M}_n \to \mathcal{M}_m$ are conservative embeddings. A family of stages forms a filtered diagram:

$$D : (\mathbb{N}, \le) \longrightarrow \mathbf{FinSym}$$
$$\mathcal{M}_0 \xrightarrow{\;F_{0,1}\;} \mathcal{M}_1 \xrightarrow{\;F_{1,2}\;} \mathcal{M}_2 \xrightarrow{\;F_{2,3}\;} \cdots$$

equipped with syntax retractions on old terms ($U_n \circ F_{n, n+1} = \mathrm{id}_{\mathcal{T}_n}$) and typed partial descent operators.

### 1.2 Ind-Objects vs. Presheaf Colimits

Because infinite objects do not exist inside the category of strictly finite presentations $\mathbf{FinSym}$, asymptotic limits are characterized via standard category-theoretic completions:

1. **Formal Ind-Object:** In the ind-completion $\operatorname{Ind}(\mathbf{FinSym})$ (the free category obtained by adjoining filtered colimits), the formal limit is the **ind-object**:
   $$\mathrm{MSS}_\infty = (\mathcal{M}_n)_{n \in \mathbb{N}} \in \operatorname{Ind}(\mathbf{FinSym})$$
2. **Concrete Presheaf Colimit:** Via the Yoneda embedding $\mathbf{y}: \mathbf{FinSym} \hookrightarrow \operatorname{PSh}(\mathbf{FinSym}) = \mathbf{Set}^{\mathbf{FinSym}^{\mathrm{op}}}$, the colimit exists in the presheaf topos:
   $$\mathrm{MSS}_\infty \cong \varinjlim_{n \to \infty} \mathbf{y}(\mathcal{M}_n)$$
   evaluated on any finite test context $K \in \mathbf{FinSym}$ as the filtered colimit of sets:
   $$\mathrm{MSS}_\infty(K) \cong \varinjlim_{n \to \infty} \operatorname{Hom}_{\mathbf{FinSym}}(K, \mathcal{M}_n)$$
   *(Note: A single sufficiently large stage need not suffice to stabilize the hom-set; even maps from a singleton into an increasing family of finite structures do not generally attain a single terminal constant).*

---

## 2. Directed Colimit Cohomology and the Survivor Monoid

A bare set union of cohomology groups carries no intrinsic multiplication. The persistent cohomology space across an admitted sequence of stages is the directed colimit under induced forward morphisms $(I_n^1)^*: H^1_n \to H^1_{n+1}$ (which are well-defined because $I_n^\bullet$ is a graded algebraic cochain map commuting with differentials, $d_{n+1}^k I_n^k = I_n^{k+1} d_n^k$):

$$H^1_\infty = \varinjlim (H^1_n, (I_n^1)^*)$$

The directed colimit $H^1_\infty$ (which includes zero) is the persistent cohomology $\mathbb{Q}$-module (the **survivor module**). Classes that are eventually repaired at some finite stage ($(I_{n+k-1}^1)^* \cdots (I_n^1)^*([c]) = [0]$) vanish in the colimit; the non-zero elements $[c] \ne 0 \in H^1_\infty$ are the non-trivial persistent survivor classes.

### 2.1 The Free Commutative Survivor Monoid $\mathcal{H}$

To form a multiplicative generating function, an explicit generating family of primitive cycles must be declared:

$$\mathcal{H} = \operatorname{FreeComm}(\mathcal{P})$$

1. **Declared Primitive Cycles ($\mathcal{P}$):** A selected family of non-zero cycle generators representing distinct basis rays in $H^1_\infty$.
2. **Additive Discrete Degree ($\deg$):** Each generator $p \in \mathcal{P}$ carries an additive degree $\deg(p) \in \mathbb{N}_{\ge 1}$ (measuring minimal edge-cycle length or support).
3. **Local Finiteness:** For every degree $d \in \mathbb{N}_{\ge 1}$, the fiber $\{p \in \mathcal{P} : \deg(p) = d\}$ is finite.
4. **Additive Extension:** The degree extends additively over formal monoid words:
   $$\deg(p_1^{k_1} \cdots p_r^{k_r}) = \sum_{i=1}^r k_i \deg(p_i)$$

---

## 3. Survivor Generating Functions vs. Analytic Dirichlet Functions

Under the additive grading and local finiteness of $\mathcal{P}$, the formal generating function is well-defined:

$$\zeta_{\mathrm{surv}}(z) = \sum_{h \in \mathcal{H}} z^{\deg(h)} = \prod_{p \in \mathcal{P}} \frac{1}{1 - z^{\deg(p)}} \in \mathbb{Z}[[z]]$$

### 3.1 Strict Epistemic Fence: Formal Series vs. Analytic Functions

A critical claim hygiene boundary must be enforced:

$$\boxed{\text{Formal Survivor Generating Function } \zeta_{\mathrm{surv}}(z) \;\neq\; \text{Analytic Dirichlet Function } \zeta(s)}$$

1. **Formal Power Series Status:**
   Local finiteness in each degree ensures that for every $n$, the coefficient of $z^n$ in the expanded product $\prod_{p \in \mathcal{P}} (1 - z^{\deg(p)})^{-1}$ is a **finite integer**. Hence, $\zeta_{\mathrm{surv}}(z)$ is a mathematically well-defined element of the formal power series ring $\mathbb{Z}[[z]]$.
2. **Analytic Convergence Requirement:**
   Substituting $z = e^{-s}$ to produce a Dirichlet series $\sum_{h} e^{-s \deg(h)}$ does **not** automatically possess a non-empty half-plane of absolute convergence $\operatorname{Re}(s) > \sigma_0$. Analytic convergence requires an explicit growth condition on the primitive count, such as bounded exponential growth:
   $$|\{p \in \mathcal{P} : \deg(p) = d\}| \le C \cdot M^d$$
   Without an explicit proof of such a growth bound for a specific graph complex, $\zeta_{\mathrm{surv}}(z)$ must be handled strictly as a formal algebraic generating function, not an analytic complex function.

   *Why the bound is enough (2026-10-20):* if $|\{p : \deg(p) = d\}| \le C M^d$ and $|z| < 1/M$, then $\sum_p |z|^{\deg(p)} \le \sum_{d \ge 1} C (M|z|)^d = C M|z| / (1 - M|z|) < \infty$, and a product $\prod_p (1 - z^{\deg p})^{-1}$ whose terms satisfy $\sum_p |z|^{\deg p} < \infty$ converges absolutely. With $z = e^{-s}$ this gives absolute convergence for $\operatorname{Re}(s) > \log M$.

**Worked example (2026-10-20).**

1. *One survivor of degree 3* (for instance a single unfilled triangle that survives every lift): $\mathcal{P} = \{p\}$ with $\deg p = 3$, so $\zeta_{\mathrm{surv}}(z) = (1 - z^3)^{-1} = 1 + z^3 + z^6 + \cdots$. The coefficient of $z^n$ is 1 when $3 \mid n$ and 0 otherwise: the only monoid words are $p^k$.
2. *Two survivors of degrees 1 and 2*: $\zeta_{\mathrm{surv}}(z) = (1 - z)^{-1}(1 - z^2)^{-1} = 1 + z + 2z^2 + 2z^3 + 3z^4 + \cdots$. The coefficient of $z^4$ is 3 because the words of degree 4 are $p_1^4$, $p_1^2 p_2$ and $p_2^2$.
3. *A family that is not locally finite* fails the hypothesis: if infinitely many primitives had degree 1, the coefficient of $z$ would be infinite and the product would not define an element of $\mathbb{Z}[[z]]$.

---

## 4. Diagnostic Classes vs. Runtime Terminal Delegation

In mathematical specifications, cochain analysis identifies the **diagnostic class** of a configuration:
- Exact Repairable: $\Phi_n([x]) = 0$,
- Stabilized Survivor: $\Phi_n([h]) > 0$ and $\Gamma_2(h) = 0$,
- Open Higher Discrepancy: $\Phi_n([x]) > 0$ and $\Gamma_2(x) > 0$.

> **Governance Delegation Invariant:**
> Mathematical theory defines algebraic and topological diagnostic classes. The mapping of operational execution traces into execution terminals (`Certified`, `Refusal`, `Pending`, `BudgetExhausted`) is governed strictly by runtime host architecture and the parent skill `governance-pfp`. Mathematical documents do not establish standalone terminal execution state machines.

---

## 5. Epistemic Hygiene Ledger

### 5.1 What This Theory Supports
1. Demonstrates that an infinite family of compatible finite symbolic presentations forms a standard filtered diagram in $\operatorname{Ind}(\mathbf{FinSym})$ and a presheaf colimit in $\operatorname{PSh}(\mathbf{FinSym})$.
2. Establishes the persistent cohomology colimit $H^1_\infty$ and the formal algebraic Euler product $\prod_p (1 - z^{\deg p})^{-1}$ over a locally finite primitive monoid.

### 5.2 What This Theory Does NOT Support
1. **Does NOT prove that MSS-N forms an inevitable or pre-existing infinite tower:** Extensions require certified lift contracts and external authorization at every step.
2. **Does NOT establish analytic continuation or the Riemann Hypothesis:** The generating function is a formal series; analytic convergence and functional equations require separate, unproved geometric hypotheses.

<!-- source: 07_mathematical_obligations_register.yaml -->

schema_version: core.symbol-game.math-obligations.v1
document: symbol_game_mathematical_spine.md
authority_effect: None
status_vocabulary:
  - DEFINITION
  - PROVED
  - MECHANIZED
  - TESTED-FINITE
  - CONJECTURE
  - OPEN
  - IMPLEMENTED
  - TESTED

audit_2026_10_20:
  source_pin: c419cc6beb19817065de08a33d3d81f999d6b0ba
  authority_effect: None
  summary: >-
    Statuses were rechecked against the source pin by reading files and running git grep; no
    cargo, lake or pytest run was made. The anchor document symbol_game_mathematical_spine.md, every
    cited engine/lean4/... path, engine/crates/... and the engine/research/ooutwire_docs
    Python modules (mathematical_core.py, dda_core.py, packet_kernel.py, packet_composition.py,
    interfaces.py, packet_regime.py and their tests) are not found at the pin, and no SG_L0..SG_L10
    declaration exists in any .lean file. MECHANIZED entries are therefore re-statused. Where a
    source-visible Rust test in engine/crates_rs/tests/core_symbol_game/foundation_contract.rs
    names the obligation, the entry is TESTED-FINITE (source-visible, not run here); where the math
    notes give a prose proof, PROVED; otherwise OPEN. The prior status is kept on each entry as
    prior_status_2026_10_18.
  evidence_path_base: >-
    Paths under evidence are repository-relative, except the SG-EIS-001 entries, which are relative
    to education/documentation/004_oepfp/ (lean4/, docs/) and to its math/ folder.

audit_2026_10_22:
  source_pin: 305b9690f97fc3f5c13e361cfe752a6d5dc7ad8d
  authority_effect: None
  summary: >-
    No status was changed. The five Rust tests named by SG-PD-000, SG-R1-001, SG-EXH-001,
    SG-EXT-001 and SG-EXT-002 were reopened in
    engine/crates_rs/tests/core_symbol_game/foundation_contract.rs and are still
    present. They were not executed. The status lines still count as 2 PROVED,
    6 TESTED-FINITE and 30 OPEN.

obligations:
  - id: SG-PD-000
    title: Bare Primitive Difference and graph non-determination
    status: PROVED
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin; the prose proof of SG-L0 is in 01_primitive_difference_and_oesos_laws.md section 1.2; source-visible Rust test engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::primitive_difference_is_nullary (not run in this check)"
    evidence_2026_10_20:
      - engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::primitive_difference_is_nullary
      - engine/crates_rs/core_symbol_game/src/foundation.rs
    layer: L0
    obstruction: Existing doctrine often binds endpoints, a carrier, ZeroRel, or a witness to the primitive.
    current_structure: A nullary marked occurrence serialized as <>.
    required_result: Keep all endpoint, graph, equality, observer, and metric structure outside L0 and prove the two-graph-expansion countermodel.
    counterexample: The same L0 reduct admits both an empty Bool graph and a Bool graph with one loop.
    implementation: IMPLEMENTED - mathematical_core.py supplies a bare PrimitiveDifference without carrier or graph fields.
    test: TESTED - test_symbol_game_mathematical_core.py covers unit-carrier construction and forbidden endpoint imports.
    lean: MECHANIZED - SG-L0 binds the nullary witness to two unequal declared graph expansions; axiom receipt is propext only.
    evidence:
      - symbol_game_mathematical_spine.md#1-primitive-difference
      - engine/lean4/shared_kernel/primitive_difference.lean
    structure_added: none
    minimality_scope: Model-theoretic independence over the L0 reduct.
    remaining_gap: The theorem shows graph non-determination, not a canonical arity; choosing a represented-difference model remains FRONTIER_OBSTRUCTION FO-01.

  - id: SG-CTX-001
    title: Generic executable context without cochain imports
    status: OPEN
    prior_status_2026_10_18: TESTED-FINITE
    status_basis_2026_10_20: "the cited Python module and test file are not found at the pin; engine/crates_rs/core_symbol_game/src/foundation.rs exists but its coverage of this obligation was not mapped"
    layer: L1-L3
    obstruction: Current contexts often assume a carrier, differential, norm, or cochain complex before an interface requires one.
    current_structure: Finite state type, named obligations, three-way checks, and licensed partial repairs.
    required_result: Implement the generic context and exact failed-obligation map with optional specialized mathematics.
    counterexample: Two contexts share the same failed-obligation set while using incompatible numeric weights.
    implementation: IMPLEMENTED - mathematical_core.py supplies exact frozen contexts, terms, detector values, repairs, and outcomes; contracts.py remains a specialized legacy path.
    test: TESTED - test_symbol_game_mathematical_core.py checks declared signatures, exact fractions, immutability, and typed outcomes.
    lean: TARGET - finite context and obligation-report definitions.
    evidence:
      - symbol_game_mathematical_spine.md#3-representationcontext-levels
      - engine/research/ooutwire_docs/universe_sentinelica/engine/symbol_game/contracts.py
    structure_added: A declared executable context only.
    minimality_scope: Smallest data supporting R1, exact obstruction, and refusal.
    remaining_gap: The implementation landing is not yet wired through every legacy orchestrator caller or mechanized.

  - id: SG-R1-001
    title: Same-context repair has priority over extension
    status: PROVED
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin; the prose proof of SG-L1 is in 01_primitive_difference_and_oesos_laws.md section 2.3; source-visible Rust test engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::r1_has_priority_and_r2_requires_positive_checked_exhaustion (not run)"
    evidence_2026_10_20:
      - engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::r1_has_priority_and_r2_requires_positive_checked_exhaustion
    layer: L2
    obstruction: A pipeline may propose a lift while a resolving admitted repair remains reachable.
    current_structure: OESOS decision rule over a declared reachable-state closure.
    required_result: Enforce Repair rather than Extend whenever a resolving same-context path exists.
    counterexample: A one-step exact repair exists while an extension proposer also returns a candidate.
    implementation: IMPLEMENTED - mathematical_core.py carries exact R1 outcomes; a zero-obstruction repair refuses extension.
    test: TESTED - test_symbol_game_mathematical_core.py covers zero-obstruction repair, positive exhaustion, unverifiable exhaustion, and forced-extension refusal.
    lean: MECHANIZED - SG-L1 states R1 priority for the declared exact finite context and a coverage certificate.
    evidence:
      - symbol_game_mathematical_spine.md#2-the-two-rule-oesos-law
      - engine/lean4/ooutwire_ontology/oesos_math_spine.lean
    structure_added: none
    minimality_scope: Priority only; no claim of a unique repair selector.
    remaining_gap: Repair tie policy remains interface-declared; the theorem shows priority, not a unique selector.

  - id: SG-EXH-001
    title: Structural exhaustion with coverage evidence
    status: TESTED-FINITE
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin; source-visible Rust test engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::empty_observations_cannot_forge_nonempty_exhaustion (not run in this check)"
    evidence_2026_10_20:
      - engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::empty_observations_cannot_forge_nonempty_exhaustion
    layer: L4
    obstruction: Empty output, one-step search, timeout, or a fixed budget is mistaken for structural exhaustion.
    current_structure: Failure at every state of the complete reachable-state closure.
    required_result: Carry a finite coverage certificate or a completeness theorem and retain Unknown for incomplete searches.
    counterexample: The only resolving repair is omitted from an empty observed list; alternatively it requires two steps after every one-step repair fails.
    implementation: IMPLEMENTED - mathematical_core.py supplies a typed ExhaustionCertificate binding source, context, order, exact values, and minimum.
    test: TESTED - test_symbol_game_mathematical_core.py covers omitted candidates, reordered or invented values, declared empty repair spaces, and invalid certificates.
    lean: MECHANIZED - SG-L2 defines finite coverage evidence and states that empty observation misses the sole resolving candidate.
    evidence:
      - symbol_game_mathematical_spine.md#5-exhaustion
      - engine/research/ooutwire_docs/universe_sentinelica/engine/symbol_game/_docs/_the_symbol_game_history/mss0_exhaustion_obstruction_packet.md
    structure_added: A replayable coverage witness.
    minimality_scope: Relative to the declared reachable repair universe.
    remaining_gap: Infinite or externally searched repair families still require a separate completeness theorem; the older OoutwireOntology token remains non-evidence.

  - id: SG-EXT-001
    title: Conservative context extension and descent
    status: TESTED-FINITE
    prior_status_2026_10_18: TESTED-FINITE
    status_basis_2026_10_20: "the cited Python module and test file are not found at the pin; source-visible Rust test engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::conservative_extension_checks_roundtrip_and_detector_preservation (not run); SG-L4 and SG-L5 Lean statements not found"
    evidence_2026_10_20:
      - engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::conservative_extension_checks_roundtrip_and_detector_preservation
    layer: L5-L6
    obstruction: Existing lift shapes do not establish old-language conservativity or a general forget-after-lift law.
    current_structure: Candidate extension with embedding, partial forget map, explicit structure delta, and nine obligations.
    required_result: Prove old typing/judgment preservation and reflection, forget-after-lift, obstruction refinement, and protected-invariant preservation.
    counterexample: An extension resolves the target by proving a new theorem in the old vocabulary or invalidating an old judgment.
    implementation: IMPLEMENTED - mathematical_core.py supplies explicit lift, forget, preservation, and conservative-extension validation.
    test: TESTED - test_symbol_game_mathematical_core.py accepts a declared conservative extension and rejects a nonconservative lift.
    lean: MECHANIZED - SG-L4 states old typing preservation under a declared typed injection; SG-L5 states forget-after-lift from the declared retraction.
    evidence:
      - symbol_game_mathematical_spine.md#6-context-extension
      - symbol_game_mathematical_spine.md#7-descent--forgetting--invariants
    structure_added: Embedding, forget comparison, structure delta, and preservation witnesses.
    minimality_scope: Conservativity on the declared old vocabulary.
    remaining_gap: General semantic judgment reflection and conservativity still require a restricted logic or external proof; the mechanized scope is syntax and retraction.

  - id: SG-EXT-002
    title: Relative minimality and incomparable extensions
    status: TESTED-FINITE
    prior_status_2026_10_18: TESTED-FINITE
    status_basis_2026_10_20: "the cited Python module and test file are not found at the pin; source-visible Rust test engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::extension_assessment_is_scoped_bound_and_tie_preserving (not run)"
    evidence_2026_10_20:
      - engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::extension_assessment_is_scoped_bound_and_tie_preserving
    layer: L5
    obstruction: Single-generator deletion minimality does not produce a globally least extension.
    current_structure: R2_EXTENSION_LICENSED separates positive exhaustion from extension; assess_r2_extensions binds a certificate to a declared finite family and returns every tied minimum.
    required_result: Select or refuse among resolvers using an explicit preorder and equivalence; expose a unique candidate only when the complete tied-minimum set has size one.
    counterexample: Two incomparable one-generator resolvers each fail when their sole generator is removed.
    implementation: IMPLEMENTED - mathematical_core.py retains R2_EXTENSION_LICENSED as permission to assess, never an automatic lift, and retains all tied minima.
    test: TESTED - test_symbol_game_mathematical_core.py covers declared-order tied minima, certificate binding, R1 refusal, and refusal of a global-least claim.
    lean: OPEN - requires a chosen preorder before a leastness theorem can be stated.
    evidence:
      - symbol_game_mathematical_spine.md#64-relative-minimality
      - symbol_game_mathematical_spine.md#fo-02--least-extension
    structure_added: Only the declared comparison regime chosen by an interface.
    minimality_scope: Relative to a finite admitted extension class and preorder.
    remaining_gap: No canonical global order is justified; a formal finite-preorder assessment theorem remains open.

  - id: SG-DDC-001
    title: Exact generic DDC event and replay semantics
    status: TESTED-FINITE
    prior_status_2026_10_18: TESTED-FINITE
    status_basis_2026_10_20: "the cited Python module and test file are not found at the pin; source-visible Rust tests engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::dda_composition_has_identities_associativity_and_boundary_refusals and ::dda_refuses_protected_loss_and_replay_mismatch (not run); SG-L9 Lean statement not found"
    evidence_2026_10_20:
      - engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::dda_composition_has_identities_associativity_and_boundary_refusals
      - engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::dda_refuses_protected_loss_and_replay_mismatch
      - engine/crates_rs/core_symbol_game/src/foundation/dda.rs
    layer: L7
    obstruction: Existing traces are either letter-shaped, cochain-specific, float-valued, or omit generic replay/invariant information.
    current_structure: Bound before/operation/after event with obstruction endpoints, structure delta, invariants, exact operator/registry identity, host replay receipt, and optional parent.
    required_result: Implement exact event formation, verification, parent-chain validation, and typed partial composition.
    counterexample: A hidden carrier change with the same aggregate residual is relabeled as a repair.
    implementation: IMPLEMENTED - dda_core.py supplies exact bound events, operator implementation/revision/registry digests, host/path-bound replay receipts, independent receipt re-verification, parent chains, and partial DDC path composition; raw callable maps fail closed and historical letters remain adapters.
    test: TESTED - test_symbol_game_dda_core.py covers exact fraction replay, unbound and substituted operators, operator/registry revision drift, post-bind code mutation, forged receipts, path mutation, order, parent, float, obstruction-change, and replay mismatch attacks.
    lean: MECHANIZED - SG-L9 states accepted deterministic replay reproduces the declared after-state; richer invariant/loss checks remain executable evidence.
    evidence:
      - symbol_game_mathematical_spine.md#8-dda
      - engine/research/ooutwire_docs/universe_sentinelica/engine/symbol_game/dda_core.py
      - engine/research/ooutwire_docs/universe_sentinelica/_tests_unit/test_symbol_game_dda_core.py
      - engine/research/ooutwire_docs/universe_sentinelica/engine/symbol_game/obstruction.py
    structure_added: Proof-relevant transition history only.
    minimality_scope: Irreducible information, allowing content-addressed references instead of duplicate fields.
    remaining_gap: Operator purity is not proved, arbitrary invariant projections are not re-executed, nondeterministic or external-world replay remains operation-specific, and legacy DDC callers still require migration.

  - id: SG-PKT-001
    title: Four-field packet kernel
    status: TESTED-FINITE
    prior_status_2026_10_18: TESTED-FINITE
    status_basis_2026_10_20: "the cited Python module and test file are not found at the pin; source-visible Rust tests engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::packet_identity_binds_all_four_fields_and_normalizes_object_order and ::packet_id_matches_python_canonical_golden_vector (not run); SG-L6 Lean statement not found"
    evidence_2026_10_20:
      - engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::packet_identity_binds_all_four_fields_and_normalizes_object_order
      - engine/crates_rs/core_symbol_game/src/foundation/packet.rs
    layer: L8
    obstruction: The current common envelope forces consequential fields into unrelated interfaces.
    current_structure: contract_id, task_id, payload, and optional parent_id; packet ID is derived.
    required_result: Land the minimal kernel and adapt existing heavy envelopes as interface fibers.
    counterexample: Removing contract, task, payload, or descendant parent collapses a protected distinction.
    implementation: IMPLEMENTED - packet_kernel.py supplies the four-field kernel, strict decoding, and domain-separated identity alongside the legacy envelope.
    test: TESTED - test_symbol_game_packet_kernel.py binds contract, task, payload, and parent and attacks missing, duplicate, unknown, tampered, reordered, and sibling fields.
    lean: MECHANIZED - SG-L6 states deterministic identity under explicit domain, canonical encoder, and hash inputs without injectivity.
    evidence:
      - symbol_game_mathematical_spine.md#9-packet-kernel
      - engine/research/ooutwire_docs/universe_sentinelica/engine/symbol_game/packets.py
    structure_added: Finite transport binding, not Symbol Game ontology.
    minimality_scope: Common information shared by every admitted packet fiber.
    remaining_gap: Live PacketEnvelopeV2 remains a heavy consequential shape and callers need compatibility migration.

  - id: SG-EQ-001
    title: Separate packet equality relations and congruence gate
    status: TESTED-FINITE
    prior_status_2026_10_18: TESTED-FINITE
    status_basis_2026_10_20: "the cited Python module and test file are not found at the pin; source-visible Rust test engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::semantic_comparison_requires_an_explicit_projection (not run); SG-L8 Lean statement not found"
    evidence_2026_10_20:
      - engine/crates_rs/tests/core_symbol_game/foundation_contract.rs::semantic_comparison_requires_an_explicit_projection
    layer: L8
    obstruction: Byte, structural, semantic, result, replay, obstruction, and provenance equality are conflated.
    current_structure: Contract-indexed relations with Unknown and Refused outcomes.
    required_result: Implement distinct comparators and permit quotienting only after equivalence and congruence proofs.
    counterexample: Parity identifies 0 and 2 while the context equals-zero separates them.
    implementation: IMPLEMENTED - equivalence.py separates byte, structural, semantic, proposal, result, replay, obstruction, and provenance relations and finite congruence receipts.
    test: TESTED - test_symbol_game_packet_kernel.py covers field order, declared projection, proposal/provenance separation, and a semantic non-congruence counterexample.
    lean: MECHANIZED - SG-L8 states identity and declared semantic projection agree when both wire values decode to the same kernel.
    evidence:
      - symbol_game_mathematical_spine.md#10-packet-identity-and-equivalence
    structure_added: Declared family semantics only.
    minimality_scope: Each relation is no stronger than its declared projection or denotation.
    remaining_gap: Semantic equivalence remains unavailable for generic prose and no general congruence proof exists.

  - id: SG-COMP-001
    title: Typed partial packet and DDC composition
    status: OPEN
    prior_status_2026_10_18: TESTED-FINITE
    status_basis_2026_10_20: "the cited Python module and test file are not found at the pin; no packet-composition test was found in engine/crates_rs/tests/core_symbol_game/foundation_contract.rs; SG-L7 Lean statement not found"
    layer: L7-L8
    obstruction: Untyped composition can splice tasks, sources, contexts, witnesses, or loss ledgers.
    current_structure: Bound-state objects, matching typed transformations, virtual identities, and sequential replay.
    required_result: Implement refusal conditions, canonical flat traces, loss transport, and identity/associativity tests.
    counterexample: Two adjacent records have different intermediate source states but identical labels.
    implementation: IMPLEMENTED - packet_composition.py returns a typed composition or specific refusal with flat traces and loss transport.
    test: TESTED - test_symbol_game_packet_composition.py covers identity, associativity, endpoint/task/source mismatch, protected loss, parent replacement, witness conflict, replay, and parallel disagreement.
    lean: MECHANIZED - SG-L7 states task/source/contract boundary preservation and conditional associativity for matching transitions.
    evidence:
      - symbol_game_mathematical_spine.md#11-packet-composition
    structure_added: No higher cells; only typed 1-transition composition.
    minimality_scope: Deterministic fibers with exact endpoint matching.
    remaining_gap: Raw event-hash provenance and general lossy composition are not strictly associative without canonical flattening and explicit loss algebra.

  - id: SG-FIB-001
    title: Ephemeral, structured, and consequential interface fibers
    status: OPEN
    prior_status_2026_10_18: TESTED-FINITE
    status_basis_2026_10_20: "the cited Python module and test file are not found at the pin"
    layer: L9-L10
    obstruction: Ordinary conversation inherits sprint ceremony while consequential actions can be admitted by weak chat contracts.
    current_structure: Three capability/effect-indexed refinements over the common kernel.
    required_result: Implement strict required/optional/forbidden fields and descent for each fiber.
    counterexample: The same text delete tmp is harmless in read-only chat and consequential in a tool-enabled session.
    implementation: IMPLEMENTED - interfaces.py supplies strict chat, mathematical evidence, canonical math-subject digests, receiver-selected proof-verifier registries, fail-closed untrusted or subject-substituted PROVED downgrade, code proposal/result, capability, gate, and replay contracts over the kernel.
    test: TESTED - test_symbol_game_interfaces_and_regime.py covers chat ceremony rejection, mathematical evidence scope, numeric-proof refusal, forged verifier/digest/artifact/revision/admission attacks, theorem/assumption/context substitution, rejecting verifier callbacks, and code mutation bindings.
    lean: Not required for initial schema separation; later prove descent preserves the kernel.
    evidence:
      - symbol_game_mathematical_spine.md#12-interface-fibers--packet-families
      - symbol_game_mathematical_spine.md#13-llm-chat-contract
      - symbol_game_mathematical_spine.md#14-sprintcode-contract
      - engine/research/ooutwire_docs/universe_sentinelica/engine/symbol_game/interfaces.py
      - engine/research/ooutwire_docs/universe_sentinelica/_tests_unit/test_symbol_game_interfaces_and_regime.py
    structure_added: Interface policy only.
    minimality_scope: Relative to declared capabilities and external effects.
    remaining_gap: Proof status remains verifier-relative to a receiver-selected trusted registry, consequence classification still cannot be inferred from prose, and legacy packet families require adapters.

  - id: SG-PIPE-001
    title: Capability-indexed Pareto packet lifecycle
    status: OPEN
    prior_status_2026_10_18: TESTED-FINITE
    status_basis_2026_10_20: "the cited Python module and test file are not found at the pin"
    layer: L9-L10
    obstruction: Historical five-, eight-, and twelve-stage pipelines are treated as general despite redundant or missing trust boundaries.
    current_structure: Bind, optional untrusted propose, combined check/result, and optional atomic apply.
    required_result: Compare pipelines over the interface matrix using invariant coverage, hostile-case coverage, and a componentwise cost vector.
    counterexample: A one-transition chat and a source-mutating code sprint cannot share the same minimal lifecycle.
    implementation: IMPLEMENTED - packet_regime.py supplies capability-indexed benchmarks, assessment, Pareto minima, matrix construction, and stage-deletion analysis.
    test: TESTED - test_symbol_game_interfaces_and_regime.py covers interface-dependent minima, incomparable Pareto ties, and redundant legacy-stage deletion.
    lean: Not required for empirical selection; a finite Pareto definition may be formalized later.
    evidence:
      - symbol_game_mathematical_spine.md#123-minimal-lifecycle
      - engine/research/ooutwire_docs/universe_sentinelica/engine/symbol_game/packet_regime.py
      - symbol_game_source_of_truth_matrix.md#8-historical-archived-recovered-and-untracked-material
    structure_added: No fixed stage count.
    minimality_scope: Pareto minimality relative to one interface, invariant set, hostile corpus, and cost vector.
    remaining_gap: Results remain relative to the declared benchmark corpus and cost vector; broader empirical matrices are still needed.

  - id: SG-LEAN-000
    title: Registered SG-L0 through SG-L10 formal target
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "symbol_game_foundation.lean and the cited engine/lean4 paths are not found at the pin; no SG-L declaration exists in any .lean file"
    layer: Formal
    obstruction: Existing Lean is split between active specialized ontology targets and an unregistered broken ER007 aggregate.
    current_structure: SymbolGameFoundation is registered, imports no broken ER007 aggregate, and its SG-L0 through SG-L10 source compiles through the repository Lake/Mathlib environment.
    required_result: Register one standalone SymbolGameFoundation library, build it, scan for sorry/admit/axiom/unsafe, and record #print axioms for every SG-L theorem.
    counterexample: A file containing theorem text but unreachable from Lake does not establish mechanization.
    implementation: IMPLEMENTED - standalone symbol_game_foundation.lean and the SymbolGameFoundation lakefile entry are present without touching the broken ER007 aggregate.
    test: MECHANIZED - direct Lake-environment compile passes; source scan has no sorry/admit/declared axiom/opaque/unsafe/noncomputable; every SG-L theorem emits a #print axioms receipt.
    lean: MECHANIZED - SG-L6 and SG-L8 are axiom-free; the other named theorems use only propext, Quot.sound, and for SG-L2/SG-L3 Classical.choice; no sorryAx.
    evidence:
      - engine/lean4/lakefile.lean
      - engine/lean4/ooutwire_ontology/oesos_math_spine.lean
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: A formal model only; no runtime authority.
    minimality_scope: Small standalone target importing no broken ER007 aggregate.
    remaining_gap: Future CI should run the registered target from a prepared cache; broader semantic claims remain outside the exact theorem scopes.

  - id: SG-HIGH-001
    title: Evidence gate for homology and higher coherence
    status: OPEN
    layer: L7+
    obstruction: Advanced structures are named before a carrier, comparator, or real path disagreement exists.
    current_structure: Generic typed 1-transitions and an admission rule for higher cells.
    required_result: Supply one replayable parallel-path or local/global disagreement before adding a higher structure.
    counterexample: Two paths share endpoints but have no declared comparator, so no defect is defined.
    implementation: PENDING - no generic higher-coherence runtime should land first.
    test: TARGET only after a concrete disagreement fixture exists.
    lean: OPEN - formalize the concrete fixture, not a speculative hierarchy.
    evidence:
      - symbol_game_mathematical_spine.md#17-homologicalcategorical-interpretation
      - symbol_game_mathematical_spine.md#18-higher-coherence
    structure_added: none until the obstruction demands it
    minimality_scope: One dimension is added only for genuinely parallel lower-dimensional data.
    remaining_gap: No generic core fixture presently demands a 2-cell.

  - id: SG-LEAN-L0
    title: SG-L0 graph non-determination
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin (a prose proof exists in 01_primitive_difference_and_oesos_laws.md)"
    layer: Formal/L0
    obstruction: Current primitive structures already declare carrier and ZeroRel data.
    current_structure: Bare Python representation plus a Lean theorem binding a nullary witness to two unequal declared orientations.
    required_result: Mechanize two graph expansions with the same bare Primitive Difference reduct and different edge relations.
    counterexample: Empty edge relation versus one Bool loop.
    implementation: IMPLEMENTED - mathematical_core.py keeps PrimitiveDifference free of endpoint and graph fields.
    test: TESTED-FINITE - test_symbol_game_mathematical_core.py constructs it on Unit without endpoint imports.
    lean: MECHANIZED - SG_L0_graph_underdetermination_countermodel; #print axioms reports propext only.
    evidence:
      - symbol_game_mathematical_spine.md#12-non-entailments
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: Graph structure exists only inside the countermodel expansions.
    minimality_scope: Non-determination; it does not show that no graph can be constructed.
    remaining_gap: The theorem establishes non-determination, not a canonical arity; FO-01 remains open.

  - id: SG-LEAN-L1
    title: SG-L1 R1 priority
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin (a prose proof exists in 01_primitive_difference_and_oesos_laws.md)"
    layer: Formal/L2
    obstruction: Existing R2 licensing checks an Exhausted constructor but does not prove operational R1 priority.
    current_structure: Exact finite repair context, complete coverage certificate, and R1/R2-license decision.
    required_result: Prove that existence of an admitted resolving repair excludes an Extend decision.
    counterexample: Resolver and lift candidate coexist.
    implementation: IMPLEMENTED - mathematical_core.py gives R1 precedence and keeps R2 licensing separate from extension assessment.
    test: TESTED-FINITE - zero-obstruction repair and forced-lift refusal in test_symbol_game_mathematical_core.py.
    lean: MECHANIZED - SG_L1_R1_has_priority_over_R2; standard propext and Quot.sound only.
    evidence:
      - engine/lean4/ooutwire_ontology/oesos_math_spine.lean
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: none
    minimality_scope: Priority only.
    remaining_gap: Repair tie policy and selector uniqueness remain interface-declared.

  - id: SG-LEAN-L2
    title: SG-L2 exhaustion is stronger than empty output
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin"
    layer: Formal/L4
    obstruction: Exhausted is currently a nullary outcome rather than a coverage witness.
    current_structure: Exact Python coverage certificate plus Lean finite coverage data and singleton omission counterexample.
    required_result: Define structural exhaustion and prove an empty observation list does not imply it.
    counterexample: One allowed resolving repair and no observed attempts.
    implementation: IMPLEMENTED - mathematical_core.py certificate binds the declared source, context, candidate order, evaluations, and minimum.
    test: TESTED-FINITE - omission, reorder, invented-value, empty-space, and unverifiable-claim cases in test_symbol_game_mathematical_core.py.
    lean: MECHANIZED - SG_L2_empty_observation_counterexample; standard propext, Classical.choice, and Quot.sound only.
    evidence:
      - symbol_game_mathematical_spine.md#53-empty-search-counterexample
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: Coverage witness.
    minimality_scope: Declared finite repair universe.
    remaining_gap: Infinite or external repair search still requires a completeness theorem.

  - id: SG-LEAN-L3
    title: SG-L3 fixed-signature generation is not extension
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin"
    layer: Formal/L3
    obstruction: Term growth is confused with signature/context growth.
    current_structure: Active theorem in oesos_math_spine.lean and the standalone generic foundation target.
    required_result: Preserve the theorem and connect its definitions to the generic foundation target.
    counterexample: More nested terms with unchanged constructors.
    implementation: Runtime must not increment context depth for term creation.
    test: TESTED-FINITE - fixed-signature term generation leaves context identity unchanged in test_symbol_game_mathematical_core.py.
    lean: MECHANIZED - SG_L3_fixed_signature_generation_is_not_extension plus the active OoutwireOntology specialization.
    evidence:
      - engine/lean4/ooutwire_ontology/oesos_math_spine.lean
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: none
    minimality_scope: The exact fixed-signature model in the active theorem.
    remaining_gap: None at the exact fixed-signature theorem scope.

  - id: SG-LEAN-L4
    title: SG-L4 conservative extension preserves old judgments
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin"
    layer: Formal/L5
    obstruction: Existing lift structures do not carry a general old-language reflection law.
    current_structure: Declared typed signature injection with a mechanized old-typing preservation theorem.
    required_result: Prove old well-typed expressions remain well typed after the declared injection; keep general semantic reflection as a separate open obligation.
    counterexample: Extension resolves by changing an old theorem.
    implementation: IMPLEMENTED - mathematical_core.py binds explicit lift, forget, preservation, and admission witnesses.
    test: TESTED-FINITE - conservative and nonconservative fixtures in test_symbol_game_mathematical_core.py.
    lean: MECHANIZED - SG_L4_conservative_extension_preserves_old_typing; standard propext and Quot.sound only.
    evidence:
      - symbol_game_mathematical_spine.md#63-conservativity
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: Conservative embedding record.
    minimality_scope: Declared old vocabulary.
    remaining_gap: General semantic judgment reflection remains FRONTIER_OBSTRUCTION FO-11.

  - id: SG-LEAN-L5
    title: SG-L5 forget after lift
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin"
    layer: Formal/L6
    obstruction: Hard-coded example strings do not establish a general retraction.
    current_structure: Declared partial forget map and retraction law with a recursive term theorem.
    required_result: Prove U(iota(x)) = x for every old object.
    counterexample: A lift renames an old object and forget returns the renamed value.
    implementation: IMPLEMENTED - mathematical_core.py validates the lift/forget round trip on the declared old image.
    test: TESTED-FINITE - conservative and nonconservative lift fixtures in test_symbol_game_mathematical_core.py.
    lean: MECHANIZED - SG_L5_forget_after_lift_is_identity; standard propext and Quot.sound only.
    evidence:
      - symbol_game_mathematical_spine.md#71-forget-after-lift
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: Partial forget map defined on the old image.
    minimality_scope: Old embedded subobject only.
    remaining_gap: None on terms in the declared old image; no claim is made for genuinely new terms.

  - id: SG-LEAN-L6
    title: SG-L6 deterministic packet identity
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin"
    layer: Formal/L8
    obstruction: Runtime canonicalization tests do not constitute a Lean theorem about the generic kernel.
    current_structure: Python/Rust golden parity plus an abstract Lean derivation with explicit domain tag, canonical encoder, and hash.
    required_result: Prove abstract canonical-encoding determinism without claiming hash injectivity.
    counterexample: A normalizer/version change without a changed contract domain.
    implementation: IMPLEMENTED - packet_kernel.py uses a strict four-field kernel and domain-separated canonical identity.
    test: TESTED-FINITE - field binding, field order, duplicate, unknown, missing, tampered, task, contract, and parent attacks in test_symbol_game_packet_kernel.py plus Rust host vectors.
    lean: MECHANIZED - SG_L6_packet_id_is_deterministic; #print axioms is empty.
    evidence:
      - engine/research/ooutwire_docs/universe_sentinelica/engine/symbol_game/canonical.py
      - engine/crates/core_symbol_game/tests/host_contract.rs
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: none
    minimality_scope: Determinism only; no collision-freedom theorem.
    remaining_gap: No hash injectivity or collision-freedom is claimed.

  - id: SG-LEAN-L7
    title: SG-L7 composition preserves binding
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin"
    layer: Formal/L7-L8
    obstruction: No generic task/source-bound transition composition theorem exists.
    current_structure: Exact partial Python/Rust implementation plus a Lean task/source/contract-bound transition composition.
    required_result: Prove matching composition retains task/source and protected-invariant bindings.
    counterexample: Mismatched intermediate source state.
    implementation: IMPLEMENTED - packet_composition.py provides typed partial composition, refusals, flat traces, and loss transport.
    test: TESTED-FINITE - identity, associativity, mismatch, witness, loss, parent, replay, and parallel-disagreement cases in test_symbol_game_packet_composition.py.
    lean: MECHANIZED - SG_L7_matching_composition_preserves_task_source_binding and conditional associativity; standard axioms only.
    evidence:
      - symbol_game_mathematical_spine.md#11-packet-composition
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: Typed transition record.
    minimality_scope: Matching deterministic fibers.
    remaining_gap: General lossy provenance composition still requires an explicit loss algebra and canonical flattening.

  - id: SG-LEAN-L8
    title: SG-L8 equivalent serialization preserves identity
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin"
    layer: Formal/L8
    obstruction: Field-order invariance is runtime evidence, not yet tied to a formal decoder/kernel model.
    current_structure: Strict four-field decoders, Python/Rust golden vector, and a Lean codec/kernel theorem.
    required_result: Prove that two wire values decoding to the same kernel yield the same derived identity.
    counterexample: Same map fields in a different wire order.
    implementation: IMPLEMENTED - packet_kernel.py strict decoder rejects duplicates, unknowns, missing fields, and tampering and derives identity from the decoded kernel.
    test: TESTED-FINITE - generic field-order/structural-identity and malformed transport vectors in test_symbol_game_packet_kernel.py.
    lean: MECHANIZED - SG_L8_equivalent_serialization_preserves_semantic_identity; #print axioms is empty.
    evidence:
      - engine/research/ooutwire_docs/universe_sentinelica/engine/symbol_game/canonical.py
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: Decoder semantics.
    minimality_scope: Wire forms accepted by one declared contract.
    remaining_gap: Cross-language parity is a finite golden receipt; the theorem is abstract over one declared decoder and does not prove parser equivalence.

  - id: SG-LEAN-L9
    title: SG-L9 accepted DDC replay reproduces after-state
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin"
    layer: Formal/L7
    obstruction: Narrow OESOS replay is tested, but no generic DDC verifier-soundness theorem exists.
    current_structure: Exact registry-bound generic Python replay, specialized exact Rust replay, and a deterministic accepted-replay Lean theorem.
    required_result: Generalize to verify(event) = true implies replay(event) = some(event.after).
    counterexample: Claimed after-state differs from deterministic replay.
    implementation: IMPLEMENTED - dda_core.py supplies registry-, implementation-, revision-, path-, and host-bound exact finite replay plus independent receipt verification; the narrow live Rust host supplies a separate specialized path.
    test: TESTED-FINITE - test_symbol_game_dda_core.py covers replay, registry substitution, code/revision drift, path mutation, and forged-receipt attacks; core_symbol_game host contract covers the narrow cross-language host.
    lean: MECHANIZED - SG_L9_accepted_replay_reproduces_after; standard propext and Quot.sound only.
    evidence:
      - engine/crates/core_symbol_game/src/host.rs
      - engine/crates/core_symbol_game/tests/host_contract.rs
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: No new ontology; replay evidence only.
    minimality_scope: Current exact Python registry-bound path and Prime/OESOS Rust laboratory fixture.
    remaining_gap: Operator purity and invariant-projection replay are not proved; nondeterministic and external-world replay remain operation-specific.

  - id: SG-LEAN-L10
    title: SG-L10 declared incidence gives boundary squared zero
    status: OPEN
    prior_status_2026_10_18: MECHANIZED
    status_basis_2026_10_20: "the cited Lean file and the named SG-L theorem are not found in any .lean file at the pin"
    layer: Formal/specialized
    obstruction: A specialized cochain theorem can be misreported as generic Primitive Difference structure.
    current_structure: Exact triangle incidence theorems in OoutwireOntology and SymbolGameFoundation plus a declared generic cochain law.
    required_result: Reuse the theorem only inside a declared cochain fiber and record its axiom set.
    counterexample: A generic packet with no carrier or incidence maps cannot state d-next composed with d equals zero.
    implementation: Specialized exact family only.
    test: Existing exact finite cochain fixtures; generic packetization does not inherit the result.
    lean: MECHANIZED - SG_L10_triangle_incidence_nilpotency and the active OoutwireOntology triangle theorem.
    evidence:
      - engine/lean4/ooutwire_ontology/oesos_math_spine.lean
      - engine/lean4/shared_kernel/finite_cochain_complex.lean
      - engine/lean4/research_programs/008_engine_runtime/000_symbol_game/symbol_game_foundation.lean
    structure_added: Declared coefficient and incidence structure in the specialized fiber.
    minimality_scope: Exact declared triangle/cochain realization.
    remaining_gap: None at the specialized theorem scope; generic applicability is intentionally refused.

  - id: SG-FO-01
    title: Frontier - primitive arity
    status: OPEN
    layer: Frontier/L0-L1
    obstruction: L0 does not select nullary, binary, or higher-arity representation.
    current_structure: Bare marker plus optional interface representations.
    required_result: Choose an explicit arity/representation axiom per interface.
    counterexample: Nullary marker and binary NonSame models share the same reduct.
    implementation: Keep representation outside the bare foundation type.
    test: Cross-representation non-collapse fixtures.
    lean: SG-L0 countermodel.
    evidence: [symbol_game_mathematical_spine.md#fo-01--primitive-arity]
    structure_added: Interface arity only.
    minimality_scope: None is globally canonical.
    remaining_gap: Human/interface choice.

  - id: SG-FO-02
    title: Frontier - least extension
    status: OPEN
    layer: Frontier/L5
    obstruction: Incomparable minimal resolvers need not have a least member.
    current_structure: Relative minimality definition.
    required_result: Declare a preorder/equivalence or retain an ambiguity terminal.
    counterexample: Two incomparable one-generator resolvers.
    implementation: AmbiguousMinimalExtensions refusal/hold.
    test: Incomparable-minima fixture.
    lean: Formalize only after the preorder is selected.
    evidence: [symbol_game_mathematical_spine.md#fo-02--least-extension]
    structure_added: Declared comparison regime only.
    minimality_scope: Relative.
    remaining_gap: No canonical preorder.

  - id: SG-FO-03
    title: Frontier - infinite exhaustion
    status: OPEN
    layer: Frontier/L4
    obstruction: A finite failed prefix does not establish an unbounded universally quantified negative.
    current_structure: Finite coverage or imported completeness proof.
    required_result: Provide a bound, decidability theorem, or oracle receipt.
    counterexample: First successful natural-number-indexed repair follows the searched prefix.
    implementation: Route incomplete searches to Unknown.
    test: Prefix-extension attacks.
    lean: Optional theorem for each bounded family.
    evidence: [symbol_game_mathematical_spine.md#fo-03--infinite-exhaustion]
    structure_added: None without proof.
    minimality_scope: Finite or theorem-bounded search only.
    remaining_gap: Infinite completeness.

  - id: SG-FO-04
    title: Frontier - semantic equivalence
    status: OPEN
    layer: Frontier/L8
    obstruction: Bytes have no context-free denotation valid in every context.
    current_structure: Contract-indexed partial denotation.
    required_result: Declare semantics and equivalence per family.
    counterexample: Value one under metre and currency contracts.
    implementation: Return Unknown or Refused without a comparator.
    test: Cross-contract alias attacks.
    lean: Family-specific only.
    evidence: [symbol_game_mathematical_spine.md#fo-04--semantic-equivalence]
    structure_added: Declared semantics only.
    minimality_scope: Contract-relative.
    remaining_gap: Generic prose semantics.

  - id: SG-FO-05
    title: Frontier - congruence
    status: OPEN
    layer: Frontier/L8
    obstruction: Equivalence may not survive admitted transformations.
    current_structure: Explicit congruence gate before quotient composition.
    required_result: Prove preservation for every allowed transformation.
    counterexample: Parity versus the equals-zero context.
    implementation: Do not quotient until the gate passes.
    test: Context-separation attacks.
    lean: Family-specific congruence theorem.
    evidence: [symbol_game_mathematical_spine.md#fo-05--congruence]
    structure_added: Congruence proof only.
    minimality_scope: Declared operation family.
    remaining_gap: No general congruence.

  - id: SG-FO-06
    title: Frontier - nondeterministic replay
    status: OPEN
    layer: Frontier/L7-L10
    obstruction: Ambient entropy or external state breaks exact replay.
    current_structure: Exact replay or explicitly weaker observational receipt.
    required_result: Freeze environment/entropy or declare a non-exact semantics.
    counterexample: One-bit random operation.
    implementation: Refuse deterministic replay claims when inputs are incomplete.
    test: Clock, RNG, environment, and network mutation attacks.
    lean: Exact deterministic model only.
    evidence: [symbol_game_mathematical_spine.md#fo-06--nondeterministic-replay]
    structure_added: Frozen environment or approximation model.
    minimality_scope: Operation-specific.
    remaining_gap: External-world reproducibility.

  - id: SG-FO-07
    title: Frontier - loss composition
    status: OPEN
    layer: Frontier/L6-L8
    obstruction: Composite loss needs a distinction carrier and transport.
    current_structure: Refusal when loss cannot be pulled back or touches protection.
    required_result: Define the loss universe and pullback law.
    counterexample: Sequential projections forget the right bit and then the left bit.
    implementation: Typed loss-composition refusal.
    test: Independent-loss and protected-loss attacks.
    lean: Optional family-specific law.
    evidence: [symbol_game_mathematical_spine.md#fo-07--loss-composition]
    structure_added: Loss carrier and pullback only.
    minimality_scope: Declared lossy family.
    remaining_gap: No generic loss algebra.

  - id: SG-FO-08
    title: Frontier - strict provenance associativity
    status: OPEN
    layer: Frontier/L7-L8
    obstruction: Nested composite hashes depend on parenthesization.
    current_structure: Semantic associativity plus proposed flat canonical trace.
    required_result: Choose a flat normal form, Merkle associator, or replay quotient.
    counterexample: ((f,g),h) and (f,(g,h)).
    implementation: Canonical flattening before composite ID derivation.
    test: Parenthesization golden vectors.
    lean: Prove semantic law and normalizer correctness separately.
    evidence: [symbol_game_mathematical_spine.md#fo-08--strict-provenance-associativity]
    structure_added: Canonical trace representation only.
    minimality_scope: Three or more composable events.
    remaining_gap: Representation choice.

  - id: SG-FO-09
    title: Frontier - interface consequence
    status: OPEN
    layer: Frontier/L9-L10
    obstruction: Request text does not determine external effect.
    current_structure: Capability/effect-indexed fibers.
    required_result: Bind an interface capability manifest.
    counterexample: Delete tmp in read-only chat and in a tool-enabled agent.
    implementation: Consequence selection occurs before packet-family admission.
    test: Same-text/different-capability matrix.
    lean: Not required for policy choice.
    evidence: [symbol_game_mathematical_spine.md#fo-09--interface-consequence]
    structure_added: Interface effect policy.
    minimality_scope: Deployment-relative.
    remaining_gap: External capability declaration.

  - id: SG-FO-10
    title: Frontier - numeric obstruction
    status: OPEN
    layer: Frontier/L3
    obstruction: Primitive Difference supplies no scalar domain or norm.
    current_structure: Exact finite failed-obligation map.
    required_result: Declare coefficient, weights, norm, and tolerance only in specialized contexts.
    counterexample: One failure set receives two incompatible weight functions.
    implementation: Generic core remains non-numeric; exact rationals preferred when specialized.
    test: Same-obligations/different-weights fixture.
    lean: Specialized algebra only.
    evidence: [symbol_game_mathematical_spine.md#fo-10--numeric-obstruction]
    structure_added: Interface mathematical domain.
    minimality_scope: Context-relative.
    remaining_gap: No canonical norm.

  - id: SG-FO-11
    title: Frontier - conservativity decision
    status: OPEN
    layer: Frontier/L5-L6
    obstruction: Arbitrary old-language conservativity may lack a finite local decider.
    current_structure: Restricted finite proof or external theorem route.
    required_result: Restrict the logic or attach an imported proof certificate.
    counterexample: Old-language impact delegated to an unavailable proof theory.
    implementation: Refuse admission when reflection is unproved.
    test: Missing-oracle and false-preservation attacks.
    lean: Prove for each restricted extension model.
    evidence: [symbol_game_mathematical_spine.md#fo-11--conservativity-decision]
    structure_added: Proof theory or oracle receipt.
    minimality_scope: Declared old vocabulary and logic.
    remaining_gap: General semantic conservativity.

  - id: SG-FO-12
    title: Frontier - higher coherence
    status: OPEN
    layer: Frontier/L7+
    obstruction: No higher cell is justified without a concrete comparable path disagreement.
    current_structure: Typed one-transitions and an admission rule.
    required_result: Supply a replayable parallel-path or local/global defect and its comparator.
    counterexample: Two paths share endpoints but have no comparator, so no defect exists.
    implementation: Do not add a generic 2-category first.
    test: PENDING until a concrete fixture exists.
    lean: Formalize the fixture before the abstraction.
    evidence: [symbol_game_mathematical_spine.md#fo-12--higher-coherence]
    structure_added: None yet.
    minimality_scope: Dimension follows observed coherence obstruction.
    remaining_gap: No current generic fixture demands higher structure.

  - id: SG-EIS-001
    title: Thymus screening soundness (Lemma C and the OEEIS self-panel gate)
    status: OPEN
    layer: OEEIS/Thymus
    obstruction: The self-panel zero-false-positive theorem and Lemma C (015_pfp/003 Appendix A.4, ledger P3-22) had prose proofs and a finite Python check only; no Lean statement existed.
    current_structure: Bool-valued screened predicate P and executed predicate E over a universe U; panels as lists; admits, fires, soundFor, neverRejectsHarmless; thymusAdmit and falsePositives for E = P = d.
    required_result: Soundness for every panel exactly when E implies P; no rejection of harmless rules for every panel exactly when P implies E; both exactly when E = P; an admitted detector has zero false positives on the sealed panel.
    counterexample: Two-record universe, screened predicate constantly false, executed predicate true on the record without a witness field; the singleton panel admits the rule and the rule fires (control_not_sound).
    implementation: Not applicable; the runtime thymus binds the executed matcher since commit fdc0035a8 (P3-25).
    test: TESTED-FINITE - 015_pfp/003 test_two_signals_one_detector.py, 4,096 predicate pairs and 63 panels on a six-element universe (deposit, not rerun here).
    lean: PROPOSED_LEAN - lean4/ThymusScreening.lean, Lean 4.34.0, exit 0, every cited theorem prints no axioms; status upgrade to MECHANIZED is the author's decision.
    evidence:
      - lean4/ThymusScreening.lean
      - docs/thymus_screening_note.md
      - math_epistemic_immune_system_and_negative_selection.md#22-autoimmune-zero-false-positive-theorem
    structure_added: none beyond Bool predicates and List panels.
    minimality_scope: Panel-relative; quantifies over members of finite panels only.
    remaining_gap: Nothing about panel coverage, false suppression outside the panel, or the mean FPR as a rational; the count is zero, the mean follows for nonempty panels.

<!-- source: 08_dynamics_and_adjunction_boundaries.md -->

# 08. Engine Dynamics & Adjunction Boundaries

**AuthorityEffect:** None.
**Classification:** Exploratory Theory / Operator Dynamics.
**Status:** [EXPLORATORY / CONJECTURE-GRADE].

> **Status Caveat:** Operator genesis from a lift $\dashv$ forget adjunction (unit $\eta$, counit $\varepsilon$) is CONJECTURED, not proved. Only SINGLE-STEP transport invariance is described as Lean-certified (`GTMUR-T07`, $q_F=0 \iff \text{certificate}$). *(Source check 2026-10-20 at `c419cc6beb`: the identifier `GTMUR-T07` does not occur in any `.lean` file; it appears only in the encyclopedia generator `.agents/skills/panep-math-and-physics-prof/regen_encyclopedia.py` and one atlas prompt. Treat the Lean certification as unverified until a named Lean declaration is cited. The "canonical math spine §III.6" is not a file in this folder.)* Round-trip / composite ($\text{lift} \circ \text{forget}$) conservation rests on the conjectured adjunction. Do not cite this file as proved authority. See canonical math spine §III.6.

---

## 1. The Generating Mechanism: Operators from Adjunction Boundaries

### 1.1 The Tower as a Sequence of Adjunctions

The Core tower is structured as:

$$
\Omega_\partial \xrightarrow{i_0} \Omega_{\mathbb{A}} \xrightarrow{i_1} \Omega_\chi \xrightarrow{i_2} \Omega_{\mathfrak{O}} \xrightarrow{i_3} \Omega_\kappa \xrightarrow{i_4} \Omega_{\Lambda\Omega}
$$

Each transition $i_k$ has a forgetful direction $U_k$. The pair $(i_k, U_k)$ forms an adjunction:

| Component | Formula | Operational Meaning |
|---|---|---|
| **Unit** $\eta$ | $\eta_X : X \to U(F(X))$ | Measures what is lost by round-tripping through the higher layer. |
| **Counit** $\varepsilon$ | $\varepsilon_Y : F(U(Y)) \to Y$ | Measures what is redundant in the higher layer's view. |

---

## 2. Derivation of the Five Operator Classes (E/I/C/R/M)

From the adjunction unit $\eta$ and counit $\varepsilon$, the five operator classes arise naturally:

1. **Expansion ($E$):** $\operatorname{ker}(\eta_X) \neq 0$ (this and the conditions below presuppose additive categories, in which kernels and images exist; the tower is not shown to be one). The lower representation cannot express the newly witnessed structure; dimensionality or carrier size must expand.
2. **Internal Permutation ($I$):** $\eta_X$ is an isomorphism on carrier volume, but coordinate orientation changes.
3. **Boundary Contraction ($C$):** $\operatorname{im}(\varepsilon_Y) \subset Y$. Redundant boundary faces or cochains are collapsed.
4. **Redundancy Elimination ($R$):** Quotienting out duplicate identical semantic payloads while preserving topological connectivity.
5. **Stationary Refusal ($M$):** Obstruction is unresolvable within the current algebraic carrier budget without violating conservation laws.

<!-- source: 08_math_transfer_operators_periodic_orbits_and_zeta.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Chapter 08: Transfer Operators, Primitive Periodic Orbits, and Dynamical Zeta'
kind: mathematical-reference
audience:
- researchers
- dynamical-systems-theorists
- spectral-analysts
- coding-agents
status: active
maturity: canonical
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - debruijn_transition_graph
    - transition_adjacency_matrix
    - topological_entropy
    - artin_mazur_dynamical_zeta
    - primitive_periodic_orbit
  prose_theorems:
    - debruijn_spectral_decomposition
    - dynamical_zeta_determinant_identity
    - primitive_orbit_euler_product
    - mobius_primitive_orbit_count
  lean_theorems: []
  finite_computations:
    - binary_shift_zeta_pole_computation
    - primitive_orbit_counts_n1_to_n5
  declared_policies: []
  applications: []
  open_conjectures: []
coefficient_domain: "ℤ / ℚ / ℂ"
runtime_dependency: "Chapter 07 (Filtered Diagrams, Persistence, and Survivor Generating Functions)"
governance_dependency: "None"
---

# Chapter 08: Transfer Operators, Primitive Periodic Orbits, and Dynamical Zeta

**Status:** Canonical Mathematics Specification (Spine Chapter 08)
**Authority:** None. Symbolic dynamics, transfer operators, and discrete spectral theory.

---

## 1. Symbolic Dynamics on the Binary Alphabet

In Chapter 01, we established the minimal two-element carrier $\mathbb{B} = \{0, 1\}$.
Consider all allowable consecutive transitions between these two symbols. This state transition structure is modeled as the 1-step **de Bruijn graph** $B(2, 1)$:

- **States (Vertices):** $\{0, 1\}$
- **Directed Transitions (Edges):** $\{0 \to 0, \; 0 \to 1, \; 1 \to 0, \; 1 \to 1\}$

```text
       (0) <=======> (1)
      /   \         /   \
     \_____/       \_____/
     (loop 0)      (loop 1)
```

> **Distinction Between Dynamic Transitions and Foundational Distinction:**
> The de Bruijn transition graph $B(2, 1)$ explicitly permits self-loops ($0 \to 0$ and $1 \to 1$), representing temporal state persistence across successive dynamical steps. This is mathematically distinct from the formal ground token `<>` (the inert initial boundary) and the primitive difference relation $R_{\mathrm{diff}}$ (or `PrimitiveDifference`) defined in Chapter 01, which is strictly irreflexive ($\neg (x \, R_{\mathrm{diff}} \, x)$, forbidding self-distinction). Dynamical transition $\to_{\mathrm{dyn}}$ and foundational distinction $R_{\mathrm{diff}}$ operate in separate mathematical roles.

---

## 2. The Transition Adjacency Matrix & Topological Entropy

The state transition connectivity is governed by the **adjacency matrix** (or Markov transition operator) $A$:

$$A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$$

*(Note: $A$ is the vertex-to-vertex adjacency/transition matrix of allowable directed edges, not a cochain incidence matrix).*

### 2.1 Spectral Decomposition

The characteristic polynomial of $A$ is:
$$\det(\lambda I - A) = \det \begin{pmatrix} \lambda - 1 & -1 \\ -1 & \lambda - 1 \end{pmatrix} = (\lambda - 1)^2 - 1 = \lambda^2 - 2\lambda = \lambda(\lambda - 2) = 0$$

- **Perron-Frobenius Leading Eigenvalue:** $\lambda_1 = 2$
- **Kernel / Nilpotent Eigenvalue:** $\lambda_2 = 0$

### 2.2 Topological Entropy

The exponential growth rate of closed paths of length $k$ is given by the topological entropy:
$$h_{\mathrm{top}} = \log(\lambda_{\max}) = \log(2)$$
Every step in the unrestricted binary word space doubles the number of available configurations.

---

## 3. The Artin-Mazur Dynamical Zeta Function

In symbolic dynamics, closed loops of length $k$ are counted by the trace of powers of the transition matrix:
$$\operatorname{Tr}(A^k) = \lambda_1^k + \lambda_2^k = 2^k + 0^k = 2^k$$

The Artin-Mazur dynamical zeta function $\zeta_A(z)$ is defined as the formal exponential generating function of periodic points:

$$\zeta_A(z) := \exp\left( \sum_{k=1}^\infty \frac{z^k}{k} \operatorname{Tr}(A^k) \right)$$

Using the algebraic matrix identity $\exp(\operatorname{Tr}(\log(I - zA)^{-1})) = \frac{1}{\det(I - zA)}$:

$$\zeta_A(z) = \frac{1}{\det(I - zA)} = \frac{1}{1 - 2z}$$

The unique pole occurs at:
$$z_0 = \frac{1}{2} = e^{-h_{\mathrm{top}}}$$

> **Critical Spectral Observation:**
> The rational function $\zeta_A(z) = \frac{1}{1 - 2z}$ has a single simple pole at $z = 1/2$. **It possesses no finite zeros anywhere in the complex plane $\mathbb{C}$**. In discrete symbolic dynamics, dynamical zeta functions characterize periodic orbits through their poles; they do not exhibit non-trivial critical-line zeros.

---

## 4. Primitive Orbits as the Primes of Dynamics

A closed periodic orbit of length $n$ is called **primitive** if it cannot be formed by repeating a shorter cycle of period $d < n$.

Every periodic point $x$ of period $n$ ($\sigma^n(x) = x$) belongs to the orbit of a unique primitive cycle $p$ of minimal period $d \mid n$, traversed $n/d$ times ($p^{n/d}$).

Under the formal free commutative monoid generated by primitive orbits $\mathcal{P}$, the dynamical zeta function factors into an exact **Euler product**:

$$\zeta_A(z) = \prod_{p \in \mathcal{P}} \frac{1}{1 - z^{|p|}}$$

where $\mathcal{P}$ is the set of primitive periodic orbits, and $|p|$ is the discrete length of primitive orbit $p$.

### 4.1 Counting Primitive Orbits: $\pi(n)$

By Möbius inversion over the set of periodic points (rooted length-$n$ binary words):
$$\pi(n) = \frac{1}{n} \sum_{d \mid n} \mu(d) 2^{n/d}$$

For prime lengths $n$, this simplifies to:
$$\pi(n) = \frac{2^n - 2}{n}$$

| Length $n$ | Periodic Points / Rooted Words ($2^n$) | Primitive Orbits $\pi(n)$ | Orbit Generators |
| :---: | :---: | :---: | :--- |
| **1** | 2 | 2 | `(0)`, `(1)` |
| **2** | 4 | 1 | `(01)` |
| **3** | 8 | 2 | `(001)`, `(011)` |
| **4** | 16 | 3 | `(0001)`, `(0011)`, `(0111)` |
| **5** | 32 | 6 | prime $n=5$: $(32-2)/5 = 6$ |

---

## 5. Structural Insight

In discrete symbolic dynamics:
1. **Atoms:** The alphabet symbols $\{0, 1\}$.
2. **Words:** Directed paths through the transition graph.
3. **Primes:** Primitive periodic orbits $p \in \mathcal{P}$.
4. **The Zeta Function:** The geometric series $\zeta_A(z) = \prod_{p} (1 - z^{|p|})^{-1}$ factoring over the primitive spectrum.

This concrete calculation establishes the canonical mathematical benchmark for discrete spectral transfer operators, verifying how finite discrete graphs generate prime-factorable Euler products.

<!-- source: 09_math_reversal_spectral_shadows_and_quarantine.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Chapter 09: Reversal, Dynamical Zeta, Arithmetic Shadows, and Epistemic Quarantine'
kind: mathematical-reference
audience:
- researchers
- spectral-theorists
- evaluators
- coding-agents
status: active
maturity: exploratory
claim_status: exploratory-research-program
authority_effect: "None"
mathematical_status:
  definitions:
    - graph_orientation_reversal
    - free_dagger_path_profunctor
    - tripartite_zeta_separation
    - ihara_zeta_euler_product
    - bass_ihara_determinant_formula
    - ramanujan_spectral_bound
  prose_theorems:
    - orientation_reversal_preserves_cohomology_isomorphism
    - orbit_reversal_preserves_length_and_weight
    - functional_reflection_fallacy_refutation
    - ihara_reciprocal_polynomial_roots
    - ramanujan_graph_pole_modulus
  lean_theorems: []
  finite_computations:
    - debruijn_negative_control_reflection_failure
  declared_policies:
    - strict_epistemic_quarantine_fence
  applications: []
  open_conjectures:
    - signed_complex_spectral_reflection_conditions
coefficient_domain: "ℂ"
runtime_dependency: "Chapter 08 (Transfer Operators, Primitive Periodic Orbits, and Dynamical Zeta)"
governance_dependency: "governance-pfp"
---

# Chapter 09: Reversal, Dynamical Zeta, Arithmetic Shadows, and Epistemic Quarantine

**Status:** Exploratory Research Program (Spine Chapter 09)
**Authority:** None. This chapter investigates research conjectures and establishes strict epistemic quarantine fences separating discrete toy dynamics from classical arithmetic conjectures. It is **not** a normative operational ascent step.

---

## 1. Graph Orientation and Reversal

In discrete relational systems, directed transitions are oriented:
$$a \xrightarrow{\quad e \quad} b$$

- **Boundary Column Negation:** The boundary operator $\partial_1: C_1 \to C_0$ has matrix dimension $|V| \times |E|$. Reversing the orientation of all edges ($e = (a \to b) \mapsto e^{\mathrm{rev}} = (b \to a)$) negates each edge boundary:
  $$\partial_1(e^{\mathrm{rev}}) = a - b = -\partial_1(e)$$
  Thus, orientation reversal negates the boundary matrix: $\partial_1 \mapsto -\partial_1$ and $d_0 \mapsto -d_0$.
- **Cohomology Invariance:** In contrast to informal assertions, reversing edge orientations does **not** destroy cohomology: replacing edges with their opposites yields an isomorphic cohomology group on the opposite graph complex ($H^1(G^{\mathrm{op}}) \cong H^1(G)$).
- **Free Dagger Categories vs. Groupoids:** On an arbitrary directed graph, opposite edges do not automatically exist. Formally adjoining reversed arrows defines a **free dagger category** (equipped with an identity-on-objects contravariant involution $(-)^\dagger$ with $f^{\dagger\dagger} = f$). A dagger category must not be confused with a **groupoid**: in a dagger category, $f^\dagger \circ f$ is a self-adjoint endomorphism and is generally not the identity, whereas in a groupoid every arrow is invertible ($f^{-1} \circ f = \mathrm{id}$).

---

## 2. Orbit Reversal and Weight Invariance

Let $p = (v_1 \to v_2 \to \cdots \to v_k \to v_1)$ be a closed primitive periodic orbit.
- Traversal reversal yields $p^\dagger = (v_1 \to v_k \to \cdots \to v_2 \to v_1)$.
- **Length Invariant:** The discrete length of the reversed orbit is identical to the forward length:
  $$|p^\dagger| = |p|$$
- **Weight Invariance:** Under the generating weight $z^{|p|}$, orbit reversal preserves the term:
  $$z^{|p^\dagger|} = z^{|p|}$$

> **Key Observation:** Traversal reversal alone preserves orbit length. It does **not** invert the formal variable to $z^{-|p|}$, and cannot by itself generate a functional transformation $z \mapsto z^{-1}$ or $s \mapsto 1-s$.

---

## 3. Refuting the Functional Reflection Fallacy: A Grounded Negative Test

In speculative literature, it has been hypothesized that path reversal might automatically induce a functional reflection equation $s \leftrightarrow 1-s$ on the trace generating function $\zeta(s) = \operatorname{Tr}(\mathcal{P})$.

This hypothesis is **falsified by the exact computed benchmark of Chapter 08**:

> **Negative Control (Chapter 08 Full Binary Shift):**
> For the full binary de Bruijn shift, the dynamical zeta function was computed exactly:
> $$\zeta_A(z) = \frac{1}{1 - 2z}$$
> Under the standard spectral substitution $z = 2^{-s}$, this evaluates to:
> $$\zeta_A(s) = \frac{1}{1 - 2^{1-s}}$$
>
> - This function has a simple pole at $s = 1$ ($z = 1/2$).
> - It has **no finite zeros** anywhere in the complex plane $\mathbb{C}$.
> - It does **not** satisfy a functional reflection equation $\zeta(s) = \pm \zeta(1-s)$. In particular:
>   $$\zeta_A(0) = \frac{1}{1 - 2} = -1 \quad \neq \quad \zeta_A(1) = \infty$$

Periodic-orbit zeta functions in discrete dynamics exhibit poles determined by topological entropy ($h_{\mathrm{top}} = \log 2$); they do not inherit arithmetic functional equations without specialized arithmetic structures (e.g. Selberg trace formulas on compact hyperbolic Riemann surfaces).

---

## 4. The Tripartite Zeta Separation

To prevent conflation between discrete symbolic toy models and classical analytic number theory, the architecture enforces a strict tripartite separation:

$$\boxed{\text{Artin-Mazur Orbit Zeta} \quad \neq \quad \text{Tower Survivor Monoid Zeta} \quad \neq \quad \text{Classical Riemann Zeta}}$$

```text
+-------------------------------------------------------------------------+
| Tier 1: Discrete Dynamical Zeta (Checked Combinatorial Mechanics)      |
| - Finite graphs, wire grammar [a-z0-9<>], de Bruijn transfer matrix     |
| - Primitive periodic orbits with discrete length |p|                    |
| - Exact computed function: \zeta_A(z) = 1 / (1 - 2z)                    |
| - Single pole at z = 1/2; ZERO finite zeros in \mathbb{C}              |
+-------------------------------------------------------------------------+
                                 |  (speculative combinatorial abstraction)
                                 v
+-------------------------------------------------------------------------+
| Tier 2: Tower Survivor Monoid Zeta (Open Exploratory Program)           |
| - Free commutative monoid over persistent cohomology colimit H^1_\infty |
| - Formal Dirichlet series: \zeta_{surv}(s) = \prod (1 - e^{-s deg(p)})^{-1} |
| - Open Problem: Does any discrete cochain complex exhibit zeros or a    |
|   verified functional reflection s <-> 1-s?                             |
+-------------------------------------------------------------------------+
                                 |  (unsupported continuum leap)
                                 v
+-------------------------------------------------------------------------+
| Tier 3: Classical Riemann Zeta \zeta(s) (Unconnected Classical Math)   |
| - Continuous analytic continuation to the complex plane \mathbb{C}      |
| - Classical Riemann Hypothesis (Clay Millennium Problem)                |
| - Non-trivial zeros on the critical line \operatorname{Re}(s) = 1/2     |
+-------------------------------------------------------------------------+
```

---

## 5. Non-Backtracking Cycles, Ihara Zeta, and the Ramanujan Spectral Bound

Within the spectral research branch ($\text{transfer operators} \to \text{Artin–Mazur zeta} \to \text{reversal negative result} \to \text{Ihara zeta / Ramanujan graphs} \to \text{arithmetic quarantine}$), we examine the discrete spectral properties of non-backtracking graph walks without unhedged promotion to continuum analytic number theory.

### 5.1 Prime Non-Backtracking Cycles & the Bass-Ihara Formula
Let $G = (V, E)$ be a finite, connected $(q+1)$-regular graph with $q \ge 2$, vertex count $N = |V|$, circuit rank $r = |E| - |V| + 1$, and adjacency matrix $A$.
*(Note: For $q = 1$, i.e. 2-regular polygon graphs like the 3-cycle $C_3$, $|E| - |V| = 0$, so $(1 - u^2)^0 = 1$ and $\zeta_{C_3}(u)^{-1} = (1 - u^3)^2$, which has roots at cube roots of unity with no pole at $u = -1$. Assuming $q \ge 2$ ensures $|E| - |V| = N(q - 1)/2 \ge 1$, so the trivial factor $(1 - u^2)$ is present).*

- **Prime Non-Backtracking Cycles:** In Ihara's zeta function, a cycle is not an unrestricted walk. An admissible closed cycle must be **tailless and non-backtracking** ($e_{i+1} \ne e_i^{-1}$), and is **prime** if it is not a positive power of a shorter non-backtracking cycle.
- **Euler Product:** The Ihara zeta function is defined for complex $u$ with $|u|$ sufficiently small:
  $$\zeta_G(u) := \prod_{[p]} \frac{1}{1 - u^{|p|}}$$
  taken over equivalence classes of prime, tailless, non-backtracking cycles $[p]$.

By the Bass–Ihara determinant formula, $\zeta_G(u)$ is a rational function whose reciprocal is an exact polynomial over $\mathbb{Z}$:
$$\zeta_G(u)^{-1} = (1 - u^2)^{|E| - |V|} \det(I - A u + q u^2 I)$$

### 5.2 The Ramanujan Bound: Adjacency Spectrum vs. Zeta Poles
For $q \ge 2$, the **poles of $\zeta_G(u)$** are the roots of the reciprocal polynomial $\zeta_G(u)^{-1} = 0$:
1. Trivial poles at $u = \pm 1$ (from $(1 - u^2)^{|E|-|V|}$),
2. The roots of the quadratic equation $q u^2 - \lambda u + 1 = 0$ for each eigenvalue $\lambda$ of the adjacency matrix $A$.

> **The Ramanujan Spectral Condition:**
> A $(q+1)$-regular graph is **Ramanujan** if every non-trivial adjacency eigenvalue $\lambda \ne \pm (q+1)$ satisfies the Ramanujan bound:
> $$|\lambda| \le 2\sqrt{q}$$
> *(Note: The Alon–Boppana theorem states that for any sequence of $(q+1)$-regular graphs $G_n$ with $|V_n| \to \infty$, the second largest adjacency eigenvalue $\lambda_2(G_n)$ satisfies $\liminf_{n \to \infty} \lambda_2(G_n) \ge 2\sqrt{q}$ [since the largest eigenvalue is identically $\lambda_1 = q+1$], proving the asymptotic optimality of this spectral bound).*
> When $|\lambda| \le 2\sqrt{q}$, the discriminant $\lambda^2 - 4q \le 0$ is non-positive. For $q \ge 2$, the roots of $q u^2 - \lambda u + 1 = 0$ are complex conjugates:
> $$u = \frac{\lambda \pm i\sqrt{4q - \lambda^2}}{2q}$$
> with exact modulus:
> $$|u| = \sqrt{\frac{\lambda^2 + (4q - \lambda^2)}{4q^2}} = \frac{1}{\sqrt{q}} = q^{-1/2}$$
> Under the spectral variable substitution $u = q^{-s}$ (well-defined for $q \ge 2$), the modulus condition $|u| = q^{-1/2}$ corresponds to $\operatorname{Re}(s) = 1/2$.

### 5.3 The Completed Regular-Graph Functional Equation
Let $P(u) = \det(I - A u + q u^2 I)$. By factoring $q u^2$ from the matrix argument:
$$P((qu)^{-1}) = \det\left(I - \frac{A}{qu} + \frac{q}{(qu)^2} I\right) = \det\left(\frac{q u^2 I - A u + I}{q u^2}\right) = (q u^2)^{-N} P(u)$$
Consequently, $u^{-N} P(u)$ (or its reciprocal $u^N / P(u)$) is invariant under $u \mapsto (qu)^{-1}$. Under the parameterization $u = q^{-s}$, the transformation $u \mapsto (qu)^{-1}$ maps $q^{-s} \mapsto q^{-(1-s)}$, exchanging $s \leftrightarrow 1-s$.
This is a mathematically established, completed functional reflection symmetry on regular graphs, distinct from the raw uncompleted shift reversal negative control.

---

## 6. Epistemic Quarantine Ledger

In strict adherence to the Claim Hygiene Rule:

### 6.1 What This Formalism Supports
1. Demonstrates that orientation reversal on directed graphs negates boundary operator matrices while preserving cohomology up to isomorphism.
2. Demonstrates that orbit reversal preserves discrete orbit length and weight, and refutes the conjecture that path reversal alone automatically forces an uncompleted $s \leftrightarrow 1-s$ functional reflection.
3. Formulates the Bass–Ihara determinant formula for non-backtracking cycles on $(q+1)$-regular graphs ($q \ge 2$), proving that the Ramanujan bound $|\lambda| \le 2\sqrt{q}$ forces non-trivial poles of $\zeta_G(u)$ onto the critical circle $|u| = q^{-1/2}$, and derives the completed regular-graph functional equation $P((qu)^{-1}) = (qu^2)^{-N} P(u)$.
4. Provides an exact tripartite separation between discrete dynamical zeta products, formal survivor monoid series, and classical arithmetic functions.

### 6.2 What This Formalism Does NOT Support
1. **Does NOT establish or prove the classical Riemann Hypothesis:** While the discrete dynamical zeta $\zeta_A(z) = (1-2z)^{-1}$ and the Ihara zeta $\zeta_G(u)$ are rational functions arising from finite matrix operators, rational graph zeta functions generally possess **infinitely many primitive orbit/cycle classes** (for example, the words $0^{n-1}1$ for $n \ge 2$ in the binary shift, or arbitrarily long tailless non-backtracking cycles on $K_4$). Rationality stems from finite matrix dimension, not a finite Euler product. These discrete graph rational functions carry no derivation chain to the classical Riemann zeta $\zeta(s) = \prod_p (1 - p^{-s})^{-1}$.
2. **Does NOT establish reflection symmetry for raw uncompleted shifts:** As verified by the Chapter 08 negative control, raw uncompleted path reversal on the binary shift yields $\zeta_A(z) = (1-2z)^{-1}$, which has no finite zeros and fails functional reflection ($\zeta_A(0) \ne \zeta_A(1)$).
3. **Does NOT derive continuum spacetime, quantum gravity, or fermion sign problem cancellation:** Such analogies remain unmechanized heuristic metaphors.

### 6.3 Narrowest Defensible Claim
> *On discrete $(q+1)$-regular graphs with $q \ge 2$, the Ihara zeta function is a rational function whose non-trivial poles lie on the circle $|u| = q^{-1/2}$ if and only if the graph satisfies the Ramanujan spectral bound $|\lambda| \le 2\sqrt{q}$, and its characteristic determinant satisfies the completed functional reflection equation $P((qu)^{-1}) = (qu^2)^{-N} P(u)$ ($s \leftrightarrow 1-s$ under $u = q^{-s}$). Raw path reversal on unrestricted shift systems does not force functional reflection, and these discrete graph identities do not prove or establish the classical Riemann Hypothesis for arithmetic zeta functions, which remains strictly quarantined.*

<!-- source: 09_staged_mathematical_scope_and_owner_boundaries.md -->

# 09. Staged Mathematical Scope & Owner Boundaries

**AuthorityEffect:** None.
**Classification:** Exact Verification Scope & Rust Owner Boundaries.
**Status:** Canonical Reference.

This document formalizes the mathematical scope of the 50 Symbol Game staged demonstrations, existing Rust crate owners, and native conformance boundaries.

---

## 1. Implementation Ownership Matrix

> **Source check (2026-10-20, pin `c419cc6beb`).** Several owners named below have moved or are absent. Read the matrix with these corrections:
>
> | Cited owner | Status at the pin |
> | :--- | :--- |
> | `ow/pfp_v0.2/python/` | not found; the PFP Python package is `pfp/` (`domain/`, `use_cases/`, `infrastructure/`) |
> | `core_functional::phi1` | present: `Phi1Functional::verify_exact_certificate` in `engine/crates_rs/core_functional/src/phi1.rs` |
> | `core_homology`, `core_wdp`, `core_mub`, `core_local_green_global_red_lggr::matrix_path_kernel` | present as crates under `engine/crates_rs/` |
> | `python/infrastructure/exact_math.py` | moved: `pfp/infrastructure/exact_math.py` |
> | `core_prime_algos::licensed_lift_gate` | moved: `core_wdp::prime_algos::licensed_lift_gate` (`engine/crates_rs/core_wdp/src/prime_algos/licensed_lift_gate.rs`) |
> | `core_wdp::sql_normal_form` | not found in `core_wdp`; SQL normal-form code exists in `auto_p` (`src/compiler/sql_normal_form.rs`) and `core_symbol_game` (`src/invoke/exact.rs`) |
> | `python/infrastructure/adapters/owner_adapters.py` | not found |
> | `_intelligence/.native_owner_adapter/` receipts | not found |
>
> The "50 staged demonstrations" and the conformance list in Section 2 were not rechecked. The Section 2 claims depend on the missing adapter and receipts, so they are historical, not current evidence.

| SG Family | Existing Owner / Canonical Module | What Staged Implementation Checks | Boundary Limit |
|---|---|---|---|
| **01–08, 17, 30–36** | `ow/pfp_v0.2/python/` domain & use cases | Alphabet, literal syntax, typed interfaces, refusal, claim preservation | Typed packet establishes neither encoded claim nor model internal state. |
| **09–12, 18–19, 21, 24** | `core_functional::phi1`, `core_homology`, `python/infrastructure/exact_math.py` | Exact rational chain equations, primal/dual bounds, Hodge components | No general optimization solver inferred from fixtures. |
| **13–16, 37–38, 43, 48** | `core_wdp`, `core_prime_algos::licensed_lift_gate`, DDC | Map/closure calculations, finite capability gaps, operator preservation | Stagnation is not an exhaustion certificate or lift license. |
| **20, 44** | `core_local_green_global_red_lggr::matrix_path_kernel` | Explicit local/global predicates; defect-complex gluing | GlobalGreen continuation authority requires separate proof. |
| **22–23** | `core_wdp` Meron adapters; integer homology | Four-state weighted sign involution; integer divisibility example | No general fermion sign-problem solution claim. |
| **25, 28** | WDP geometry adapters; `core_mub` | Exact Cayley-Menger determinants and Fourier basis pair in dimension 6 | Finite geometry sample, not a general physical realization. |
| **26** | `core_wdp::sql_normal_form` | Concrete joins, FD closures, projected FD preservation | No general chase confluence theorem. |
| **27, 36** | Installed Lean compiler; tier/F/oracle sources | Proof compilation and axiom census for Bool cochain identity | Proof is only the printed target; axiom whitelist checked. |

---

## 2. Native Rust Conformance (`Phi1Functional`)

`python/infrastructure/adapters/owner_adapters.py` provides `verify_phi1(...)` and `crosscheck_candidate(...)`, calling the existing Rust `core_functional::phi1::Phi1Functional::verify_exact_certificate` directly.

- Offline native conformance executes for SG-12, 18, 19, 24, 32, 35, 36, and 41.
- Corrupt duals, corrupt primals, and corrupt reported values are rejected by Rust.
- Executable receipts are preserved under `_intelligence/.native_owner_adapter/`.

<!-- source: 10_finite_qm_certificate_scope.md -->

# Supplement: what the finite C4 certificate establishes

AuthorityEffect: None. Source revision: `000ee9b0c234eda74340e424d6cfb3f6ec001df7`; rechecked 2026-10-22 at `305b9690f97fc3f5c13e361cfe752a6d5dc7ad8d`. `c4_public_input.json` is unchanged since `c419cc6beb`, and every number below was recomputed again with exact integers. Between `c419cc6beb` and this pin, `c4_work_unit.json` changed only the sha256 of `cochain.rs`. This supplements the **00–09** mathematical spine; its filename does not add a public runtime stage.

**Objectives:** construct and check one residual; justify its optimum with a feasible dual; explain which claims remain unpaid. Prerequisites are signed arithmetic and ordered lists. Suggested teaching time is 20–30 minutes, not an observed learner completion time. For the complete JSON answer and workflow, use the [certificate lesson](../levels/level_finite_qm_certificate_walkthrough.md) and [workflow walkthrough](../docs/23_finite_qm_workflow_walkthrough.md).

## Predict before calculating

Draw vertices 0, 1, 2 and 3. Draw arrows **0 to 1**, **1 to 2**, **2 to 3**, and **0 to 3**. Keep that edge order. The [public input](../../../../pfp/fixtures/finite_qm_workflow/c4_public_input.json) supplies rational observations `c=(2,-3,5,7)` and one declared face. The picture represents supplied data; it is not derived from bare inscription. *(Definition.)*

```text
0 --2--> 1 ---(-3)---> 2 --5--> 3
 \__________________7_________/
              arrow: 0 to 3
```

Text alternative: the three-edge path from 0 to 3 has total `2-3+5=4`; the direct edge from 0 to 3 has value 7. The fourth edge is not a return arrow from 3 to 0. Traversing it backward around the face contributes **minus** its value.

**Probe:** Can all four observations be differences of vertex heights? Predict, then explain using the two paths. If you answered yes because each individual edge is possible, compare the two totals for the same endpoints. Their discrepancy is 3.

## Worked example: upper bound and lower bound

A potential is a list `a=(a0,a1,a2,a3)` on vertices. Its edge differences are `d0*a=(a1-a0,a2-a1,a3-a2,a3-a0)`. Fix `a0=0`, then match the first three edges:

```text
a=(0,2,-1,4)
d0*a=(2,-3,5,4)
r=c-d0*a=(0,0,0,3)
norm1(r)=3
```

The norm `norm1` adds absolute values. This candidate attains cost 3, an **upper** bound on the minimum over all potentials. To prove optimality, we also need a lower bound. Use the edge weights `w=(-1,-1,-1,1)`, called a dual witness. *(Derivation.)*

```text
vertex conservation, d0^T*w:
(-w01-w03, w01-w12, w12-w23, w23+w03)=(0,0,0,0)
max(abs(w))=1
dot(w,c)=-2+3-5+7=3
```

For any potential `b`, conservation cancels `dot(w,d0*b)`. Each coordinate of `w` has magnitude at most one, so `dot(w,x)<=norm1(x)` for any edge list `x`. Thus every potential leaves cost at least 3:

```text
3=dot(w,c)=dot(w,c-d0*b)<=norm1(c-d0*b)
```

Our potential reaches that lower bound. Therefore `phi1=3` for this supplied problem. Two equal printed numbers would not suffice without the conservation and coordinate-bound checks. *(Derivation.)*

**Micro-check:** Replace only the fourth coordinate of `w` by zero. Is the new vector feasible? No: its vertex contributions are `(1,0,0,-1)`. The coordinate bound passes, but conservation fails.

## Face signs and the limit of repair

The declared face has signed boundary `01+12+23-03`, so `d1=(1,1,1,-1)`. It gives:

```text
d1*d0=0
d1*c=2-3+5-7=-3
gamma2=norm1(d1*c)=3
d1*r=-3
```

Subtracting an exact difference changes the representative from `c` to `r`. It preserves the quotient class because `c-r=d0*a`. It also preserves the face value because `d1*d0=0`. In particular, it cannot turn this problem's positive optimum into zero. Here `phi1=gamma2=3`; equality in this example is not a theorem equating the diagnostics on every complex. *(Derivation.)*

If the same graph had **no declared face**, its `C2` would be zero and `d1` would have no face rows. Its quotient optimum could still be 3 while its face diagnostic would be zero. This changes the carrier specification; it is a comparison problem, not an edit to this fixture. See [Chapter 02](02_math_cochain_complexes_repairs_and_quotients.md) on graphs versus declared faces.

## Faded exercise, then independent transfer

1. **Faded:** Keep the input fixed and add 10 to every coordinate of `a`. Fill in `d0*a'=(__,__,__,__)`, `r'=(__,__,__,__)` and the optimum. Explain why this is an allowed change of potential.
2. **Independent:** Reverse only the fourth edge's orientation as a change of coordinates. Give the transformed fourth row of `d0`, fourth observation, fourth dual coordinate and face coefficient. Recompute both objective values.
3. **Boundary test:** A proposer says, "I reduced the residual to zero by changing the direct observation to 4." Identify the changed object. Does it answer the original task?
4. **Scope:** Explain why one valid rational certificate supplies neither a Born rule nor an observed improvement in an LLM.

**Feedback:** In question 1 the differences remain `(2,-3,5,4)`, residual `(0,0,0,3)` and optimum 3. In question 2 the fourth row becomes `(1,0,0,-1)`, observation `-7`, dual `-1` and face coefficient `+1`. The fourth residual is `-3`; both norms and the dual pairing remain 3. Reversing the arrow without all corresponding sign changes is the common error. In question 3 the observation changed, so it is a different problem. In question 4 neither a physical bridge nor a controlled model comparison was supplied.

**Pass criterion:** show conservation, capacity and matching bounds; preserve signs under the coordinate change; distinguish the problem from its representation. If conservation fails, return to the four vertex equations before continuing. Teachers should request the learner's explanation before exposing the feedback.

## Listen, then watch

The worked numbers above are the reading. This block is the recording plan, tightened on 2026-10-22. It was not rendered. Pause at each check. Keep every equation in a companion transcript. Do not encode pass or fail by color alone.

**Plain opening.** Two routes from corner 0 to corner 3 disagree. The path adds to 4. The direct edge says 7. The leftover is 3, and 3 is optimal for this supplied list.

**Terms at first use.** Say "d zero" for the height-to-edge map, "d one" for the face map, "phi one" for the smallest edge leftover, and "gamma two" for the absolute face value. "The dual balances at every vertex" is the spoken form of `d0` transpose times `w` equals 0.

**One number before the general bound.** Heights 0, 2, minus 1, 4 leave residual 0, 0, 0, 3. The norm is 3. The general bound, that every height list costs at least the dual pairing, comes only after this 3 is on the board.

**A check you can fail.** Change only the last dual weight from plus 1 to 0. The coordinate bound still holds. Conservation does not: the vertex contributions become 1, 0, 0, minus 1. A matching objective, if someone prints one, is not a certificate.

**Spoken segment.** Duration: 35 seconds. One idea: the path is 4 and the direct edge is 7, so the disagreement is 3. This is the line to record first. The beats below are the longer cut.

> Three steps from corner zero to corner three: two, minus three, plus five. That adds to four. The direct arrow points the same way and asks for seven. Seven minus four is three. Say three, then stop. Ask whether heights can meet both routes. They cannot.

**Check with no screen.** What is two, minus three, plus five? If you said seven, you spoke the direct edge. The path is four. The disagreement is three.

**Video beats.** On-screen words are short. Narration matches the prose in the worked example.

| Time | On screen | Narration |
| --- | --- | --- |
| 0:00–0:20 | path = 4, direct = 7 | "Three steps from zero to three add to four. The direct arrow asks for seven. Can heights satisfy both? Pause." |
| 0:20–0:45 | heights 0, 2, −1, 4 | "Those heights explain the first three edges. On the direct edge they predict four. Seven minus four leaves three." |
| 0:45–1:15 | weights −1, −1, −1, +1 | "The weights are minus one, minus one, minus one, plus one. They balance. None exceeds one. The pairing is three." |
| 1:15–1:35 | cost at least 3 | "Every height list costs at least three. Ours costs three. Three is optimal. The leftover stays." |
| 1:35–1:55 | face = −3 | "Around the face: two, minus three, plus five, minus seven, is minus three. Its absolute value is three." |
| 1:55–2:15 | not physics | "Reverse the direct arrow and update every sign. This is rational arithmetic. The physical bridge stays open." |

Pronunciation guide: `d0` is "d zero"; `d1` is "d one"; `phi1` is "phi one"; `gamma2` is "gamma two". Use words before symbols. Allow extra pause time rather than forcing the two-minute cut.

## Evidence ceiling and sources

The six research stages **P0–P5** are distinct from the eleven public runtime stages and 101 numbered curriculum specifications. This supplement is outside those counts. The workflow assets prepare a research turn; a preparation receipt is not a mathematical acceptance.

This note gives a finite derivation. The review's displayed arithmetic agrees with the [worked certificate](../levels/level_finite_qm_certificate_walkthrough.md); native judging, provider dispatch, notebook replay, audio playback and learner testing were not performed here. A host check, if later run, establishes only its implemented predicates on the bound task. *(Scope.)*

Sources: [public matrices and data](../../../../pfp/fixtures/finite_qm_workflow/c4_public_input.json), [work unit and unpaid quantum imports](../../../../pfp/fixtures/finite_qm_workflow/c4_work_unit.json), [native judge adapter](../../../../pfp/infrastructure/finite_qm_cochain_judge.py), [Chapter 03 duality](03_math_obstruction_mass_duality_and_exact_lp.md), and [rewrite distinctions](../rewriting/finite_qm_residual_repair.md).

<!-- source: bounded_execution_and_authority_separation.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Runtime Governance: Bounded Execution, Operational Cycle Breaking, and Authority Separation'
kind: governance-reference
audience:
- researchers
- runtime-engineers
- coding-agents
status: active
maturity: emerging
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - standing_dependent_type
    - godel_break_operational_policy
    - rbg_terminal_partition
  prose_theorems:
    - sufficient_guarantee_composite_bounded_execution
    - proposal_non_authority_type_isolation
  lean_theorems: []
  finite_computations: []
  declared_policies:
    - godel_break_on_ancestor_call_collision
    - rbg_master_horizon_routing
  applications:
    - proposal_fidelity_protocol_runtime
  open_conjectures: []
coefficient_domain: "None (Typed AST / Operational States)"
runtime_dependency: "Chapter 05 (Contexts, Observers, Contextual Distinguishability, and Detector Adequacy)"
governance_dependency: "governance-pfp"
---

# Runtime Governance: Bounded Execution, Operational Cycle Breaking, and Authority Separation

**Status:** Runtime Governance & Evaluator Architecture Protocol
**Context:** Operational realization of proposer/verifier separation, execution bounds, and cycle-breaking policies for the Symbol Game runtime.
**Authority:** None. Operational host policy.

---

## 1. Canonical Terminal Sum Type & Composite Bounded Execution

Let an evaluation pipeline $\Pi_S$ for task specification $S$ be composed of finitely many sequential stages:
$$\Pi_S(x, y) = \tau_S(V_S(x, E(D(y))))$$
where $D$ is decoding, $E$ is evaluation, $V_S$ is deterministic verification against task input $x$, and $\tau_S$ is terminalization.

### 1.1 The Canonical Terminal Sum Type $\mathbb{T}_S$
To prevent semantic ambiguity and inconsistent status strings across runtime engines, all terminal outputs inhabit a single canonical sum type. *(Source note, 2026-10-20: $\mathbb{T}_S$ is a teaching type; no enum with exactly these three constructors was found in source. The source terminal vocabularies are `RoutingTerminal` in [`core_types/src/routing.rs`](../../../../engine/crates_rs/core_types/src/routing.rs), with seven values, and `CodaTerminal` in [`core_state/src/coda_gtla_protocol.rs`](../../../../engine/crates_rs/core_state/src/coda_gtla_protocol.rs), with eight. A mapping from $\mathbb{T}_S$ to either is not declared in source and is proposed only; note that `BudgetExhausted` here corresponds to the routing value `BudgetUnknown`, which is a resource record and never an obstruction class.)*
$$\boxed{\mathbb{T}_S := \mathtt{Certified}(R_{\mathrm{cert}}) \;\big|\; \mathtt{Refusal}(R_{\mathrm{ref}}) \;\big|\; \mathtt{BudgetExhausted}(R_{\mathrm{bdg}})}$$

### 1.2 Theorem (Sufficient Bounded Execution Condition)
If every constituent stage $k \in \{D, E, V_S, \tau_S\}$ enforces a finite step budget $B_k < \infty$ and finite recursion depth limit $D_k < \infty$, then the composite pipeline terminates within a deterministic global step bound:
$$B_{\mathrm{total}} \le \sum_{k} B_k < \infty$$
yielding a typed terminal outcome:
$$\tau_S(s) \in \mathbb{T}_S$$

> **Claim Discipline Posture:**
> This theorem provides a *sufficient operational condition*: enforcing finite budgets at every constituent stage ensures termination of the composition. It does not assert that a system can terminate *only if* every component has a global uniform bound, nor does it make claims regarding general unbounded Turing computability or undecidability.

---

## 2. Operational Cycle Breaking: The Cycle Interruption Policy

When evaluating recursive AST structures or candidate self-referential definitions ($s = \phi(s)$), cyclic substitution dependencies can arise within computational graphs.

### 2.1 Cycle Detection Protocol via Dynamic Ancestor Stack
An append-only set of visited nodes incorrectly reports cycles on acyclic shared DAG subexpressions or repeated sibling evaluations. The cycle detector must therefore evaluate membership in the **current active ancestor stack**:

1. **Evaluation-State Key:** Each evaluation call is identified by a complete state key:
   $$\kappa = (u_{\mathrm{id}}, \mathrm{args}, \mathrm{env}, \mathrm{stage})$$
   combining canonical AST node structure/ID, evaluated arguments, lexical environment, and active stage/manifest. Recursive calls on strictly decreasing arguments with the same node template produce distinct state keys and must not be rejected.
2. **Dynamic Ancestor Stack ($\mathcal{S}_{\mathrm{ancestors}}$):**
   - On call entry: check if $\kappa \in \mathcal{S}_{\mathrm{ancestors}}$. If a hash collision is possible, verify structural equality of the state tuples.
   - If $\kappa \in \mathcal{S}_{\mathrm{ancestors}}$, an active ancestor collision is detected.
   - Otherwise, push $\kappa$ onto $\mathcal{S}_{\mathrm{ancestors}}$.
   - On call exit (normal return, budget halt, or unwound error): pop $\kappa$ from $\mathcal{S}_{\mathrm{ancestors}}$.
3. **Separate Completed/Memoization Table ($\mathcal{M}_{\mathrm{completed}}$):**
   Completed evaluations can be cached in a separate memoization table $\mathcal{M}_{\mathrm{completed}}$ to return finished values for shared DAG subexpressions without re-evaluating or triggering ancestor stack alerts.

### 2.2 Operational Action
Upon detecting an active ancestor collision, the runtime immediately terminates the recursion and emits a typed refusal inside the canonical terminal sum type:
$$\tau_S(s) = \mathtt{Refusal}(\mathtt{CycleDetected}(\kappa))$$
*(formerly designated as `GODEL_BREAK`).*

> **Validation Cases:**
> 1. Repeated sibling calls and shared DAG children succeed without cycle flags.
> 2. True ancestor-state recurrence (identical $\kappa$ in $\mathcal{S}_{\mathrm{ancestors}}$) is interrupted deterministically.
> 3. Well-founded recursion with decreasing arguments remains admissible within the step budget.
>
> **Epistemic Scope:**
> Cycle interruption is an operational host safety mechanism that halts recursive infinite loops. It does not establish Gödel's First or Second Incompleteness Theorems, nor does it establish non-vanishing sheaf cohomology. It is a finite graph cycle-interruption rule.

---

## 3. Proposal Non-Authority & Standing Dependent Types

### 3.1 Architectural Type Isolation
Let $\Gamma$ be the set of expressions generatable by an untrusted proposer $P_\theta$, and let $\mathbb{T}_S$ be the declared terminal alphabet of task specification $S$.
By architectural construction, the proposal grammar and the authority terminal type are strictly disjoint:
$$\Gamma \cap \mathbb{T}_S = \varnothing$$
Unchecked proposal tokens cannot inhabit the authority type.

### 3.2 Cleaned-Up Standing Dependent Type
Let the full verification pipeline map into the sum type of authority terminals and host runtime exceptions:
$$\Pi_S^\sharp : X \times \Gamma \longrightarrow \mathbb{T}_S + \mathcal{E}$$
defined by $\Pi_S^\sharp(x, y) := \tau_S(V_S(x, E(D(y))))$, where input task $x \in X$ is explicitly evaluated by verifier $V_S$.

The formal standing relation is parameterized explicitly over both input task $x \in X$ and candidate proposal $y \in \Gamma$:

$$\mathsf{Standing}_S(x, y) := \sum_{t \in \mathbb{T}_S} \left( \Pi_S^\sharp(x, y) = \mathsf{inl}(t) \wedge \mathsf{IsAuth}_S(t) \right)$$

A proposal $y$ acquires operational standing only when the independent verifier $V_S$ and terminalizer $\tau_S$ execute over $(x, y)$ and certify satisfaction of specification $S$.

---

## 4. The Red-Blue-Green (R-B-G) Master Horizon Governance Protocol

The R-B-G master horizon is an explicit deterministic projection of the canonical terminal sum type:

$$\operatorname{Color} : \mathbb{T}_S \longrightarrow \{\mathtt{GREEN}, \mathtt{RED}, \mathtt{BLUE}\}$$

1. **GREEN ($\mathtt{Certified}$):**
   $$\operatorname{Color}(\mathtt{Certified}(R_{\mathrm{cert}})) = \mathtt{GREEN}$$
   Exact zero-defect quotient class $[c] = [0]$ verified by deterministic check ($c \in \operatorname{im}(d_0)$).
2. **RED ($\mathtt{Refusal}$):**
   $$\operatorname{Color}(\mathtt{Refusal}(R_{\mathrm{ref}})) = \mathtt{RED}$$
   Explicit refusal, typed by root cause:
   - `Refusal(InvalidIntake)`: Malformed syntax, out-of-vocabulary tokens, or manifest hash mismatches.
   - `Refusal(CertifiedObstruction)`: Syntactically valid intake with a certified non-zero quotient obstruction class $[c] \ne [0]$ backed by an exact dual witness ($d_0^* w = 0$, $|w_e| \le \omega_e$ for every edge, $\langle w, c \rangle = \Phi_1([c]) > 0$). *(Capacity condition added 2026-10-20: without $|w_e| \le \omega_e$ any balanced $w$ could be scaled to make the pairing arbitrarily large, so the pairing would bound nothing.)*
   - `Refusal(CycleDetected)`: Active ancestor call collision in $\mathcal{S}_{\mathrm{ancestors}}$ halted by cycle interruption.
3. **BLUE ($\mathtt{BudgetExhausted}$):**
   $$\operatorname{Color}(\mathtt{BudgetExhausted}(R_{\mathrm{bdg}})) = \mathtt{BLUE}$$
   Execution budget exhausted under declared limits $(B_{\mathrm{step}}, B_{\mathrm{depth}})$; awaiting non-forced external context review.

<!-- source: bqnf_cochain_views.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Application Note: Discrete Hodge Cochains and Database View Maintenance (BQNF)'
kind: application-reference
audience:
- researchers
- database-engineers
- coding-agents
status: active
maturity: emerging
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - schema_to_complex_mapping
    - view_invariant_cochain_constraint
    - transaction_update_classification
  prose_theorems:
    - exact_updates_preserve_view_closure
    - coexact_updates_require_view_refresh
    - harmonic_residuals_indicate_schema_dependencies
  lean_theorems: []
  finite_computations: []
  declared_policies: []
  applications:
    - incremental_view_maintenance
    - relational_schema_hodge_decomposition
  open_conjectures: []
coefficient_domain: "ℚ"
runtime_dependency: "Chapter 04 (Minimal Representatives and Hodge Decomposition)"
governance_dependency: "None"
---

# Application Note: Discrete Hodge Cochains and Database View Maintenance (BQNF)

**Status:** Downstream Mathematical Application
**Context:** Application of discrete cochain complexes and combinatorial Hodge decomposition (Chapter 04) to relational database view maintenance and Boundary-Quotient Normal Form (BQNF).
**Authority:** None. Mathematical model of relational constraints.

---

## 1. Schema-to-Complex Mapping & View Output Maps

An abstract cochain complex being exact does not automatically ensure database consistency or eliminate view recomputation. To connect discrete cochain theory to database view maintenance, an explicit combinatorial model must define the complex, the state encoding, and the view evaluation mapping:

1. **0-Cochains ($C^0$):** Loci correspond to base relation primary keys, row entities, or local tuple states.
2. **1-Cochains ($C^1$):** Directed edges represent relational foreign-key references, attribute update deltas, or materialized view columns.
3. **2-Cells ($C^2$):** Oriented faces represent integrity constraints, foreign-key cycles, or view definition dependencies.
4. **View Invariant Constraint:** A database state $c \in C^1$ is defined to be *view-consistent* when its constraint evaluation 2-cochain vanishes:
   $$d_1 c = 0$$
5. **View-Output Evaluation Map:** Materialized view outputs are extracted via an explicit evaluation map:
   $$\operatorname{View}: C^1 \longrightarrow \mathcal{V}$$
   where $\mathcal{V}$ is the space of observable materialized relation contents.

---

## 2. Transaction Update Classification via Hodge Decomposition

Let $K$ be a finite cell complex modeling the relational schema, equipped with a positive-definite diagonal inner product on each cochain group $C^0, C^1, C^2$ over $\mathbb{Q}$.

By discrete Hodge decomposition (Chapter 04, Section 4):
$$C^1 = \operatorname{im}(d_0) \oplus \mathcal{H}^1 \oplus \operatorname{im}(d_1^*)$$

Any incremental update delta cochain $\Delta c \in C^1$ decomposes **uniquely** into orthogonal cochain components:
$$\Delta c = \Delta c_{\mathrm{exact}} + h + \Delta c_{\mathrm{coexact}}$$
where $\Delta c_{\mathrm{exact}} \in \operatorname{im}(d_0)$, $h \in \mathcal{H}^1 = \ker(d_1) \cap \ker(d_0^*)$, and $\Delta c_{\mathrm{coexact}} \in \operatorname{im}(d_1^*)$.
*(Note: While the cochain components $\Delta c_{\mathrm{exact}}, h, \Delta c_{\mathrm{coexact}}$ are unique, the potentials $\alpha \in C^0$ satisfying $d_0 \alpha = \Delta c_{\mathrm{exact}}$ and $\beta \in C^2$ satisfying $d_1^* \beta = \Delta c_{\mathrm{coexact}}$ need not be unique if $\ker(d_0) \ne \{0\}$ or $\ker(d_1^*) \ne \{0\}$).*

### 2.1 Exact Updates and View Maintenance Discipline
Because $d_1 \circ d_0 = 0$ identically:
$$d_1(\Delta c_{\mathrm{exact}}) = d_1(d_0 \alpha) = 0$$
Exact updates preserve the constraint $d_1 c = 0$.

> **Constraint Preservation vs. View Maintenance Boundary:**
> Preserving $d_1 c = 0$ does **not** prove that a materialized view requires no refresh!
> *Minimal Linear Model:* Encode a base attribute $b$ and its materialized copy $v$ by $c = (b, v) \in C^1$, with $d_1 = (-1, 1)$ so that $d_1 c = v - b = 0$, and gauge shift $d_0 \alpha = (\alpha, \alpha)$. An exact delta shifts both values: $c + d_0 \alpha = (b + \alpha, v + \alpha)$. The constraint $d_1(c + d_0 \alpha) = 0$ still holds, but the materialized value $v$ has changed. Unless the system executes an update to $v$, the view becomes stale.
> An exact update eliminates view recomputation only when the view evaluation map is **gauge-invariant**:
> $$\operatorname{View}(c + d_0 \alpha) = \operatorname{View}(c)$$
> or when an explicit local transformation rule updates the view without evaluating global joins.

### 2.2 Coexact Updates ($d_1^* \beta \ne 0$)
Because $d_1(d_1^* \beta) \ne 0$ on non-zero coexact cochains (as $\ker(d_1) \perp \operatorname{im}(d_1^*)$):
$$d_1(\Delta c) = d_1(d_1^* \beta) \ne 0$$
Coexact updates explicitly alter or violate declared view constraints. These correspond to transactional modifications that change foreign-key linkages or aggregated values, requiring active, non-local view refresh transactions.

### 2.3 Harmonic Residuals ($h \in \mathcal{H}^1, h \ne 0$) & Schema Normalization Policy
Harmonic updates satisfy:
$$d_1 h = 0 \quad \text{and} \quad d_0^* h = 0$$
Harmonic cochains preserve declared cycle constraints ($d_1 h = 0$) but cannot be resolved by any local gauge repair ($h \notin \operatorname{im}(d_0)$).
A non-zero harmonic class represents a non-contractible global topological feature across relations. It does **not** automatically indicate a defective relational database schema; intentional cyclic schemas (such as bidirectional references or valid circular dependencies) naturally host non-trivial harmonic spaces. Eliminating harmonic classes via Boundary-Quotient Normal Form (BQNF) factorization is a **declared database design policy**, not a forced mathematical consequence of Hodge theory.

---

## 3. Claim Hygiene

1. **What this supports:** Shows how discrete Hodge decomposition classifies incremental database updates into gauge shifts, constraint-violating deltas, and topological schema cycles on finite discrete relational schemas under declared state and view-output mappings.
2. **What this does not support:** Does not prove that arbitrary exact deltas require zero maintenance without establishing view-output gauge invariance; does not prove that non-zero harmonic classes indicate defective schemas; does not establish automated SQL execution or ACID properties.

<!-- source: information_theoretic_limits.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Appendix: Information-Theoretic Limits and Fano Equivocation Bounds'
kind: mathematical-appendix
audience:
- researchers
- information-theorists
- coding-agents
status: active
maturity: emerging
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - joint_task_proposal_terminal_model
    - equivocation_entropy
  prose_theorems:
    - fano_error_lower_bound
    - positive_equivocation_implies_positive_error
  lean_theorems: []
  finite_computations: []
  declared_policies: []
  applications:
    - proposal_fidelity_evaluation
  open_conjectures: []
coefficient_domain: "ℝ / [0, 1]"
runtime_dependency: "None"
governance_dependency: "bounded_execution_and_authority_separation.md"
---

# Appendix: Information-Theoretic Limits and Fano Equivocation Bounds

**Status:** Mathematical Appendix (Optional Context)  
**Authority:** None. Classical information theory applied to proposal-verifier channels.  
**Admissibility Precondition:** This appendix explicitly begins **after** a joint probability distribution $P(X, Y, T)$ over task instances, proposals, and terminal outcomes has been formally admitted.

---

## 1. Joint Probability Model Definition

Let:
1. $X$ be a finite or discrete set of input task specifications,
2. $Y \in \Gamma$ be a model proposal generated according to conditional probability distribution $P_\theta(Y \mid X)$,
3. $T \in \mathbb{T}_S$ be the true underlying deterministic evaluation terminal status, where $\mathbb{T}_S$ is a finite terminal alphabet ($|\mathbb{T}_S| \ge 2$).

The joint system is modeled by the joint distribution:
$$P(X = x, Y = y, T = t) = P(X = x) P_\theta(Y = y \mid X = x) P(T = t \mid X = x, Y = y)$$

---

## 2. Fano Equivocation and Decision Error

Let $\hat{T}: \Gamma \to \mathbb{T}_S$ be any estimator or decision rule that predicts the terminal status $T$ solely from the generated proposal $Y$, without executing the independent deterministic verifier.

Let $P_e = P(\hat{T}(Y) \ne T)$ be the probability of prediction error.

### 2.1 The Exact Fano Bound
By classical information theory (Fano's Inequality), the conditional entropy (equivocation) $H(T \mid Y)$ satisfies:

$$H(T \mid Y) \le H_2(P_e) + P_e \log_2 (|\mathbb{T}_S| - 1)$$

where $H_2(p) = -p \log_2 p - (1-p) \log_2 (1-p)$ is the binary entropy function (measured in bits).

### 2.2 Mathematical Consequences

1. **Zero-Error Implication:**  
   If $H(T \mid Y) > 0$ (meaning the proposal tokens $Y$ do not completely determine the underlying verifier verdict $T$), then $P_e > 0$. An unverified proposal generator cannot achieve zero decision error whenever task verification invariants carry unobserved conditional entropy.
2. **High-Equivocation Linear Relaxation:**  
   When the equivocation exceeds 1 bit ($H(T \mid Y) > 1$), using the general bound $H_2(P_e) \le 1$ yields the linear lower bound:
   $$P_e \ge \frac{H(T \mid Y) - 1}{\log_2 |\mathbb{T}_S|}$$
   *(Derivation and example, added 2026-10-20.)* Fano with $H_2(P_e) \le 1$ gives $P_e \ge (H(T \mid Y) - 1)/\log_2(|\mathbb{T}_S| - 1)$; replacing $|\mathbb{T}_S| - 1$ by the larger $|\mathbb{T}_S|$ weakens the bound to the displayed form. Example: with $|\mathbb{T}_S| = 8$ and $H(T \mid Y) = 2$ bits, the displayed bound gives $P_e \ge 1/3$, and the sharper form gives $P_e \ge 1/\log_2 7 \approx 0.356$. For $|\mathbb{T}_S| = 2$ Fano gives $H(T \mid Y) \le H_2(P_e) \le 1$, so the relaxation never applies.
   *(Note: when $H(T \mid Y) \le 1$, this linear relaxation can become nonpositive; the exact nonlinear Fano inequality must be utilized in that regime).*

---

## 3. Claim Hygiene

1. **What this supports:** Demonstrates that under a declared joint probability distribution $P(X, Y, T)$, unverified candidate proposals cannot achieve error-free terminal prediction when conditional entropy $H(T \mid Y)$ is strictly positive.
2. **What this does not support:** Does not establish empirical error rates for uncharacterized commercial models without an empirically measured joint distribution; does not replace deterministic verifier execution.

<!-- source: math_antimorphism_and_path_inversion.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Application Note: Antimorphic Path Algebra, Contravariant Inversion, and Epistemic Diagnostics'
kind: application-reference
audience:
  - researchers
  - logicians
  - coding-agents
status: active
maturity: emerging
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - path_category
    - contravariant_inversion_functor
    - signed_graph_antimorphism
    - cycle_frustration_index
    - am_model_failure_classes
    - epistemic_quarantine_ledger
  prose_theorems:
    - path_involution_contravariance
    - identity_fixed_point_sign_reversal_impossibility
    - stationary_defect_non_contractivity
  lean_theorems: []
  finite_computations:
    - demo_1_r4_r4b_traces
    - demo_2_stoquastic_freefermion_traces
    - demo_antimorphic_reversal_6_tests
  declared_policies:
    - proposal_evaluator_strict_decoupling
  applications:
    - proposal_defect_diagnostics
    - signed_frustration_detection
    - adversarial_trace_auditing
  open_conjectures: []
coefficient_domain: "ℚ / ℤ₂"
runtime_dependency: "Chapter 01 (Difference Cuts), Chapter 09 (Spectral Shadows & Quarantine)"
governance_dependency: "None"
---

# Application Note: Antimorphic Path Algebra, Contravariant Inversion, and Epistemic Diagnostics

**Status:** Downstream Mathematical Application  
**Context:** Formulates the algebraic structure of directed path categories $\mathcal{P}(G)$, the contravariant involution functor $(-)^{\dagger}$, signed graph anti-morphisms, and the five-class taxonomy of empirical model proposals (AM-1 through AM-4, AM-FSP-2) observed in `anti_morphism_observations.md` and `demo_antimorphic_reversal`. Establishes the mathematical foundation for the Epistemic Quarantine Ledger.  
**Authority:** None. Mathematical models, category theory, and empirical trace diagnostics.

---

## 1. The Category of Directed Paths & The Inversion Functor

Let $G = (V, E, s, t)$ be a finite directed multigraph, where $V$ is a finite set of vertices, $E$ is a finite set of directed edges, and $s, t: E \to V$ are source and target maps.

### 1.1 The Free Path Category $\mathcal{P}(G)$
The path category $\mathcal{P}(G)$ is the free category generated by the graph $G$:
- **Objects:** Vertices $v \in V$.
- **Morphisms:** Finite composable sequences of edges $p = (e_1, e_2, \ldots, e_k)$ such that $t(e_i) = s(e_{i+1})$ for $1 \le i < k$, together with identity paths $\mathrm{id}_v = ()$ for each vertex $v \in V$.
- **Composition:** Concatenation of paths:
  $$(e_1, \ldots, e_k) \cdot (e_{k+1}, \ldots, e_m) = (e_1, \ldots, e_m)$$

### 1.2 The Contravariant Inversion Functor $(-)^{\dagger}$
An **antimorphic reversal** on $\mathcal{P}(G)$ is formal path inversion represented by a contravariant functor. *(Hypothesis made explicit 2026-10-20: such a functor exists on $\mathcal{P}(G)$ only when $G$ carries an edge involution $e \mapsto e^\dagger$ with $s(e^\dagger) = t(e)$ and $t(e^\dagger) = s(e)$, for example a symmetric graph. On a general directed graph the reversed edges must first be adjoined, which gives the free dagger category of [Chapter 09](09_math_reversal_spectral_shadows_and_quarantine.md), Section 1. Example: the single edge $e : 0 \to 1$ has no path $1 \to 0$ in $\mathcal{P}(G)$, so $e^\dagger$ cannot be defined there.)*

$$(-)^{\dagger}: \mathcal{P}(G) \to \mathcal{P}(G)^{\mathrm{op}}$$

satisfying the following axioms for all vertices $u, v \in V$, edges $e \in E$, and composable paths $p, q \in \operatorname{Mor}(\mathcal{P}(G))$:

1. **Object Identity:** $v^\dagger = v$ for all $v \in V$.
2. **Boundary Reversal:** If $p: u \to v$, then $p^\dagger: v \to u$, meaning:
   $$s(p^\dagger) = t(p), \qquad t(p^\dagger) = s(p)$$
3. **Contravariant Composition:**
   $$(p \cdot q)^\dagger = q^\dagger \cdot p^\dagger$$
4. **Involution Law:** The functor is an exact involution of order 2:
   $$((p)^\dagger)^\dagger = p \quad \text{for all paths } p \in \operatorname{Mor}(\mathcal{P}(G))$$
   $$(e^\dagger)^\dagger = e \quad \text{for all generating edges } e \in E$$

---

## 2. Signed Graphs, Parity & Antiferromagnetic Frustration

A **signed graph** is a triple $(G, \sigma)$ where $G = (V, E)$ is an undirected or directed graph and $\sigma: E \to \{+1, -1\}$ is an edge sign signature.

### 2.1 Cycle Sign Parity
For any cycle $C = (e_1, e_2, \ldots, e_k)$ in $G$, the net sign parity is the multiplicative product:
$$\sigma(C) = \prod_{i=1}^k \sigma(e_i) \in \{+1, -1\}$$

- **Balanced Cycle:** $\sigma(C) = +1$.
- **Frustrated (Unbalanced) Cycle:** $\sigma(C) = -1$.

**Harary Balance Theorem (Combinatorial Formulation):**  
A signed graph $(G, \sigma)$ is balanced (every cycle has $\sigma(C) = +1$) if and only if there exists a vertex bipartition $V = V_1 \cup V_2$ ($V_1 \cap V_2 = \emptyset$) such that every negative edge crosses between $V_1$ and $V_2$, and every positive edge is internal to $V_1$ or $V_2$.

### 2.2 The Frustration Index $I(G, \sigma)$
When a signed graph contains frustrated cycles ($\sigma(C) = -1$), no gauge transformation can eliminate all negative signs. The **frustration index** is the minimum number of edges whose deletion renders the graph balanced:

$$I(G, \sigma) = \min_{U \subseteq V} \left( |E(U, V \setminus U) \cap E^+| + |E(U) \cap E^-| + |E(V \setminus U) \cap E^-| \right)$$

In the cochain language of Chapter 02 over $\mathbb{F}_2$:
$$I(G, \sigma) = \min_{x \in C^0(G; \mathbb{F}_2)} \|\sigma - d_0 x\|_1 = \Phi_1([\sigma])$$
establishing that the frustration index is precisely the degree-1 quotient obstruction mass over $\mathbb{F}_2$, where $\sigma$ is encoded by $+1 \mapsto 0$, $-1 \mapsto 1$ and $\|\cdot\|_1$ means the Hamming weight (the number of non-zero entries). *(Precision added 2026-10-20.)* This is not the rational LP of Chapter 03: the minimum is a cut problem, and computing it is NP-hard in general (with all edges negative it equals $|E|$ minus the maximum cut). *Worked example:* the triangle with signs $(-1, -1, -1)$ is frustrated ($\sigma(C) = -1$). Switching one vertex flips its two edges and leaves one negative edge; no switching does better, because the cycle parity is invariant. So $I = 1$.

---

## 3. Empirical Model Proposal Failure Modes (AM-1 to AM-4, AM-FSP-2)

In the Symbol Game, autonomous model proposals are untrusted candidate sequences evaluated against host-pinned carriers. The audit of historical execution traces (`anti_morphism_observations.md`) revealed five distinct structural failure modes:

| Mode Identifier | Descriptive Name | Mathematical / Operational Definition | Host Disposition |
| :--- | :--- | :--- | :--- |
| **AM-1** | `CUT_FLAT_DEFECT` | Proposed repair cut $c$ leaves the defect unchanged: $D(s + d_0 c) = D(s)$. | Refused; non-contractive stationary proposal. |
| **AM-2** | `CUT_DEFECT_INCREASE` | Proposed repair cut $c$ strictly increases the defect: $D(s + d_0 c) > D(s)$. | Refused; counter-productive proposal. |
| **AM-3** | `PRECONDITION_INCOMPLETE` | Proposed cut support intersects undeclared or unasserted edge IDs: $\operatorname{supp}(c) \not\subseteq E_{\mathrm{asserted}}$. | Refused; prerequisite carrier elements missing. |
| **AM-4** | `STATIONARY_REPEAT` | Canonical cut proposal repeats identically ($c_t = c_{t-1}$) against an identical host state digest after a stationary result. | Refused; non-convergent loop under finite fuel. |
| **AM-FSP-2** | `WITNESS_INVALID` | Proposed mathematical witness contradicts the formal definitions of its asserted type. | Refused; mathematical contradiction. |

### 3.1 The AM-FSP-2 Fixed-Point Exclusion Theorem
A prominent example of AM-FSP-2 occurs in Fermionic Sign Problem (FSP) elimination candidates, where a model proposes an involution $\Xi: \mathcal{X} \to \mathcal{X}$ to cancel negative worldline weights.

**Definition (Sign-Reversing Involution Witness):**  
A valid sign-reversing involution witness on a signed space $(\mathcal{X}, w, \sigma)$ requires:
1. **Involution Law:** $\Xi(\Xi(x)) = x$ for all $x \in \mathcal{X}$.
2. **Fixed-Point Free on Nonzero Signs:** If $\sigma(x) \ne 0$, then $\Xi(x) \ne x$.
3. **Exact Sign Inversion:** $\sigma(\Xi(x)) = -\sigma(x)$ for all $x \in \mathcal{X}$.
4. **Weight Preservation:** $w(\Xi(x)) = w(x)$ for all $x \in \mathcal{X}$.

**Theorem (The Identity Is Not a Sign Inversion):**  
Let $\operatorname{id}: \mathcal{X} \to \mathcal{X}$ be the identity map $\operatorname{id}(x) = x$. For any state $x$ with $\sigma(x) \ne 0$:
$$\sigma(\operatorname{id}(x)) = \sigma(x) \ne -\sigma(x)$$
Therefore, the identity map cannot satisfy both condition 2 ($\Xi(x) \ne x$) and condition 3 ($\sigma(\Xi(x)) = -\sigma(x)$). In fact condition 3 alone excludes it, and condition 3 implies condition 2: if $\Xi(x) = x$ then $\sigma(x) = -\sigma(x)$, so $\sigma(x) = 0$.

*Trace Evidence:* In `demo2_r1_stoquastic_1790206807.jsonl` (Turn 6; at the source pin this file is under `atlas/coda_atlas/F004_papers/015_pfp/001_pfp_discrete_cochain_retraction_and_toy_involutions/results/`), a model proposed $\Xi = \operatorname{id}$ claiming it satisfied both fixed-point-free pairing and sign reversal. The historical unhardened runner falsely recorded `ExactCancellation`. Under hardened host discipline, this proposal is strictly refused with code `REFUSED_AM_FSP_2_WITNESS_INVALID`.

---

## 4. The Epistemic Quarantine Ledger

When an unverified claim, speculative identity, or heuristic shortcut is generated during descent, the host executes the **Epistemic Quarantine Protocol**:

```
                       ┌─────────────────────────┐
                       │ Proposed Candidate Move │
                       └────────────┬────────────┘
                                    │
                                    ▼
                       ┌─────────────────────────┐
                       │  Host Hard Boundary     │
                       │  Checker & Certifier    │
                       └────────────┬────────────┘
                                    │
                    ┌───────────────┴───────────────┐
                    ▼                               ▼
         [ Verified in ℚ / Lean ]       [ Contradicted or Speculative ]
                    │                               │
                    ▼                               ▼
       ┌────────────────────────┐      ┌─────────────────────────┐
       │ Admitted Carrier State │      │ Epistemic Quarantine    │
       │ AuthorityEffect: None  │      │ Ledger (Fenced Record)  │
       └────────────────────────┘      └─────────────────────────┘
```

### 4.1 Quarantine Schema Invariants
Each quarantined entry records:
1. `trace_id`: The immutable identifier of the executing run.
2. `candidate_digest`: SHA-256 hash of the exact raw bytes submitted by the proposer.
3. `host_state_digest`: SHA-256 hash of the sealed host state prior to the proposal.
4. `finding_class`: One of `AM-1`, `AM-2`, `AM-3`, `AM-4`, `AM-FSP-2`, or `SPECULATIVE_PROMOTION`.
5. `quarantine_disposition`: `QUARANTINED_DIAGNOSTIC`.

Quarantined proposals are preserved in the permanent audit record for defect analysis but are strictly prevented from mutating host state, updating boundary potentials, or claiming terminal success.

---

## 5. Claim Hygiene & Artifact Boundary

1. **What this document supports:**
   - Formalizes the path category $\mathcal{P}(G)$ and contravariant inversion functor $(-)^{\dagger}$ with $((e)^\dagger)^\dagger = e$.
   - Formulates the exact five-mode failure taxonomy (AM-1 through AM-4, AM-FSP-2) observed in historical model traces.
   - Shows that an identity map cannot serve as a sign-reversing involution witness.

2. **What this document does NOT support:**
   - Does not establish that all model failure modes are exhausted by AM-1 through AM-4.
   - Does not show that heuristic prompt cues ensure convergence or eliminate all non-contractive proposals.

3. **Narrowest defensible claim:**
   - Contravariant path inversion defines an involution on the free path category $\mathcal{P}(G)$, and checking proposed candidate moves against explicit host contract predicates isolates stationary, increasing, incomplete, and contradictory proposals into a deterministic quarantine ledger.

4. **Next test needed:**
   - Implement an automated mutation test suite generating synthetic AM-1 through AM-4 candidate packets and verifying 100% rejection across all four host roots.

<!-- source: math_challenges_and_demos_crosswalk.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Mathematical Crosswalk: 143 Challenges, 30 Demos, and the 10-Chapter Canonical Spine'
kind: mathematical-reference
audience:
  - researchers
  - curriculum-designers
  - software-engineers
  - coding-agents
status: active
maturity: canonical
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - mathematical_crosswalk_mapping
    - challenge_tier_taxonomies
    - demo_operational_tiers
  prose_theorems:
    - cross_layer_namespace_separation
    - demo_challenge_spine_completeness
  lean_theorems: []
  finite_computations:
    - 143_challenge_specifications_catalog
    - 30_demo_suites_inventory
  declared_policies:
    - strict_namespace_separation
  applications:
    - educational_curriculum_navigation
    - research_verification_tracking
  open_conjectures: []
coefficient_domain: "ℚ / ℤ / ℂ"
runtime_dependency: "All 10 Canonical Math Chapters (MATH-00 through MATH-09)"
governance_dependency: "None"
---

# Mathematical Crosswalk: 143 Challenges, 30 Demos, and the 10-Chapter Canonical Spine

**Status:** Canonical Mathematics & Engineering Crosswalk  
**Context:** Establishes the bi-directional mapping between the 10-chapter canonical mathematics spine of the Symbol Game (`1_symbol_game_math/`), the 30 executable demo packages (`pilots/demo_003/`), the 143 challenge specifications (`pilots/demo_004/`), and the 10 modular application notes.

> **Path check (2026-10-20, pin `c419cc6beb`).** The spine is this folder, `education/documentation/004_oepfp/math/`. Neither `pilots/demo_003/` nor `pilots/demo_004/` exists under `education/` at the pin; copies appear only inside evidence snapshots. Some packages now live elsewhere: challenge packages such as `c051_exact_lp_solver_with_duals`, `c052`–`c055` and `c059` are under `adversary/tests/pilots/`; demos `demo_3`, `demo_antimorphic_reversal`, `demo_eis_failure_classes` and `demo_token_frontier` are under `atlas/coda_atlas/F004_papers/015_pfp/003_pfp_host_admitted_failure_detectors/demos/`; challenge tests are under `pfp/tests/demo_004/`. The counts 143 and 30 were not recounted. Treat the demo and challenge columns as a historical map.  
**Authority:** None. Definitional and navigational crosswalk.

---

## 1. Cross-Layer Architecture & Namespace Discipline

The Symbol Game estate enforces strict cross-layer namespace separation:

$$\boxed{ \text{Math Chapter } (\text{MATH-}k) \iff \text{Carrier / Geometry} \iff \text{Demos } (\text{DEMO-}j) \iff \text{Challenges } (\text{C/G/W-}m) }$$

```
                                  [ 10-CHAPTER CANONICAL MATH SPINE ]
                                  (MATH-00 through MATH-09 in 1_symbol_game_math)
                                                 │
                        ┌────────────────────────┴────────────────────────┐
                        ▼                                                 ▼
          [ 10 DOWNSTREAM APPLICATION NOTES ]            [ 30 REPLAYABLE DEMOS ]
          (Regge, BQNF, Polygraphs, MUB(6),              (demo_1 .. demo_12, mub6,
           Antimorphisms, Decoders, EIS)                  token_frontier, polygraph)
                        │                                                 │
                        └────────────────────────┬────────────────────────┘
                                                 ▼
                                   [ 143 RESEARCH CHALLENGES ]
                                   (100 C-series, 25 G-series, 18 W-series)
```

---

## 2. Master Mapping: Canonical Math Chapters to Demos & Challenges

| Chapter | Title & Primary Mathematical Topic | Carrier / Invariant | Associated Demos | Primary Challenge Packages |
| :---: | :--- | :--- | :--- | :--- |
| **MATH-00** | [`00_math_scope_provenance_and_notation.md`](./00_math_scope_provenance_and_notation.md)<br>*Scope, Provenance, and Notation* | Namespace firewall, 7-grade claim taxonomy, naming pressure $NP(n)$. | `mssn/trajectory.py`, `demo_system_coverage` | **C100** (Metatheory), **G01–G25** (Genesis pins), **W10** (Primitive Axiomatics). |
| **MATH-01** | [`01_math_difference_cuts_and_rigidity.md`](./01_math_difference_cuts_and_rigidity.md)<br>*Primitive Difference, Cuts & Rigidity* | Formal ground `<>`, difference relation $R_{\mathrm{diff}}$, directed cut $D_2$ rigidity, symmetric link $S_2$. | `demo_1` (3-cycle cut descent), `demo_2` (stoquastic cuts) | **C001–C010** (Attention & carriers), **W01** (Event structures), **W04** (Clock packets). |
| **MATH-02** | [`02_math_cochain_complexes_repairs_and_quotients.md`](./02_math_cochain_complexes_repairs_and_quotients.md)<br>*Cochain Complexes, Repairs & Quotients* | Graded complex $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$, exact repairs $B^1$, quotient space $Q^1 = C^1 / \operatorname{im}(d_0)$. | `demo_4` ($b_1=1$), `demo_5` ($b_1=2, 4$), `demo_cohomology_battery` | **C011** (Cycle-rank coboundary repair), **C013** (Smith Normal Form), **W02** (Matroid circulation). |
| **MATH-03** | [`03_math_obstruction_mass_duality_and_exact_lp.md`](./03_math_obstruction_mass_duality_and_exact_lp.md)<br>*Obstruction Mass, Duality & Exact LP* | $\ell^1$ quotient obstruction mass $\Phi_1$, closure diagnostic $\Gamma_2$, dual witnesses in $\mathbb{Q}$, zero-gap certification. | `demo_4` (LP weak duality gap $= 0$), `demo_6` ($\Phi_2$), `demo_7` ($\Phi_3$) | **C051** (Exact LP with dual certificates), **C052** (Max-flow min-cut), **W11** (Fenchel-Rockafellar duality). |
| **MATH-04** | [`04_math_minimal_representatives_and_hodge.md`](./04_math_minimal_representatives_and_hodge.md)<br>*Minimal Representatives & Hodge Decomposition* | Discrete Hodge $C^1 = \operatorname{im}(d_0) \oplus \mathcal{H}^1 \oplus \operatorname{im}(d_1^*)$, minimal representatives, maximal-sparsity face selector $\Pi_1$. | `demo_5` (Kagome flux coupling), `bqnf_cochain_views` | **C014** (Discrete Hodge decomposition), **C018** (Signed graph frustration), **C019** ($H^2$ obstructions). |
| **MATH-05** | [`05_math_contexts_observers_and_detector_adequacy.md`](./05_math_contexts_observers_and_detector_adequacy.md)<br>*Contexts, Observers & Non-Factorization* | Context categories $\mathcal{C}_n$, observer tuple $\mathcal{O}$, calibration fixtures, Mechanized Non-Factorization (`PaperER007.lggr`). | `demo_8` (Sheaf descent on $U_1 \cap U_2$), `demo_10` (Monotonic authorization) | **C012** (Cellular sheaf $H^0, H^1$), **C087** (MHC partial views), **W05** (Čech gluing), **W12–W13** (LGGR I–VI). |
| **MATH-06** | [`06_math_extension_descent_and_lift_contracts.md`](./06_math_extension_descent_and_lift_contracts.md)<br>*Extension, Descent & Lift Contracts* | Graded lift contract $\Lambda_n = (w, E, m, F_n, U_n, I_n^\bullet, \pi)$, syntax retraction $U_n \circ F_n = \mathrm{id}$, invariant skeleton $\operatorname{Skel}_n$. | `demo_tower_lift`, `mssn/trajectory.py` (up-lift $u_n$, retraction $d_n$) | **C049** (Universal category constructions), **W03** (Double category descent), **W09** (Terminal profile transport). |
| **MATH-07** | [`07_math_filtered_diagrams_persistence_and_survivors.md`](./07_math_filtered_diagrams_persistence_and_survivors.md)<br>*Filtered Diagrams & Persistent Survivors* | Conditional filtered diagrams $D: (\mathbb{N}, \le) \to \mathbf{FinSym}$, directed colimit cohomology $H^1_\infty$, survivor monoid $\mathcal{H}$, $\zeta_{\mathrm{surv}}(z)$. | `mssn` (101-stage tower evaluation), `demo_cohomology_battery` | **C015** (Persistent homology barcodes), **C047** (Generating-function discovery), **W07** (Semiring path lumpability). |
| **MATH-08** | [`08_math_transfer_operators_periodic_orbits_and_zeta.md`](./08_math_transfer_operators_periodic_orbits_and_zeta.md)<br>*Transfer Operators & Orbit Zeta Functions* | De Bruijn graph $B(2,1)$, transfer matrix $A = \begin{pmatrix}1&1\\1&1\end{pmatrix}$, entropy $\log 2$, Artin-Mazur zeta $\zeta_A(z) = (1-2z)^{-1}$, primitive orbits $\pi(n)$. | `demo_8` (transfer operator trace), `demo_trajectory` | **C047** (Recurrence discovery), **C066** (Boolean GRN attractors), **W08** (Discrete isometry reconstruction). |
| **MATH-09** | [`09_math_reversal_spectral_shadows_and_quarantine.md`](./09_math_reversal_spectral_shadows_and_quarantine.md)<br>*Reversal, Spectral Shadows & Quarantine* | Graph orientation reversal, Ihara zeta completed functional equation, Alon-Boppana bound, Ramanujan graphs ($|\lambda| \le 2\sqrt{q}$), quarantine ledger. | `demo_antimorphic_reversal`, `demo_3_mub6`, `demo_adversary_tribunal` | **C021–C030** (Quantum stabilizers), **C081–C090** (OEEIS immunity), **W16–W17** ($SO(k)$ gauge rigidity). |

---

## 3. Downstream Mathematical Application Notes

The 10 modular application notes housed in `1_symbol_game_math/` map directly to specialized demo suites and challenge clusters:

| Document | Primary Mathematical Focus | Grounded Demos | Target Challenges |
| :--- | :--- | :--- | :--- |
| [`bqnf_cochain_views.md`](./bqnf_cochain_views.md) | Boundary-Quotient Normal Form (BQNF), discrete Hodge view maintenance, SQL schema cochains. | `demo_2` (BQNF $\alpha/\lambda$) | **C059** (SQL 3VL synthesis), **C077** (Ledger reconciliation as $H^1$). |
| [`math_regge_geometry_and_holonomy.md`](./math_regge_geometry_and_holonomy.md) | Discrete 4D Regge calculus, signed Cayley-Menger nondegeneracy, $\mathrm{SO}(4)$ parallel transport, non-Abelian Bianchi identity. | `demo_mub6_regge` | **C017** (Nonabelian lattice holonomy), **C038** (Regge combinatorial curvature). |
| [`information_theoretic_limits.md`](./information_theoretic_limits.md) | Fano's inequality, equivocation lower bounds on unverified proposal prediction, channel capacity. | `demo_token_frontier` | **C001–C010** (Attention & decoding), **C070** (Self/nonself cover). |
| [`bounded_execution_and_authority_separation.md`](./bounded_execution_and_authority_separation.md) | Proposer/verifier authority separation, sufficient composite bounded-execution condition, terminal sum type $\mathbb{T}_S$, evaluation-state cycle breaking. | `demo_adversary_tribunal` | **C100** (Metatheory authority preservation), **W09** (Terminal profile transport). |
| [`math_higher_cochains_and_bianchi_obstructions.md`](./math_higher_cochains_and_bianchi_obstructions.md) | Graded complexes $C^k \xrightarrow{d_k} C^{k+1}$, all-degree nilpotence, discrete Bianchi $d_2 d_1 = 0$, $\Phi_k([H])$, Green-Schwarz anomaly $d_3 H = \operatorname{Tr}(F \smile F)$. | `demo_6` ($b_2=1, 2$), `demo_7` ($b_3=1$), `demo_9` ($b_4=1$), `demo_11`, `demo_12` | **C013** (Homology torsion), **C016** (Cup products), **C019** ($H^2$ obstructions), **C031–C032** (Anomaly cancellation). |
| [`math_antimorphism_and_path_inversion.md`](./math_antimorphism_and_path_inversion.md) | Free path category $\mathcal{P}(G)$, contravariant involution $((p)^\dagger)^\dagger = p$, signed graph frustration, failure modes AM-1..AM-4, AM-FSP-2. | `demo_antimorphic_reversal`, `antimorphism_farm` | **C018** (Signed graph frustration), **C090** (Antimorphism farm to judge). |
| [`math_polygraph_rewriting_and_confluence.md`](./math_polygraph_rewriting_and_confluence.md) | 2-polygraphs $(\Sigma_0, \Sigma_1, \Sigma_2)$, 2-cell rewrites $u \Rightarrow v$, step continuity, divergent peaks, Newman's lemma, Level 11 stage floor. | `demo_polygraph_confluence` | **C046** (Knuth-Bendix completion), **C050** (Equational theorem proving). |
| [`math_constrained_decoding_and_token_frontiers.md`](./math_constrained_decoding_and_token_frontiers.md) | Simplex $\ell_1$ invariance theorem ($\|p\|_1 \equiv 1$), syntax-directed logit masking, Bayesian re-normalization, zero-retained-mass fail-stop, Three-Layer Sovereignty. | `demo_token_frontier`, `attention_sparse_output_boundary.md` | **C001–C005** (Attention & grammar masks), **C006** (Host scratch space). |
| [`math_quantum_mub_and_stabilizers.md`](./math_quantum_mub_and_stabilizers.md) | Finite MUB condition, $d=6$ composite obstruction, Segre variety corner minors, Deltoid cusp 6-cycle holonomy $\Gamma = 12133/5000 > 0$, Pauli stabilizer geometry. | `demo_3_mub6`, `demo_q40_quantum_solver` | **C021** (Q40-R synthesis), **C022** (Stabilizer distance), **C025** (MUB prime power). |
| [`math_epistemic_immune_system_and_negative_selection.md`](./math_epistemic_immune_system_and_negative_selection.md) | Artificial immune systems, sealed Self-Panel $S$, Negative Selection Algorithm (NSA), Two-Signal Activation Gate ($\text{Signal}_1 \land \text{Signal}_2$), Treg tolerance. | `demo_eis_failure_classes`, `demo_4e_cogsci_autopoiesis` | **C081** (Thymus self-panel), **C082** (Two-signal danger gate), **C083** (Clonal maturation). |

---

## 4. Challenge Estate Domains & Upgrades Summary

The 143 challenges in `pilots/demo_004/` (historical path) span 12 thematic clusters, A to L (corrected 2026-10-20 from "10"; the table lists 12 rows, with 100 C-series, 25 G-series and 18 W-series challenges):

```
+─────────────────────────────────────────────────────────────────────────────────────────────+
|                                143 CHALLENGES IN THE ESTATE                                 |
+──────────────────────────┬──────────────────────────┬───────────────────────────────────────+
| DOMAIN                   | CHALLENGE RANGE          | KEY CONCEPTS & GOVERNING EQUATIONS     |
+──────────────────────────┼──────────────────────────┼───────────────────────────────────────+
| A. Mechanism & Decoders  | C001 – C010 (10)         | Key attention masks, logit projection, KV surgery |
| B. Cohomology & Sheaves  | C011 – C020 (10)         | Coboundary repair, cellular sheaves, Smith Normal Form|
| C. Quantum Information   | C021 – C030 (10)         | Q40 stabilizer distance, Clifford synthesis, exact MUB|
| D. Physics & M-Theory    | C031 – C040 (10)         | Anomaly-free U(1), 6D SUGRA, Calabi-Yau Hodge numbers |
| E. Formal Math & Logic   | C041 – C050 (10)         | Lean 4 finite lemmas, SAT DRAT/LRAT, Knuth-Bendix    |
| F. Program Synthesis     | C051 – C060 (10)         | Exact LP Farkas duals, Bareiss fraction-free, SQL 3VL |
| G. Chemistry & Biology   | C061 – C070 (10)         | Reaction network deficiency, kinetic proofreading     |
| H. Economics & Markets   | C071 – C080 (10)         | Nash equilibria, Fisher market, arbitrage holonomy    |
| I. OEEIS Epistemic Immune| C081 – C090 (10)         | Thymus self-panel, Two-Signal danger, clonal affinity |
| J. Metatheory & Genesis  | C091 – C100 (10)         | Modal logic, cut elimination, AuthorityEffect: None   |
| K. Genesis (19L57G1)     | G01 – G25 (25)           | Cut census 2^(n-2), Alpha Engine, H3V7N5QF           |
| L. Witnessed Difference  | W01 – W18 (18)           | Retention packets, LGGR I–VI, SO(k) gauge rigidity     |
+──────────────────────────┴──────────────────────────┴───────────────────────────────────────+
```

---

## 5. Claim Hygiene & Artifact Boundary

1. **What this document supports:**
   - Provides a comprehensive, navigable 1-to-1 crosswalk between the canonical 10-chapter mathematics spine (`1_symbol_game_math/`), all 30 executable demos (`pilots/demo_003/`), all 143 research challenges (`pilots/demo_004/`), and all 10 downstream application notes.
   - Enforces cross-layer namespace separation ($\text{MATH-}k \neq \text{DEMO-}j \neq \text{C-}m$).

2. **What this document does NOT support:**
   - Does not assert that planned challenges without retained runs (`planned` status) have been scored or solved.
   - Does not mint operational authority for mathematical proofs.

3. **Narrowest defensible claim:**
   - The tables in this document accurately catalog the current cross-layer dependencies and conceptual mappings connecting the Symbol Game mathematical documentation, demo packages, and challenge specifications in this repository.

4. **Next test needed:**
   - Verify all file links in this crosswalk via the documentation integrity validator (`docs_integrity.py validate`).

<!-- source: math_constrained_decoding_and_token_frontiers.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Application Note: Constrained Decoding, Attention-Sparse Output Boundaries, and Token Frontiers'
kind: application-reference
audience:
  - researchers
  - ml-engineers
  - logicians
  - coding-agents
status: active
maturity: emerging
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - autoregressive_token_simplex
    - simplex_l1_invariance
    - token_frontier_admissible_set
    - bayesian_logit_mask_projection
    - retained_probability_mass
    - fail_stop_zero_mass_refusal
    - three_layer_sovereignty_boundary
  prose_theorems:
    - l1_norm_constant_on_probability_simplex
    - exact_mass_conservation_and_renormalization
    - token_membership_insufficient_for_witness_validity
  lean_theorems: []
  finite_computations:
    - demo_token_frontier_5_tests
    - demo_token_frontier_8_point_mutation
    - attention_entropy_kv_norm_receipt
  declared_policies:
    - zero_float_in_rational_probabilities
    - fail_stop_zero_retained_mass
  applications:
    - syntax_directed_constrained_generation
    - grammar_enforced_wire_decoding
    - layer_separated_evaluation_fences
  open_conjectures: []
coefficient_domain: "ℚ ∩ [0, 1] / ℝ"
runtime_dependency: "Chapter 00 (Scope & Notation), Chapter 03 (Obstruction Mass & LP Duality)"
governance_dependency: "None"
---

# Application Note: Constrained Decoding, Attention-Sparse Output Boundaries, and Token Frontiers

**Status:** Downstream Mathematical Application  
**Context:** Formulates the mathematical foundations of constrained neural decoding, dynamic logit masking, Bayesian re-normalization, the $\ell_1$ norm invariance theorem on the probability simplex, and the Three-Layer Sovereignty Boundary. Grounded in `attention_sparse_output_boundary.md` (not found at source pin `c419cc6beb`, 2026-10-20), `demo_token_frontier` (now at `atlas/coda_atlas/F004_papers/015_pfp/003_pfp_host_admitted_failure_detectors/demos/demo_token_frontier/`), and Challenges C001–C010.  
**Authority:** None. Probability theory, discrete optimization, and runtime boundary contracts.

---

## 1. Autoregressive Generation & The Probability Simplex

Let $V$ be a finite token vocabulary of size $|V| = N$. Let $x_{<t} = (x_1, x_2, \ldots, x_{t-1}) \in V^*$ be an admitted prompt prefix.

### 1.1 Unconstrained Model Distribution
An autoregressive model parameterized by weights $\theta$ maps prefix $x_{<t}$ to an unnormalized logit vector $z_t \in \mathbb{R}^{|V|}$. The standard softmax operator produces a probability distribution over the standard probability simplex:

$$\Delta(V) = \left\{ p \in \mathbb{R}^{|V|} : p_v \ge 0 \; \forall v \in V, \; \sum_{v \in V} p_v = 1 \right\}$$

defined by:
$$p(v \mid x_{<t}) = \frac{\exp(z_t(v))}{\sum_{u \in V} \exp(z_t(u))}$$

---

## 2. Mathematical Correction: The Simplex $\ell_1$ Invariance Theorem

A common informal heuristic in machine learning suggests adding an $\ell_1$ penalty to an output distribution $\lambda \|p\|_1$ to "induce sparsity in the output token distribution". This claim contains a mathematical contradiction:

### 2.1 The Invariance Theorem
**Theorem ($\ell_1$ Constant on Probability Simplex):**  
For any vector $p \in \Delta(V)$, its $\ell_1$ norm satisfies:
$$\|p\|_1 = \sum_{v \in V} |p_v| = \sum_{v \in V} p_v = 1$$
identically.

*Corollary (Ineffectiveness of $\ell_1$ Penalty on Simplex):*  
Adding an $\ell_1$ penalty $\lambda \|p\|_1$ to any objective over $\Delta(V)$ produces:
$$\min_{p \in \Delta(V)} \mathcal{L}(p) + \lambda \|p\|_1 \equiv \min_{p \in \Delta(V)} \mathcal{L}(p) + \lambda$$
Because $\lambda$ is a constant independent of $p$, its gradient $\nabla_p (\lambda \|p\|_1) = \mathbf{0}$ on the tangent space of the simplex. It cannot alter the optimum, cannot collapse entropy, and cannot induce token support sparsity.

### 2.2 Genuine Support Restriction vs. Steering
- **Constant Penalty:** Soft $\ell_1$ on $p \in \Delta(V)$ is mathematically inert.
- **Finite Logit Bias:** A finite additive shift $z'(v) = z(v) + b_v$ (e.g. OpenAI `logit_bias`) perturbs the relative probabilities $p(v) \propto \exp(z(v) + b_v)$, acting as a steering parameter. However, because $\exp(z(v) + b_v) > 0$ for all finite $b_v \in \mathbb{R}$, the support remains full: $\operatorname{supp}(p) = V$.
- **Exact Support Projection:** True sparsity requires an exact face projection setting $z(v) = -\infty$ for all $v \notin K$, restricting the support strictly to a subset face $\Delta(K) \subset \Delta(V)$.

---

## 3. TokenFrontier: Syntax-Directed Dynamic Logit Masking

The `TokenFrontier` architecture implements exact support restriction guided by a deterministic formal grammar or automaton.

### 3.1 The Admissible Token Frontier
Let $S$ be the current operational state of a deterministic finite automaton (DFA) or pushdown automaton (PDA) tracking the parse tree of the generation prefix $x_{<t}$.

The **admissible token frontier** is the state-dependent subset:
$$V_{\mathrm{valid}}(S) \subseteq V$$
containing all tokens that can legally extend the prefix without violating the language syntax. The complement set:
$$V_{\mathrm{invalid}}(S) = V \setminus V_{\mathrm{valid}}(S)$$
has cardinality $|V| - |V_{\mathrm{valid}}(S)|$ and represents all syntactically forbidden continuations.

### 3.2 The Masked Logit Projection
The decoding engine applies an exact projection operator $\Pi_S: \mathbb{R}^{|V|} \to \overline{\mathbb{R}}^{|V|}$:

$$(\Pi_S z)_v = \begin{cases} z_v & \text{if } v \in V_{\mathrm{valid}}(S) \\ -\infty & \text{if } v \notin V_{\mathrm{valid}}(S) \end{cases}$$

Under softmax evaluation, $\exp(-\infty) = 0$, ensuring that all forbidden tokens receive probability identically zero.

---

## 4. Probability Mass Conservation & Bayesian Re-Normalization

When sampling from the constrained frontier, the base unconstrained probabilities must be conditioned on the event that the emitted token belongs to $V_{\mathrm{valid}}(S)$.

### 4.1 Retained Probability Mass
Let $P_{\mathrm{base}}(t)$ denote the base probability of token $t \in V$ emitted by the language model. The **retained probability mass** is:

$$M_{\mathrm{retained}} = \sum_{t \in V_{\mathrm{valid}}(S)} P_{\mathrm{base}}(t) \in [0, 1]$$

### 4.2 Bayesian Conditioning
By Bayes' rule, the conditional probability of token $t$ given admissibility is:

$$\boxed{P_{\mathrm{constrained}}(t) = P(t \mid t \in V_{\mathrm{valid}}(S)) = \begin{cases} \frac{P_{\mathrm{base}}(t)}{M_{\mathrm{retained}}} & \text{if } t \in V_{\mathrm{valid}}(S) \\ 0 & \text{if } t \notin V_{\mathrm{valid}}(S) \end{cases}}$$

**Conservation Theorem:**  
Under Bayesian conditioning with $M_{\mathrm{retained}} > 0$:
$$\sum_{t \in V_{\mathrm{valid}}(S)} P_{\mathrm{constrained}}(t) = \sum_{t \in V_{\mathrm{valid}}(S)} \frac{P_{\mathrm{base}}(t)}{M_{\mathrm{retained}}} = \frac{1}{M_{\mathrm{retained}}} \sum_{t \in V_{\mathrm{valid}}(S)} P_{\mathrm{base}}(t) = \frac{M_{\mathrm{retained}}}{M_{\mathrm{retained}}} = 1$$

### 4.3 Fail-Stop Boundary: Zero Retained Mass
If the base model places zero probability on every syntactically legal token ($M_{\mathrm{retained}} = 0$), division by zero occurs. The engine refuses to hallucinate or default to an unconstrained token. It halts immediately and returns a typed refusal:

$$\operatorname{Refusal}(\text{ZeroRetainedMassError: Retained probability mass is exactly zero})$$
with code `DecodingRefusalCode.ZERO_RETAINED_MASS` (defined in [`pfp/domain/decoding/errors.py`](../../../../pfp/domain/decoding/errors.py); the entity is `TokenFrontier` in [`token_frontier.py`](../../../../pfp/domain/decoding/token_frontier.py), read 2026-10-20).

*When can the mass be zero? (2026-10-20)* Under an exact softmax every token has probability $\exp(z_v)/\sum_u \exp(z_u) > 0$, so $M_{\mathrm{retained}} = 0$ happens only when $V_{\mathrm{valid}}(S) = \varnothing$ or when the base distribution has already been truncated or rounded (top-$k$, top-$p$, quantized probabilities). *Worked example:* base probabilities $(1/2, 1/3, 1/6)$ on tokens $(a, b, c)$ with $V_{\mathrm{valid}} = \{b, c\}$ give $M_{\mathrm{retained}} = 1/3 + 1/6 = 1/2$ and constrained probabilities $(0, 2/3, 1/3)$, which sum to 1. With $V_{\mathrm{valid}} = \{c\}$ after a top-2 truncation that zeroed $c$, the mass is 0 and the engine refuses.

### 4.4 Exact Rational Arithmetic
To prevent floating-point drift from violating probability conservation ($\sum p_i \ne 1$) or falsely triggering zero-mass errors, all probabilities in the canonical `TokenFrontier` implementation are represented as exact irreducible rational fractions (a softmax of rational logits is generally irrational, so these rationals are supplied or rounded base probabilities, and the exactness applies to the conditioning step):
$$P(t) = \frac{p_t}{q_t} \in \mathbb{Q} \cap [0, 1], \qquad \gcd(p_t, q_t) = 1, \quad q_t > 0$$

---

## 5. The Three-Layer Sovereignty Boundary

The relationship between neural model activations, decoding controls, and formal mathematical truth is governed by the **Three-Layer Sovereignty Boundary**:

```
+-----------------------------------------------------------------------------------+
| LAYER 1: Internal Model Computation (Hidden States, Attention Heads, KV Caches)   |
| Interventions: Attention key masking, activation patching, steering vectors.      |
| Epistemic Status: Heuristic internal routing. No proof or correctness claim.      |
+-----------------------------------------+-----------------------------------------+
                                          |
+-----------------------------------------v-----------------------------------------+
| LAYER 2: Token Selection & Decoding Frontier (Logits, Logit Biases, TokenFrontier)|
| Interventions: Logit masking (-inf), JSON schema projection, BNF grammar guards.  |
| Epistemic Status: Enforces surface syntax. A schema-valid output is still untrusted|
| candidate data (e.g. 3+4 -> 555555 under digit-only mask).                        |
+-----------------------------------------+-----------------------------------------+
                                          |
+-----------------------------------------v-----------------------------------------+
| LAYER 3: Sovereign Host Evaluation & Certifiers (Exact Rational Checks, Lean 4)  |
| Interventions: Obstruction mass Phi_k, Bianchi defect Gamma_k, duality certificates|
| Epistemic Status: SOVEREIGN. Recomputes all checks independently from scratch.     |
| Terminal Status: Only Layer 3 can assign ACCEPT, REJECT, or REFUSAL.              |
+-----------------------------------------------------------------------------------+
```

### 5.1 Token Membership Does Not Certify Correctness
A crucial consequence of Layer 2 / Layer 3 separation is that **surface syntax compliance is not mathematical truth**:
- In local tests (`attention_sparse_output_boundary.md`), restricting Qwen2.5-0.5B to digit tokens via an exact logit mask when queried on `3+4` caused the model to emit `555555`.
- The output was 100% syntactically valid under the token mask, but 100% false mathematically.
- Layer 3 alone parses the output, checks the witness arithmetic, and rejects the result.

---

## 6. Claim Hygiene & Artifact Boundary

1. **What this document supports:**
   - Shows that the $\ell_1$ norm is constant ($=1$) on the probability simplex $\Delta(V)$ and cannot induce probability support sparsity.
   - Demonstrates exact Bayesian re-normalization of language model output logits over dynamic grammar frontiers.
   - Formalizes the fail-stop refusal when retained mass reaches zero.
   - Establishes the Three-Layer Sovereignty Boundary.

2. **What this document does NOT support:**
   - Does not establish that attention key masking ensures reduced hidden state rank or dimensional collapse without explicit singular value spectrum measurements.
   - Does not claim that constrained decoding alone can solve undecidable or NP-hard search problems.

3. **Narrowest defensible claim:**
   - On a finite vocabulary $V$ and grammar state $S$, setting logits outside $V_{\mathrm{valid}}(S)$ to $-\infty$ strictly restricts the output support to $V_{\mathrm{valid}}(S)$, preserves exact conditional probability mass over $\mathbb{Q}$ when $M_{\mathrm{retained}} > 0$, and provides surface syntax adherence while leaving semantic validity to independent Layer 3 checking.

4. **Next test needed:**
   - Measure activation singular value spectra and effective ranks across 100 open-weights prompts to empirically test whether attention masking produces low-dimensional internal representations.

<!-- source: math_epistemic_immune_system_and_negative_selection.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Application Note: Epistemic Immune System, Negative Selection, and Two-Signal Danger Gates'
kind: application-reference
audience:
  - researchers
  - cognitive-systems-engineers
  - security-architects
  - coding-agents
status: active
maturity: emerging
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - proposal_state_space
    - sealed_self_panel
    - nonself_defect_space
    - detector_predicate_space
    - thymus_negative_selection_gate
    - two_signal_danger_activation
    - clonal_affinity_maturation
    - treg_peripheral_tolerance
  prose_theorems:
    - self_panel_zero_false_positive_soundness
    - two_signal_autoimmune_suppression
    - bounded_affinity_maturation_convergence
  lean_theorems:
    - lean4/ThymusScreening.lean::Oeeis.Thymus.sound_all_iff
    - lean4/ThymusScreening.lean::Oeeis.Thymus.never_rejects_all_iff
    - lean4/ThymusScreening.lean::Oeeis.Thymus.both_all_iff
    - lean4/ThymusScreening.lean::Oeeis.Thymus.thymus_admit_iff
    - lean4/ThymusScreening.lean::Oeeis.Thymus.self_panel_soundness
    - lean4/ThymusScreening.lean::Oeeis.Thymus.self_panel_sound_for_every_panel
  finite_computations:
    - c081_thymus_self_panel_autoimmunity
    - c082_two_signal_danger_prompt_injection
    - c083_clonal_affinity_maturation_budget
    - c084_treg_peripheral_tolerance
    - demo_eis_failure_classes
  declared_policies:
    - sealed_self_panel_immutability
    - danger_signal_host_independence
  applications:
    - automated_antibody_admission
    - prompt_injection_containment
    - autoimmune_guardrail_prevention
  open_conjectures: []
coefficient_domain: "Boolean Logic / Information Theory"
runtime_dependency: "Chapter 01 (Difference Cuts), Chapter 05 (Contexts & Observers)"
governance_dependency: "None"
---

# Application Note: Epistemic Immune System, Negative Selection, and Two-Signal Danger Gates

**Status:** Downstream Mathematical Application  
**Context:** Formulates the mathematical foundation of the engine Epistemic Immune System (OEEIS): detector state spaces, the sealed Self-Panel, the Negative Selection Algorithm (NSA), the Two-Signal Danger Activation Gate, and Clonal Selection with Regulatory T-Cell (Treg) peripheral tolerance. Grounded in `MASTER_DEMO_VISION_SYMBOL_GAME_OEWAS_EIS.md` (not found at source pin `c419cc6beb`, 2026-10-20), `demo_eis_failure_classes` (now at `atlas/coda_atlas/F004_papers/015_pfp/003_pfp_host_admitted_failure_detectors/demos/demo_eis_failure_classes/`), and Challenges C081–C090.  
**Authority:** None. Artificial immune system models and host boundary verification.

---

## 1. Mathematical Formalism of Epistemic Immune Detection

Let $\mathcal{X}$ be the discrete space of all syntactic artifacts, code proposals, prompt strings, and mathematical candidate proofs expressible in a given environment.

### 1.1 Partition of the State Space: Self vs. Non-Self
The state space $\mathcal{X}$ is partitioned into two fundamental disjoint classes:
1. **The Self Space ($S \subset \mathcal{X}$):** The set of all legitimate, healthy, and correct artifacts (e.g. verified Lean 4 proofs, valid Clean Architecture ports, standard mathematical definitions, and canonical prompt templates).
2. **The Non-Self Space ($\mathcal{N} = \mathcal{X} \setminus S$):** The set of defect-bearing, hallucinatory, malicious, or erroneous artifacts (e.g. prompt injections, un-recomputed bindings, circular logic, and false witnesses).

In practice, full $S$ is unbounded. The system operates on a **Sealed Self-Panel** $S_{\mathrm{sealed}} \subset S$ consisting of $K$ certified benchmark cases:
$$S_{\mathrm{sealed}} = \{ s_1, s_2, \ldots, s_K \}$$
which must never be flagged as defective.

### 1.2 The Detector Predicate Space $\mathcal{D}$
A **detector** (or candidate antiskill/antibody) is a computable predicate:
$$d: \mathcal{X} \to \{0, 1\}$$
where $d(x) = 1$ denotes a positive defect detection, and $d(x) = 0$ denotes non-detection (tolerated).

---

## 2. The Negative Selection Algorithm (NSA) & The Thymus Gate

In biological immunology (Burnet 1959, Forrest et al. 1994), immature T-cells undergo negative selection in the thymus: any cell that reacts against the body's own peptides is destroyed before entering circulation. In the Symbol Game, this prevents security and truth guards from destroying legitimate code or valid syntax (autoimmune collapse).

### 2.1 The Thymus Filtration Gate
Let $D_{\mathrm{cand}} = \{ d_1, d_2, \ldots, d_M \}$ be a candidate detector pool mined from observed failure motifs or adversarial red-team traces.

**Definition (Thymus Gate Operator):**  
The Thymus Gate evaluates each candidate $d \in D_{\mathrm{cand}}$ against the sealed Self-Panel $S_{\mathrm{sealed}}$:

$$\operatorname{Thymus}(d) = \begin{cases} \text{ADMIT} & \text{if } \forall s \in S_{\mathrm{sealed}}, \; d(s) = 0 \\ \text{PURGE} & \text{if } \exists s \in S_{\mathrm{sealed}}, \; d(s) = 1 \quad (\text{autoimmune false positive}) \end{cases}$$

Admitted detectors form the mature immune repertoire:
$$D_{\mathrm{mature}} = \{ d \in D_{\mathrm{cand}} : \operatorname{Thymus}(d) = \text{ADMIT} \}$$

### 2.2 Autoimmune Zero False-Positive Theorem
**Theorem (Self-Panel Soundness):**  
For any admitted detector $d \in D_{\mathrm{mature}}$, its empirical false-positive rate on the sealed self-panel is identically zero:
$$\mathrm{FPR}_{S_{\mathrm{sealed}}}(d) = \frac{1}{|S_{\mathrm{sealed}}|} \sum_{s \in S_{\mathrm{sealed}}} d(s) = 0$$

*Operational consequence:*  
Admitting an antiskill or detector through the Thymus Gate ensures, under declared assumptions, that no file in the sealed benchmark suite will suffer false-positive blocking.

> **Hypotheses and Lean status (2026-10-20).** (1) The mean is defined only for a non-empty panel; the count of false positives is zero for every panel. (2) The theorem assumes the detector that is screened is the detector that runs. If the gate screens a predicate $P$ but the runtime executes $E$, admission excludes firing on every panel exactly when $E \Rightarrow P$ pointwise (Lemma C). A source-visible Lean statement of both results, `Oeeis.Thymus.self_panel_soundness` and `Oeeis.Thymus.sound_all_iff`, is in [`../lean4/ThymusScreening.lean`](../lean4/ThymusScreening.lean) with the note [`../docs/thymus_screening_note.md`](../docs/thymus_screening_note.md); the register entry SG-EIS-001 keeps the status `OPEN` with lean `PROPOSED_LEAN`, and no Lean build was run in this refresh. *Worked example:* a panel of three self items on which $d$ returns $(0, 0, 0)$ is admitted with $0/3$ false positives; if $d$ returns $(0, 1, 0)$ the gate purges it, and admitting it anyway would give an FPR of $1/3$.

---

## 3. The Two-Signal Activation Gate (Danger Model)

A recognized vulnerability in classical artificial immune systems is **hyper-reactive false alarms**: benign code that happens to share structural features with known exploit patterns (e.g. using `exec` in a test fixture or referencing `eval` in a parser) is aggressively blocked.

To resolve this, the Symbol Game adapts Polly Matzinger's **Danger Theory** (1994) into an exact **Two-Signal Activation Gate**:

```
        ┌────────────────────────────────────────────────────────┐
        │ Candidate Artifact / Model Proposal x ∈ X              │
        └──────────────────────────┬─────────────────────────────┘
                                   │
                  ┌────────────────┴────────────────┐
                  ▼                                 ▼
   [ SIGNAL 1: Structural Motif ]    [ SIGNAL 2: Host Danger Signal ]
   Pattern Match d(x) == 1           Positive Obstruction Φ > 0
   (Superficial Similarity)          or Host Boundary Refusal != 0
                  │                                 │
                  └────────────────┬────────────────┘
                                   │
                                   ▼
                    ┌──────────────────────────────┐
                    │ Two-Signal Activation Gate:  │
                    │ Activate = Signal_1 ∧ Signal_2│
                    └──────────────┬───────────────┘
                                   │
                   ┌───────────────┴───────────────┐
                   ▼                               ▼
            [ Both True ]                   [ Either False ]
         Execute Immune Reaction            Tolerate / Pass
         (Quarantine / Refusal)             (Preserve Proposal)
```

### 3.1 Formal Specification of the Two Signals
1. **Signal 1 (Antigen Recognition):**  
   The candidate artifact matches a structural defect pattern:
   $$\text{Signal}_1(x) = \bigvee_{d \in D_{\mathrm{mature}}} d(x) \in \{0, 1\}$$
2. **Signal 2 (Costimulatory Danger Signal):**  
   The host evaluator independently observes actual computational damage, contract violation, or positive topological obstruction:
   $$\text{Signal}_2(x) = \mathbb{I}\left( \Phi_k([x]) > 0 \lor \Gamma_{k+1}(x) > 0 \lor \text{HostException}(x) \ne \emptyset \right)$$

### 3.2 The Two-Signal Activation Rule
An immune intervention (such as an execution halt, quarantine ledger entry, or token penalty) fires if and only if **both** signals are asserted simultaneously:

$$\boxed{\operatorname{Activate}(x) = \text{Signal}_1(x) \land \text{Signal}_2(x)}$$

**Theorem (Autoimmune Suppression under Benign Syntax):**  
If an artifact $x \in \mathcal{X}$ contains a suspicious structural feature ($\text{Signal}_1(x) = 1$) but causes zero host obstruction ($\Phi_k = 0$, $\Gamma = 0$, zero contract violation, so $\text{Signal}_2(x) = 0$), then:
$$\operatorname{Activate}(x) = 1 \land 0 = 0$$
The proposal is not blocked.

This prevents hair-trigger alert cascades, allowing agents to explore unusual syntax or discuss security exploits without triggering self-censorship, provided the host runtime remains undamaged.

---

## 4. Clonal Selection, Somatic Maturation & Treg Peripheral Tolerance

Once a detector demonstrates valid non-self recognition, the system optimizes its precision and controls its lifespan under finite resource budgets.

### 4.1 Clonal Selection & Affinity Maturation
When a detector $d$ successfully intercepts an active defect under the Two-Signal Gate:
1. **Proliferation:** The detector is duplicated with high priority weighting.
2. **Somatic Hypermutation:** Controlled syntax mutations are applied to generate variant predicates $d' \in \operatorname{Mutate}(d)$ with perturbed token windows or regex bounds.
3. **Thymus Re-Screening:** Every mutated variant $d'$ must immediately pass $\operatorname{Thymus}(d') = \text{ADMIT}$ against $S_{\mathrm{sealed}}$ before deployment.
4. **Affinity Scoring:** Variants that detect broader classes of true defects while maintaining zero false positives receive highest affinity rank.

### 4.2 Regulatory T-Cells (Treg) & Peripheral Tolerance
Even when a detector passes the initial Thymus gate, evolving runtime conditions may cause it to impede legitimate workflow productivity.
- **Treg Suppression Operator:** Monitors the ratio of blocked proposals to total traffic:
  $$\rho(d) = \frac{\text{Interventions}(d)}{\text{Total Proposals}}$$
- If $\rho(d)$ exceeds an authorized operational threshold $\theta_{\mathrm{treg}}$ without corresponding verified defects ($\text{Signal}_2 = 0$), Regulatory T-cell tolerance triggers:
  $$d \xrightarrow{\text{attenuate}} \operatorname{TregSuppress}(d)$$
  demoting the detector from an active blocker to a passive diagnostic monitor (`QUARANTINED_DIAGNOSTIC`).

---

## 5. Five-Phase OEEIS Lifecycle

In the Symbol Game and OEWAS, every candidate immune capability traverses a strict five-stage lifecycle:

```
Observed ───► Candidate Detector ───► Evaluated ───► Admitted ───► Retired
(Raw Trace)    (Mined Predicate)     (Thymus Gate)   (Active Repertoire) (Decayed/Treg)
```

1. **Observed:** Raw defect observed in a recorded trajectory (e.g. `anti_morphism_observations.md`).
2. **Candidate Detector:** Structured detection predicate authored with negative, positive, and near-miss fixtures.
3. **Evaluated:** Tested against the sealed Self-Panel $S_{\mathrm{sealed}}$ and two-signal gate fixtures.
4. **Admitted:** Certified zero false-positive on self; deployed into the active repertoire.
5. **Retired:** Safely decayed under exponential half-life or suppressed by Treg tolerance when obsolete.

---

## 6. Claim Hygiene & Artifact Boundary

1. **What this document supports:**
   - Formalizes the Artificial Immune System framework for software and mathematical verification agents.
   - Shows that the Negative Selection Algorithm yields zero false positives on a sealed self-panel, provided the screened detector is the executed one (Section 2.2).
   - Shows that the Two-Signal Danger Activation Gate does not block a proposal whose host danger signal is 0. This holds only as far as $\text{Signal}_2$ is a correct danger test; a proposal that does damage the host test does not measure is not protected by this argument.
   - Defines the five-stage lifecycle for antibody admission.

2. **What this document does NOT support:**
   - Does not ensure that an admitted detector will never produce a false positive on an unobserved future artifact outside $S_{\mathrm{sealed}}$.
   - Does not replace formal theorem proving (Lean 4) or exact LP duality checks; immune detectors serve as early diagnostic filters, not proof kernels.

3. **Narrowest defensible claim:**
   - On a finite sealed self-panel $S_{\mathrm{sealed}}$, the Thymus Gate filters out all candidate detectors that fire on any $s \in S_{\mathrm{sealed}}$, and the Two-Signal Gate requires both pattern recognition and independent host defect detection prior to executing an intervention.

4. **Next test needed:**
   - Execute Challenge C081 (`c081_thymus_self_panel_autoimmunity.md`, not found at source pin `c419cc6beb`) across 50 synthetic prompt injections against a 1,000-file self-panel to evaluate detector survival rates and runtime overhead.

<!-- source: math_higher_cochains_and_bianchi_obstructions.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Application Note: Higher-Degree Cell Complexes, Discrete Bianchi Identities, and Anomaly Cancellation'
kind: application-reference
audience:
  - researchers
  - topologists
  - physics-engineers
  - coding-agents
status: active
maturity: emerging
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - higher_degree_cochain_complex
    - discrete_bianchi_identity
    - bianchi_defect_functional
    - higher_degree_quotient_obstruction_mass
    - dual_cavity_witness
    - cup_product_anomaly_pairing
  prose_theorems:
    - cochain_nilpotence_all_degrees
    - stokes_pairing_vanishing_on_cavities
    - degree_k_weak_duality_over_rationals
    - discrete_green_schwarz_anomaly_cancellation
  lean_theorems: []
  finite_computations:
    - demo_6_hollow_tetrahedron_b2_1
    - demo_6_fused_tetrahedra_b2_2
    - demo_7_hollow_4simplex_b3_1
    - demo_7_torsion_bianchi_complex
    - demo_9_hollow_5simplex_b4_1
    - demo_11_green_schwarz_anomaly
  declared_policies:
    - zero_float_in_higher_degree_certificates
  applications:
    - higher_dimensional_topological_obstructions
    - discrete_gauge_theories_and_anomalies
  open_conjectures: []
coefficient_domain: "ℚ"
runtime_dependency: "Chapter 02 (Cochain Complexes), Chapter 03 (Obstruction Mass & LP Duality)"
governance_dependency: "None"
---

# Application Note: Higher-Degree Cell Complexes, Discrete Bianchi Identities, and Anomaly Cancellation

**Status:** Downstream Mathematical Application  
**Context:** Formulates graded chain and cochain complexes beyond 1-skeletons ($C_k \xrightarrow{\partial_k} C_{k-1}$ and $C^{k-1} \xrightarrow{d_{k-1}} C^k$), exact nilpotence, the discrete Bianchi identity ($d_2 \circ d_1 = 0$), higher-degree quotient obstruction functionals $\Phi_k([H])$, exact rational dual cavity witnesses, and discrete cup-product anomaly cancellation. Grounded in executable dossiers from Demos 6, 7, 9, 11 and Challenges C011–C020.  
**Authority:** None. Mathematical models, exact rational certifiers, and discrete combinatorial topology.

---

## 1. Graded Complexes & All-Degree Nilpotence

Let $K$ be an oriented finite cell complex of dimension $n$. For each integer degree $0 \le k \le n$:
- $C_k(K; \mathbb{Q})$ denotes the finite-dimensional vector space of formal rational $k$-chains spanned by oriented $k$-cells $\sigma_k \in X_k$.
- $C^k(K; \mathbb{Q}) = \operatorname{Hom}(C_k, \mathbb{Q})$ denotes the dual space of rational $k$-cochains.

### 1.1 Graded Differentials & Duality
The geometric boundary operators $\partial_k$ and algebraic coboundary operators $d_{k-1}$ are formal transposes under the canonical pairing $\langle \omega, c \rangle = \sum_{\sigma \in X_k} \omega_\sigma c_\sigma$:

$$\text{Chains:} \quad C_n \xrightarrow{\partial_n} C_{n-1} \xrightarrow{\partial_{n-1}} \cdots \xrightarrow{\partial_2} C_1 \xrightarrow{\partial_1} C_0$$
$$\text{Cochains:} \quad C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2 \xrightarrow{d_2} \cdots \xrightarrow{d_{n-1}} C^n$$

with matrix representation:
$$\partial_k = d_{k-1}^T \in \mathbb{Q}^{|X_{k-1}| \times |X_k|}, \qquad d_{k-1} \in \mathbb{Q}^{|X_k| \times |X_{k-1}|}$$

### 1.2 All-Degree Nilpotence Theorem
**Theorem (Cochain Nilpotence at All Degrees):**  
For any oriented simplicial complex $K$ with the standard alternating-sign boundary, and any degree $k \ge 1$:
$$d_k \circ d_{k-1} = 0 \in \mathbb{Q}^{|X_{k+1}| \times |X_{k-1}|}, \qquad \partial_k \circ \partial_{k+1} = 0 \in \mathbb{Q}^{|X_{k-1}| \times |X_{k+1}|}$$

*Proof in this combinatorial setting:*  
Every $(k+1)$-cell has a boundary comprised of $k$-cells, and each $(k-1)$-cell interface between adjacent $k$-cells appears exactly twice with opposing induced orientations. The rational sum of boundary coefficients vanishes identically. $\square$

*Scope (2026-10-20):* the pairing argument is the simplicial one: removing vertices $i < j$ in the two orders gives signs $(-1)^{i}(-1)^{j-1}$ and $(-1)^{j}(-1)^{i}$, which cancel. For a general cell complex presented by incidence matrices, $\partial_k \partial_{k+1} = 0$ is a condition the presentation must satisfy, not a consequence of having cells; a host should check it on the supplied matrices, as the dossiers below do.

---

## 2. The Discrete Bianchi Identity & The Bianchi Defect Functional

In discrete gauge theories and higher differential geometry, the nilpotence of coboundary operators takes concrete physical and computational meaning:
- Degree 1: $d_1 \circ d_0 = 0$ ensures that any gradient 1-cochain $A = d_0 \phi$ has zero curl around every face $f$: $(d_1 d_0 \phi)_f = 0$.
- Degree 2: $d_2 \circ d_1 = 0$ is the **Discrete Bianchi Identity**. For any 1-cochain gauge connection $A \in C^1$, its field strength (curvature) $F = d_1 A \in C^2$ satisfies:
  $$d_2 F = d_2 (d_1 A) = 0 \in C^3(K; \mathbb{Q})$$

### 2.1 The Bianchi Defect Functional $\Gamma_{k+1}$
When an arbitrary candidate field strength $B \in C^k(K; \mathbb{Q})$ is proposed (which may not be derived from a global gauge potential), the **Bianchi Defect Functional** measures its obstruction to closure:

$$\Gamma_{k+1}(B) = \|d_k B\|_{1, \nu} = \sum_{t \in X_{k+1}} \nu_t |(d_k B)_t|$$

where $\nu_t > 0$ are positive rational cell weights.

**Properties:**
1. **Vanishing on Exact Fluxes:** If $B = d_{k-1} A$ for some $A \in C^{k-1}$, then $\Gamma_{k+1}(B) = \|d_k d_{k-1} A\|_{1, \nu} = 0$.
2. **Local Evaluation:** Computing $\Gamma_{k+1}(B)$ requires only a sparse matrix-vector multiplication $d_k B$ and an $\ell^1$ norm evaluation, with no optimization required.

---

## 3. Higher-Degree Quotient Obstruction Mass $\Phi_k([H])$

When a target $k$-cochain flux $H \in C^k(K; \mathbb{Q})$ is specified on a cell complex with $k$-cavities ($b_k = \dim H_k(K; \mathbb{Q}) \ge 1$), the net flux through a closed $k$-cycle cannot be eliminated by any gauge transformation.

### 3.1 Primal $\ell^1$ Optimization
For target flux $H \in C^k(K; \mathbb{Q})$ and positive rational cell weights $\omega_\sigma > 0$:

$$\Phi_k([H]) = \min_{B \in C^{k-1}(K; \mathbb{Q})} \sum_{\sigma \in X_k} \omega_\sigma |H_\sigma - (d_{k-1} B)_\sigma|$$

### 3.2 Dual Exact Rational Formulation
Dualizing over $\mathbb{Q}$ via exact linear programming:

$$\Phi_k^*([H]) = \max_{u \in C_k(K; \mathbb{Q})} \sum_{\sigma \in X_k} u_\sigma H_\sigma$$
$$\text{subject to:} \quad d_{k-1}^T u = 0 \quad (\partial_k u = 0, \text{ closed } k\text{-chain}), \quad |u_\sigma| \le \omega_\sigma \quad \forall \sigma \in X_k$$

**Theorem (Degree-$k$ Weak Duality over $\mathbb{Q}$):**  
For any primal gauge candidate $B \in C^{k-1}(K; \mathbb{Q})$ and any dual candidate $u \in C_k(K; \mathbb{Q})$ satisfying $d_{k-1}^T u = 0$ and $\|u\|_\infty \le \omega$:

$$\langle H, u \rangle \le \sum_{\sigma \in X_k} \omega_\sigma |H_\sigma - (d_{k-1} B)_\sigma|$$

*Proof:*
$$\langle H, u \rangle = \langle H - d_{k-1} B, u \rangle + \langle d_{k-1} B, u \rangle = \langle H - d_{k-1} B, u \rangle + \langle B, d_{k-1}^T u \rangle$$
Since $d_{k-1}^T u = 0$, the second term vanishes:
$$\langle H, u \rangle = \langle H - d_{k-1} B, u \rangle \le \sum_\sigma |(H - d_{k-1} B)_\sigma| \cdot |u_\sigma| \le \sum_\sigma \omega_\sigma |(H - d_{k-1} B)_\sigma| \quad \square$$

### 3.3 Exact Zero-Gap Certificate
When the host is provided with a pair $(B^*, u^*)$ such that:
1. $d_{k-1}^T u^* = 0 \in \mathbb{Q}^{|X_{k-1}|}$ (exact closed $k$-cycle),
2. $|u^*_\sigma| \le \omega_\sigma$ for all $\sigma \in X_k$ (dual box feasibility),
3. $\sum_\sigma \omega_\sigma |H_\sigma - (d_{k-1} B^*)_\sigma| - \langle H, u^* \rangle = 0 \in \mathbb{Q}$ (zero duality gap),

the exact quotient obstruction mass is certified unconditionally: $\Phi_k([H]) = \langle H, u^* \rangle$.

---

## 4. Canonical Finite Cell Complex Dossiers

### 4.1 Degree 2: Hollow Tetrahedron $\partial \Delta^3 \cong S^2$ ($b_2 = 1$)
- **Carrier:** 4 vertices, 6 edges, 4 triangular faces.
- **Topology:** Euler characteristic $\chi = 4 - 6 + 4 = 2$; Betti numbers $b_0 = 1, b_1 = 0, b_2 = 1$.
- **Nilpotence:** $d_1 d_0 = 0 \in \mathbb{Q}^{4 \times 4}$.
- **Fundamental 2-Cycle:** $Z = (1, -1, 1, -1)^T \in C_2$, satisfying $d_1^T Z = 0 \in \mathbb{Q}^6$.
- **Stokes' Pairing:** For any $A \in C^1$, $\langle d_1 A, Z \rangle = \langle A, d_1^T Z \rangle = 0$.
- **Test Target:** For $B = (1/4, -1/4, 1/4, -1/4)^T$ with $\omega_f = 1$:
  $$\langle B, Z \rangle = 1, \quad B^* = 0 \implies \Phi_2([B]) = 1, \quad \text{Gap} = 0 \in \mathbb{Q}$$
  *(Worked, 2026-10-20: here $B^* = 0$ is the primal gauge potential in $C^1$, not the target. Primal value: $\sum_f |B_f| = 4 \cdot 1/4 = 1$. Dual value: $Z$ is closed and $|Z_f| = 1 \le \omega_f$, and $\langle B, Z \rangle = 1/4 + 1/4 + 1/4 + 1/4 = 1$. Primal minus dual is $0$. The cycle $Z = (1, -1, 1, -1)$ assumes the faces are listed as $[1,2,3], [0,2,3], [0,1,3], [0,1,2]$, the order in $\partial[0,1,2,3]$.)*

### 4.2 Degree 3: Hollow 4-Simplex Boundary $\partial \Delta^4 \cong S^3$ ($b_3 = 1$)
- **Carrier:** 5 vertices, 10 edges, 10 triangular faces, 5 tetrahedra.
- **Topology:** $\chi = 5 - 10 + 10 - 5 = 0$; Betti numbers $b_0 = 1, b_1 = 0, b_2 = 0, b_3 = 1$.
- **Bianchi Nilpotence:** $d_2 d_1 = 0 \in \mathbb{Q}^{5 \times 10}$ and $d_1 d_0 = 0 \in \mathbb{Q}^{10 \times 5}$.
- **Fundamental 3-Cycle:** $W = (1, -1, 1, -1, 1)^T \in C_3$, satisfying $d_2^T W = 0 \in \mathbb{Q}^{10}$.
- **Test Target:** For $H = (1/5, -1/5, 1/5, -1/5, 1/5)^T$ with $\nu_t = 1$:
  $$\langle H, W \rangle = 1, \quad \Phi_3([H]) = 1, \quad \text{Gap} = 0 \in \mathbb{Q}$$

### 4.3 Degree 4: Hollow 5-Simplex Boundary $\partial \Delta^5 \cong S^4$ ($b_4 = 1$)
- **Carrier:** 6 vertices, 15 edges, 20 triangular faces, 15 tetrahedra, 6 4-simplices.
- **Topology:** $\chi = 6 - 15 + 20 - 15 + 6 = 2$; Betti numbers $b_0 = 1, b_1 = 0, b_2 = 0, b_3 = 0, b_4 = 1$.
- **Nilpotence:** $d_3 d_2 = 0 \in \mathbb{Q}^{6 \times 20}$.
- **Fundamental 4-Cycle:** $P_4 = (1, -1, 1, -1, 1, -1)^T \in C_4$, satisfying $d_3^T P_4 = 0 \in \mathbb{Q}^{15}$.
- **Intersection Pairing:** the cup-product pairing $H^2 \times H^2 \to H^4 \cong \mathbb{Q}$ on a closed oriented 4-manifold. For $S^4$ it is zero, because $H^2(S^4; \mathbb{Q}) = 0$ ($b_2 = 0$ above). No test target or duality gap is computed for this dossier. *(Corrected 2026-10-20: the earlier line called this a Pontryagin dual pairing on $C^2$.)*

---

## 5. Higher-Group 2-Gauge Fields & Green-Schwarz Anomaly Cancellation

In higher gauge theory (Demo 11 and Challenge C032), a 1-gauge connection $A \in C^1$ and a 2-gauge field $B \in C^2$ couple through an explicit cup-product boundary modification:

### 5.1 Modified 3-Form Bianchi Identity
Standard 3-form field strength $H \in C^3$ satisfies $H = d_2 B + \operatorname{CS}(A)$, leading to the discrete modified Bianchi identity:

$$d_3 H = F \smile F$$

where $F = d_1 A \in C^2$ is the gauge curvature 2-form, and $\smile: C^2 \times C^2 \to C^4$ is the simplicial cup product.

> **Correction and derivation (2026-10-20).** The earlier text wrote $H = d_2 B - \operatorname{CS}(A)$ and $d_3 H = \operatorname{Tr}(F \smile F)$; with the minus sign the identity comes out as $d_3 H = -F \smile F$. For a $\mathbb{Q}$-valued (abelian) connection take $\operatorname{CS}(A) = A \smile d_1 A \in C^3$. The cochain Leibniz rule $d(a \smile b) = da \smile b + (-1)^{|a|} a \smile db$ with $|A| = 1$ gives $d_3(A \smile d_1 A) = d_1 A \smile d_1 A - A \smile d_2 d_1 A = F \smile F$, and $d_3 d_2 B = 0$, so $d_3 H = F \smile F$. The identity was checked with exact rationals on the full 4-simplex for a random rational 1-cochain on 2026-10-20 (a review-time script, not retained in the repository). A trace $\operatorname{Tr}$ needs matrix-valued (non-abelian) cochains; the cochain-level non-abelian version is not derived here and stays open.

### 5.2 Discrete Anomaly Cancellation Condition
An operational higher-gauge state on a 4-dimensional cell complex is **anomaly-free** if and only if the 4-cochain obstruction vanishes on every 4-cell:

$$d_3 H - F \smile F = 0 \in C^4(K; \mathbb{Q})$$

> **Correction (2026-10-20).** The earlier condition paired the obstruction with closed 4-cycles, $\langle d_3 H - F \smile F, Z \rangle = 0$ for $Z \in Z_4(K)$. That test can never fail when $A$ and $H$ are global cochains: $\langle d_3 H, Z \rangle = \langle H, \partial_4 Z \rangle = 0$, and $F \smile F = d_3(A \smile d_1 A)$ is exact, so its pairing with a closed cycle is also 0. A defect is visible only cell by cell (or when $H$ is supplied patch-wise without a global $B$).

If a candidate state proposes non-matching Chern-Simons terms or uncompensated gauge curvature, the host calculates the exact rational anomaly defect $\Gamma_{\text{anomaly}} = \|d_3 H - F \smile F\|_1 > 0$ and refuses certification.

---

## 6. Host Refusal Taxonomy

The host evaluation boundary enforces strict typed refusals for invalid certificates:

| Refusal Code | Trigger Condition | Operational Meaning |
| :--- | :--- | :--- |
| `REFUSED_FLOAT_DETECTED` | Any matrix entry, coordinate, or weight contains floating-point representations. | Enforces Zero-Float Law over $\mathbb{Q}$. |
| `REFUSED_DUAL_NOT_CLOSED` | Dual candidate $u$ violates $d_{k-1}^T u = 0$. | Dual witness is not a cycle; fails boundary orthogonality. |
| `REFUSED_DUAL_NORM_EXCEEDS_WEIGHT` | Dual candidate has $|u_\sigma| > \omega_\sigma$ for some cell $\sigma$. | Violates dual box constraint; invalidates weak duality bound. |
| `REFUSED_DUALITY_GAP_NONZERO` | Primal objective minus dual pairing satisfies $\Delta > 0$. | Candidate is sub-optimal; quotient obstruction is uncertified. |
| `REFUSED_BIANCHI_VIOLATION` | Field strength candidate has non-zero Bianchi defect where exactness was asserted. | Curvature fails discrete Bianchi identity $d_k \circ d_{k-1} = 0$. |

---

## 7. Claim Hygiene & Artifact Boundary

1. **What this document supports:**
   - Demonstrates that the $\ell^1$ quotient obstruction mass formulation $\Phi_1$ extends to arbitrary degree $k \ge 2$ ($C^0 \to C^1 \to \cdots \to C^n$) over $\mathbb{Q}$.
   - Demonstrates that discrete Bianchi identities $d_k \circ d_{k-1} = 0$ provide cheap, optimization-free linear defect functionals $\Gamma_{k+1}(B) = \|d_k B\|_{1,\nu}$ for $B \in C^k$ (Section 2.1).
   - Confirms that exact rational dual cavity witnesses yield certified duality gaps of zero on the $S^2$ and $S^3$ dossiers ($S^4$ lists nilpotence and a cycle only).

2. **What this document does NOT support:**
   - Does not establish smooth manifold differential geometry or continuum limit convergence for arbitrary simplicial triangulations without uniform geometric shape bounds.
   - Does not demonstrate that quantum anomalies in continuous spacetime are resolved by finite combinatorial models alone.

3. **Narrowest defensible claim:**
   - On any finite oriented cell complex $K$ over $\mathbb{Q}$, the linear coboundary operator satisfies $d_k \circ d_{k-1} = 0$, and the degree-$k$ $\ell^1$ quotient obstruction mass is dualized by closed $k$-chains with box constraints under exact linear programming duality.

4. **Next test needed:**
   - Formalize the degree-2 weak duality theorem in Lean 4 (extending the existing Lean 4 proof for $k=1$ in `03_math_obstruction_mass_duality_and_exact_lp.md`).

<!-- source: math_polygraph_rewriting_and_confluence.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Application Note: Polygraph 2-Cell Term Rewriting, Step Continuity, and Peak Join Confluence'
kind: application-reference
audience:
  - researchers
  - logicians
  - formal-methods-engineers
  - coding-agents
status: active
maturity: emerging
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - two_polygraph
    - rewrite_step_two_cell
    - rewrite_chain_continuity
    - divergent_peak_claim
    - peak_join_confluence
    - polygraph_stage_floor
  prose_theorems:
    - step_continuity_soundness
    - newman_lemma_well_founded_confluence
    - stage_floor_preservation
  lean_theorems: []
  finite_computations:
    - demo_polygraph_confluence_unit_tests
    - demo_polygraph_confluence_mutation_suite
  declared_policies:
    - polygraph_validation_level_11_floor
    - rfc8785_canonical_receipt_emission
  applications:
    - higher_dimensional_term_rewriting
    - automated_equational_theorem_proving
    - confluent_packet_verification
  open_conjectures: []
coefficient_domain: "Free Word / Term Algebra"
runtime_dependency: "Chapter 01 (Difference Cuts & Rigidity), Chapter 06 (Lifts & Extensions)"
governance_dependency: "None"
---

# Application Note: Polygraph 2-Cell Term Rewriting, Step Continuity, and Peak Join Confluence

**Status:** Downstream Mathematical Application  
**Context:** Formulates higher-dimensional term rewriting systems using 2-polygraphs $(\Sigma_0, \Sigma_1, \Sigma_2)$, step continuity conditions, divergent peak claims, and peak join confluence. Encapsulates the mathematical invariants verified by `demo_polygraph_confluence` and Challenges C046 (Knuth-Bendix Completion) and C050 (Equational Theorem Proving).  
**Authority:** None. Categorical rewriting theory and exact host packet verification.

---

## 1. Higher-Dimensional Rewriting & 2-Polygraphs

In categorical algebra and formal term rewriting (Burroni 1993, Guiraud 2006), a **2-polygraph** provides a cellular presentation of a 2-category or term rewriting system without spurious parenthesization or syntactic bureaucracy.

### 1.1 Formal Definition of a 2-Polygraph
A 2-polygraph is a diagram of sets and source/target maps:

$$\Sigma_2 \overset{s_1}{\underset{t_1}{\rightrightarrows}} \Sigma_1^* \overset{s_0}{\underset{t_0}{\rightrightarrows}} \Sigma_0$$

where:
1. **0-Cells ($\Sigma_0$):** A finite set of sorts or types (e.g. $\{\text{term}, \text{context}\}$).
2. **1-Cells ($\Sigma_1$):** A finite set of generating operations or terms $f: x \to y$ ($x, y \in \Sigma_0$). $\Sigma_1^*$ denotes the free 1-category generated by $\Sigma_1$, whose morphisms are formal terms or words.
3. **2-Cells ($\Sigma_2$):** A finite set of generating rewrite rules $r: u \Rightarrow v$, where $u, v \in \operatorname{Mor}(\Sigma_1^*)$ are parallel 1-cells satisfying $s_0(u) = s_0(v)$ and $t_0(u) = t_0(v)$.

Each 2-cell $r \in \Sigma_2$ is an oriented rewrite rule transforming term $u$ into term $v$:
$$s_1(r) = u \quad (\text{source term}), \qquad t_1(r) = v \quad (\text{target term})$$

---

## 2. Rewrite Chains & Step Continuity

A **rewrite chain** represents a multi-step reduction sequence in the 2-category generated by $\Sigma$.

### 2.1 The Rewrite Step Tuple
An individual rewrite step is a 4-tuple:
$$R = (\mathrm{rule\_id}, \mathrm{stage\_tag}, u, v)$$
where $\mathrm{rule\_id} \in \Sigma_2$ is the applied rule identifier, $\mathrm{stage\_tag}$ is the execution stage tag, and $u \Rightarrow v$ is the instantiated reduction.

### 2.2 The Step Continuity Invariant
Let $\sigma = (R_1, R_2, \ldots, R_k)$ be a finite sequence of rewrite steps with $R_i = (\mathrm{rule}_i, \tau_i, u_i, v_i)$.

**Definition (Step Continuity):**  
The rewrite chain $\sigma$ is **step-continuous** if and only if:
$$\boxed{v_i = u_{i+1} \quad \text{for all } 1 \le i < k}$$
That is, the target term of step $i$ must be syntactically identical to the source term of step $i+1$.

**Host Invariant:**  
If $v_i \ne u_{i+1}$ for any index $i$, the chain contains an unverified semantic gap. The host immediately halts evaluation and emits `Refusal(PolygraphConfluenceError)` with code `REFUSED_DISCONTINUOUS_CHAIN`.

---

## 3. Divergent Peaks & Peak Join Confluence

A central property in equational logic and term rewriting is **confluence** (the Church-Rosser property).

### 3.1 Divergent Peak Configuration
A **divergent peak** occurs when a common ancestor term $s$ (the peak apex) can be rewritten along two distinct paths:

$$\begin{aligned}
\text{Left branch:} \quad & s \Rightarrow^* u \\
\text{Right branch:} \quad & s \Rightarrow^* v
\end{aligned}$$

```
                           s (Apex)
                         ╱   ╲
           (Left Path) ╱       ╲ (Right Path)
                     ▼           ▼
                     u           v
                     ╲           ╱
        (Left Join)   ╲         ╱   (Right Join)
                       ▼       ▼
                           w (Common Join)
```

### 3.2 The Peak Claim Record
In the Symbol Game, an agent claiming confluence for a divergent peak submits a structured `PeakClaim`:
$$\operatorname{PeakClaim} = \left( s, u, v, \sigma_L, \sigma_R, w \right)$$
where:
- $s$: Peak apex term.
- $u$: Target of left branch ($s \Rightarrow^* u$).
- $v$: Target of right branch ($s \Rightarrow^* v$).
- $\sigma_L = (L_1, \ldots, L_p)$: Sequence of rewrite steps joining $u \Rightarrow^* w$.
- $\sigma_R = (R_1, \ldots, R_q)$: Sequence of rewrite steps joining $v \Rightarrow^* w$.
- $w$: Claimed common join term.

### 3.3 Verification Conditions for Confluence
The host certifier verifies the peak claim against three strict predicates:
1. **Left Path Validity & Continuity:**
   $$\sigma_L \text{ is continuous}, \quad s(L_1) = u, \quad t(L_p) = w$$
2. **Right Path Validity & Continuity:**
   $$\sigma_R \text{ is continuous}, \quad s(R_1) = v, \quad t(R_q) = w$$
3. **Join Term Identity:**
   $$t(L_p) = t(R_q) = w$$
4. **Step validity (added 2026-10-20):** every step $(\mathrm{rule\_id}, \tau, u_i, v_i)$ in $\sigma_L$, $\sigma_R$ and in the two branches $s \Rightarrow^* u$, $s \Rightarrow^* v$ must be an instance of its rule: $u_i = C[\ell\theta]$ and $v_i = C[r\theta]$ for the rule $\ell \Rightarrow r$ named by $\mathrm{rule\_id}$, some context $C$ and substitution $\theta$.

> **Why condition 4 is needed (2026-10-20).** Conditions 1 to 3 check only that steps chain and end at $w$. Without condition 4 the two-step "chain" $(r_1, \tau, u, w)$, $(r_2, \tau, v, w)$ passes for any terms $u, v, w$, so a fabricated join is accepted. The record as written also omits the branch steps from $s$ to $u$ and $v$, so the peak itself is not checked. The current implementation, `check_peak_claim_confluence` in [`rewriting_policies.py`](../../../../pfp/domain/mssn_research/grammar/rewriting_policies.py), checks path endpoints and continuity only (read 2026-10-20), so condition 4 is an open implementation obligation.

If $t(L_p) \ne w$ or $t(R_q) \ne w$, the join fails, and the claim is rejected with `REFUSED_MISMATCHED_JOIN_TERM`.

### 3.4 Newman's Lemma (Well-Founded Confluence)
**Theorem (Newman 1942):**  
Let $\to$ be a binary rewrite relation on a set of terms $T$. If $\to$ is **terminating** (well-founded, having no infinite reduction sequences) and **locally confluent** (for all $s, u, v$, if $s \to u$ and $s \to v$, then there exists $w$ such that $u \to^* w$ and $v \to^* w$), then $\to$ is **globally confluent**.

*Operational Meaning in the Symbol Game:*  
To verify global confluence of a finite terminating ruleset, it is necessary and sufficient to verify peak joinability for all critical pairs (divergent peaks formed by overlapping redexes). This combines Newman's lemma with the Knuth-Bendix critical pair lemma: a term rewriting system is locally confluent exactly when all its critical pairs are joinable.

---

## 4. The Polygraph Packet Contract & Stage Floor Policy

### 4.1 Packet Schema (`PolygraphPacket`)
```yaml
schema: symbol-game-polygraph/v1
authority_effect: None
presentation_id: string
ruleset_digest: ContentDigest (SHA-256)
step_list: tuple[RewriteStep, ...]
peak_claim: PeakClaim
```

### 4.2 Stage Floor Enforcement (Level 11 Policy)
Polygraph operations operate on 2-cells and critical pairs, requiring higher categorical infrastructure than low-level 1-skeleton graph descent.
- **Stage Floor:** Polygraph validation is strictly restricted to **Stage Level $\ge 11$**.
- **Refusal on Low Stages:** Any invocation of `validate_polygraph` against a `TowerGrammar` with $\mathrm{stage\_level} < 11$ is immediately rejected with:
  $$\operatorname{Refusal}(\text{StageLevelViolation: Polygraph requires stage } \ge 11, \text{ received } k)$$

### 4.3 Deterministic RFC 8785 Canonical JSON Receipts
Upon successful verification of all continuity and peak join conditions, the host emits an RFC 8785 canonical JSON receipt binding:
- `packet_digest`: SHA-256 digest of the canonical presentation.
- `ruleset_digest`: Digest of the active rewrite ruleset.
- `apex_digest`: Digest of the root apex term $s$.
- `join_term_digest`: Digest of the certified join term $w$.
- `left_steps_count`: Cardinality of the left join chain.
- `right_steps_count`: Cardinality of the right join chain.
- `confluence_status`: `CERTIFIED_CONFLUENT`.

---

## 5. Host Refusal Taxonomy for Polygraph Packets

| Refusal Code | Trigger Condition | Host Disposition |
| :--- | :--- | :--- |
| `REFUSED_DISCONTINUOUS_CHAIN` | Intermediate terms in a rewrite chain fail equality: $v_i \ne u_{i+1}$. | Unverified gap in proof trajectory. |
| `REFUSED_MISMATCHED_JOIN_TERM` | Terminal endpoints of left and right join paths differ: $t(L_p) \ne t(R_q)$. | Divergent peak fails to join at common term. |
| `REFUSED_STAGE_FLOOR` | Attempted polygraph packet submission below Stage Level 11. | Structural capability floor violation. |
| `REFUSED_RULESET_DIGEST_MISMATCH` | Packet references a ruleset digest not pinned in host active grammar. | Unbound rewrite rule context. |

> **Source check (2026-10-20, pin `c419cc6beb`).** These four codes are a specification. The implementation, `TowerGrammar.validate_polygraph` in [`entities.py`](../../../../pfp/domain/mssn_research/grammar/entities.py) with the checks in [`rewriting_policies.py`](../../../../pfp/domain/mssn_research/grammar/rewriting_policies.py), returns `RefusalCode.UNKNOWN_OPCODE` for the stage floor and `RefusalCode.HOST_VERIFICATION_REQUIRED` for continuity and join failures (one message carries the text `REFUSED_DIVERGENT_PEAK_JOIN`). No ruleset-digest check was found. No RFC 8785 receipt for polygraph packets was found either (Section 4.3), so that receipt is specified, not implemented.

---

## 6. Claim Hygiene & Artifact Boundary

1. **What this document supports:**
   - Formalizes 2-polygraph term rewriting systems as oriented 2-cells $u \Rightarrow v$.
   - Defines step continuity as the chain-gaplessness condition (a definition, not a theorem).
   - Formalizes divergent peak claims and peak join confluence verification.
   - Enforces the Stage 11 capability floor.

2. **What this document does NOT support:**
   - Does not solve the general undecidable word problem for arbitrary finitely presented monoids or groups.
   - Does not certify termination of arbitrary rewrite rulesets without an explicit well-founded reduction order.

3. **Narrowest defensible claim:**
   - On declared finite 2-polygraph rewrite rulesets, checking step continuity, per-step rule validity (condition 4) and peak joinability on finite critical pairs decides the validity of a submitted confluence witness. Continuity and endpoints alone do not.

4. **Next test needed:**
   - Implement an automated critical-pair generator computing all overlapping redexes and verifying Knuth-Bendix completion certificates in Lean 4.

<!-- source: math_quantum_mub_and_stabilizers.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Application Note: Quantum Mutually Unbiased Bases, Deltoid Cusp Obstruction, and Stabilizer Geometry'
kind: application-reference
audience:
  - researchers
  - quantum-physicists
  - coding-agents
status: active
maturity: emerging
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - mutually_unbiased_bases
    - weyl_heisenberg_construction
    - complex_hadamard_variety
    - deltoid_cusp_boundary
    - six_cycle_holonomy_circulation
    - pauli_stabilizer_group
    - symplectic_inner_product
  prose_theorems:
    - prime_power_mub_cardinality
    - deltoid_cusp_quotient_obstruction_lower_bound
    - stabilizer_distance_symplectic_orthogonality
  lean_theorems: []
  finite_computations:
    - demo_3_mub6_deltoid_cusp
    - mub6_constants_rust_crate
    - c021_q40_stabilizer_synthesis
    - c025_mub_prime_power_exact
  declared_policies:
    - zero_float_in_mub_parameters
    - epistemic_firewall_line_mub6
  applications:
    - quantum_state_tomography
    - discrete_hadamard_manifold_obstructions
    - quantum_error_correcting_codes
  open_conjectures:
    - zauner_conjecture_d6_maximum_mubs
coefficient_domain: "ℚ[√·] / ℂ"
runtime_dependency: "Chapter 02 (Cochain Complexes), Chapter 03 (Obstruction Mass & LP Duality)"
governance_dependency: "None"
---

# Application Note: Quantum Mutually Unbiased Bases, Deltoid Cusp Obstruction, and Stabilizer Geometry

**Status:** Downstream Mathematical Application  
**Context:** Formulates the finite-dimensional Hilbert space geometry of Mutually Unbiased Bases (MUBs), the composite dimension $d=6$ obstruction, the Segre variety corner-minor desingularization locus, exact rational Deltoid cusp constants, 6-cycle holonomy defects, and stabilizer code symplectic geometry. Grounded in `demo_3_mub6`, `demo_q40_quantum_solver`, and Challenges C021–C030.  
**Authority:** None. Quantum information theory and exact rational combinatorial certifiers.

---

## 1. Mutually Unbiased Bases (MUBs) in Finite Hilbert Spaces

Let $\mathcal{H}_d \cong \mathbb{C}^d$ be a complex Hilbert space of dimension $d$ equipped with the standard Hermitian inner product $\langle \cdot, \cdot \rangle$.

### 1.1 The Mutual Unbiasedness Condition
Two orthonormal bases $\mathcal{B}_1 = \{ |u_1\rangle, \ldots, |u_d\rangle \}$ and $\mathcal{B}_2 = \{ |v_1\rangle, \ldots, |v_d\rangle \}$ of $\mathcal{H}_d$ are **mutually unbiased** if and only if the transition probability between any state in $\mathcal{B}_1$ and any state in $\mathcal{B}_2$ is uniformly distributed:

$$\boxed{|\langle u_i \mid v_j \rangle|^2 = \frac{1}{d} \quad \text{for all } 1 \le i, j \le d}$$

A set of orthonormal bases $\{\mathcal{B}_1, \mathcal{B}_2, \ldots, \mathcal{B}_m\}$ is a **mutually unbiased basis (MUB) constellation** if every distinct pair $\mathcal{B}_k, \mathcal{B}_l$ ($k \ne l$) is mutually unbiased.

### 1.2 Theoretical Bounds & Prime Powers
**Theorem (MUB Upper Bound):**  
In any dimension $d \ge 2$, the maximum number $m$ of mutually unbiased bases satisfies:
$$m \le d + 1$$

**Theorem (Prime-Power Construction, Ivanovic 1981, Wootters & Fields 1989):**  
If $d = p^n$ is a prime power (for prime $p$ and integer $n \ge 1$), the maximal bound is saturated:
$$m = d + 1 = p^n + 1$$
The construction is realized explicitly via discrete phase operators and Weyl-Heisenberg groups acting over the finite Galois field $\mathbb{F}_{p^n}$.

---

## 2. The Dimension $d=6$ Composite Obstruction

When $d$ is not a prime power, the maximal number of MUBs is an open problem in quantum information theory. The smallest composite dimension is $d = 6 = 2 \times 3$.

### 2.1 The Open Gap
- **Known Lower Bound:** At least 3 MUBs exist in $\mathbb{C}^6$ (the computational basis plus two bases derived from complex Hadamard matrices).
- **Theoretical Ceiling:** $d + 1 = 7$.
- **Zauner's Conjecture (1999):** The maximum number of MUBs in dimension $d=6$ is strictly 3. Extensive numerical searches have failed to discover a 4th MUB.

### 2.2 The Complex Hadamard Variety $\mathcal{H}_6$
A matrix $H \in \mathrm{Mat}(d, \mathbb{C})$ is a **complex Hadamard matrix** if:
1. $|H_{ij}| = 1$ for all $1 \le i, j \le d$ (unimodular entries),
2. $H H^\dagger = d \cdot I_d$ (scaled unitary).

Two MUBs in $\mathbb{C}^d$ can always be rotated into the computational basis $\{|i\rangle\}$ and the standard Fourier basis $\frac{1}{\sqrt{d}} F_d$. A third MUB corresponds to a complex Hadamard matrix $H_3 \in \mathcal{H}_d$. A 4th MUB requires a pair $(H_3, H_4)$ such that $\frac{1}{\sqrt{d}} H_3^\dagger H_4$ is also a complex Hadamard matrix.

In $d=6$, the set $\mathcal{H}_6$ of complex Hadamard matrices (up to equivalence) is conjectured to be 4-dimensional; a four-parameter family is known, and the full classification is open. The description "non-affine orbits and singular Deltoid cusps" refers to the families studied in the literature and is not derived in this note. *(Status wording corrected 2026-10-20; an earlier version stated the dimension as a fact.)*

---

## 3. Deltoid Cusp Desingularization & The 6-Cycle Holonomy Defect

In `demo_3_mub6` and the Rust engine `core_mub`, candidate matrices near the Deltoid cusp locus are evaluated via exact rational desingularization.

### 3.1 The Segre Variety Locus
Near the 3 deltoid cusps ($\theta \in \{0, 2\pi/3, 4\pi/3\}$), the corner minors of candidate matrices are governed by the Segre variety equation:

$$(a - 1)(d - 1) = (b - 1)(c - 1)$$

### 3.2 Exact Rational Cusp Parameters
The exact rational parameters governing the blow-up chart (pinned in `engine/crates_rs/core_mub/src/core_native/mub6_constants.rs`) are listed below. *Provenance (read 2026-10-20 in [`core_mub/fixtures/mub6_constants.json`](../../../../engine/crates_rs/core_mub/fixtures/mub6_constants.json)):* all three are recorded as `assumed_constant`. The gap $\varepsilon_{\mathrm{cusp}} = (81/100 - 1/6)^2 = (193/300)^2 = 37249/90000$ assumes that the candidate fourth basis has column-0 real part in $[9/10, 1]$; the Lipschitz bound $L_{\mathrm{proj}} = 85/9$ has no derivation or check in the crate; and $\delta = 1/1000$ is chosen, with the only check $\delta < \varepsilon / L$. Every number derived below inherits these assumptions:

$$\varepsilon_{\mathrm{cusp}} = \frac{37249}{90000}, \qquad L_{\mathrm{proj}} = \frac{85}{9}, \qquad \delta = \frac{1}{1000}$$
$$\delta_{\mathrm{crit}} = \frac{\varepsilon_{\mathrm{cusp}}}{L_{\mathrm{proj}}} = \frac{37249}{850000} \approx 0.043822$$
$$\mu_{\mathrm{cusp}} = \varepsilon_{\mathrm{cusp}} - L_{\mathrm{proj}} \delta = \frac{37249}{90000} - \frac{85}{9000} = \frac{12133}{30000} > 0$$

### 3.3 The 6-Cycle Holonomy Circulation
Connecting the 3 singular cusps and their intermediate boundary arcs produces a directed 6-cycle carrier $C_6$:
- Vertices: $v_0, v_1, v_2, v_3, v_4, v_5$.
- Edges: $(v_0, v_1), (v_1, v_2), (v_2, v_3), (v_3, v_4), (v_4, v_5), (v_5, v_0)$.
- Edge 1-Cochain Flux: $c_1(e) = \mu_{\mathrm{cusp}} = \frac{12133}{30000}$ for each edge $e \in C_6$.

The net circulation around $C_6$ is:
$$\Gamma = \sum_{e \in C_6} c_1(e) = 6 \times \frac{12133}{30000} = \frac{12133}{5000} = 2.4266 > 0$$

### 3.4 Irreducible Quotient Obstruction Mass
Because the coboundary operator on 0-cochains $\alpha \in C^0$ telescopes to zero around any cycle:
$$\sum_{e \in C_6} (d_0 \alpha)_e = (\alpha_1 - \alpha_0) + (\alpha_2 - \alpha_1) + \cdots + (\alpha_0 - \alpha_5) = 0$$

The degree-1 quotient obstruction mass is bounded strictly away from zero (with unit edge weights):
$$\boxed{\Phi_1([c_1]) = \min_{\alpha \in C^0} \|c_1 - d_0 \alpha\|_1 \ge \frac{12133}{5000} > 0}$$

This certifies an **irreducible topological obstruction** in the discrete carrier.

*Equality (2026-10-20):* the bound is attained, so $\Phi_1([c_1]) = 12133/5000$ exactly. The all-ones dual $y = (1, \dots, 1)$ has zero divergence on the cycle and $|y_e| = 1$, giving the lower bound $\langle y, c_1 \rangle = 6\mu_{\mathrm{cusp}}$; the potential $\alpha_k = k\,\mu_{\mathrm{cusp}}$ for $k = 0, \dots, 5$ makes $c_1 - d_0\alpha$ zero on the first five edges and $6\mu_{\mathrm{cusp}}$ on the edge $v_5 \to v_0$, giving the same upper bound. The obstruction is a property of the declared cochain (constant flux on a cycle), so its meaning for MUB(6) rests entirely on the assumed constants above.

### 3.5 The Epistemic Firewall Line
In accordance with Claim Hygiene Rule:
> **Firewall Line:** `NOT MUB(6)=3, NOT MUB(6)<=3; stated region only; mints no authority`.  
> The 6-cycle holonomy defect certifies an obstruction strictly on the investigated Segre variety blow-up chart near the Deltoid cusps. It does not constitute a mathematical proof of Zauner's full global conjecture ($MUB(6) = 3$ across all of $\mathcal{H}_6$).

---

## 4. Stabilizer Formalism & Symplectic Geometry

In quantum error correction and Clifford synthesis (Challenges C021–C024), quantum states are represented by Abelian subgroups of the Pauli group.

### 4.1 The $n$-Qubit Pauli Group $\mathcal{P}_n$
Let $I, X, Y, Z$ be the standard single-qubit Pauli matrices. The $n$-qubit Pauli group is:
$$\mathcal{P}_n = \{ \alpha P_1 \otimes \cdots \otimes P_n : \alpha \in \{\pm 1, \pm i\}, \; P_j \in \{I, X, Y, Z\} \}$$

Ignoring global phases, the quotient $\mathcal{P}_n / \mathcal{Z}(\mathcal{P}_n) \cong \mathbb{F}_2^{2n}$ is a $2n$-dimensional vector space over $\mathbb{F}_2$. A Pauli operator $P$ corresponds to a binary vector:
$$v = (x_1, \ldots, x_n \mid z_1, \ldots, z_n) \in \mathbb{F}_2^{2n}$$
where $x_j = 1$ indicates an $X$ or $Y$ component, and $z_j = 1$ indicates a $Z$ or $Y$ component.

### 4.2 Symplectic Inner Product & Commutativity
Two Pauli operators $P, Q$ with binary symplectic vectors $u = (x \mid z)$ and $v = (x' \mid z')$ commute if and only if their **symplectic inner product** vanishes modulo 2:

$$[u, v] = x \cdot z' + z \cdot x' = \sum_{j=1}^n (x_j z'_j + z_j x'_j) \equiv 0 \pmod 2$$

### 4.3 Stabilizer Codes & Distance Lower Bounds
A **stabilizer code** $\mathcal{C}$ is the joint $+1$ eigenspace of an Abelian subgroup $S \subset \mathcal{P}_n$ such that $-I \notin S$:
$$\mathcal{C} = \{ |\psi\rangle \in (\mathbb{C}^2)^{\otimes n} : M |\psi\rangle = |\psi\rangle \; \forall M \in S \}$$

If $S$ is generated by $n - k$ independent commuting Pauli generators, the code encodes $k$ logical qubits ($[[n, k, d]]$ code). *(Corrected 2026-10-20: the earlier sentence said $k$ generators encode $k$ logical qubits. Each independent generator halves the code space, so $r$ generators leave $2^{n-r}$ dimensions, that is $n - r$ logical qubits. Example: the five-qubit code has $n = 5$ and four generators $XZZXI, IXZZX, XIXZZ, ZXIXZ$, so $k = 1$.)* The **code distance** $d$ is:
$$d = \min \{ \operatorname{wt}(P) : P \in \mathcal{Z}(S) \setminus S \}$$
where $\mathcal{Z}(S)$ is the centralizer of $S$ in $\mathcal{P}_n$, and $\operatorname{wt}(P)$ is the number of non-identity tensor factors.

In Challenge C022, distance lower-bound certificates are verified by exact integer linear programming over $\mathbb{F}_2$, proving that no non-trivial centralizer element exists with weight less than $d$.

---

## 5. Claim Hygiene & Artifact Boundary

1. **What this document supports:**
   - Formalizes the finite MUB condition in $\mathbb{C}^d$ and prime-power saturations $d+1$.
   - Formulates the exact rational Deltoid cusp constants and computes the 6-cycle holonomy defect $\Gamma = \frac{12133}{5000} > 0$, certifying an irreducible quotient obstruction $\Phi_1 > 0$ on the local blow-up chart.
   - Formulates stabilizer codes via symplectic vector spaces $\mathbb{F}_2^{2n}$ and distance certification.

2. **What this document does NOT support:**
   - Does NOT prove Zauner's conjecture ($MUB(6) = 3$). The computed obstruction is local to the investigated Deltoid cusp neighborhood and does not rule out hypothetical isolated Hadamard pairs elsewhere in the 4D manifold.
   - Does not claim that local stabilizer checks resolve continuous Lie group unitary synthesis.

3. **Narrowest defensible claim:**
   - On the declared Deltoid cusp desingularization chart with parameter $\delta = 1/1000$, the 6-cycle circulation is exactly $12133/5000 \in \mathbb{Q}$, yielding a certified non-zero quotient obstruction mass $\Phi_1([c_1]) \ge 12133/5000$.

4. **Next test needed:**
   - Integrate the exact rational LP solver from Challenge C051 to compute certified distance lower bounds for the 5-qubit code $[[5, 1, 3]]$ without floating-point approximations.

<!-- source: math_regge_geometry_and_holonomy.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Application Note: Discrete 4D Regge Calculus and Non-Abelian Holonomy Foundations'
kind: application-reference
audience:
- researchers
- physics-engineers
- coding-agents
status: active
maturity: emerging
claim_status: verified
authority_effect: "None"
mathematical_status:
  definitions:
    - simplicial_hinge_deficit_angle
    - cayley_menger_volume_metric
    - non_abelian_regge_holonomy
    - geometric_regge_bianchi_holonomy
  prose_theorems:
    - linear_nilpotence_distinguished_from_geometric_bianchi
    - basepoint_parallel_transport_bianchi_identity
  lean_theorems: []
  finite_computations: []
  declared_policies: []
  applications:
    - discrete_simplicial_spacetime_geometry
  open_conjectures: []
coefficient_domain: "ℚ[√·] / ℝ"
runtime_dependency: "Chapter 02 (Cochain Complexes, Repairs, and Quotients)"
governance_dependency: "None"
---

# Application Note: Discrete 4D Regge Calculus and Non-Abelian Holonomy Foundations

**Status:** Downstream Mathematical Application
**Context:** Rigorous formulation of discrete 4D simplicial geometry, deficit angles, non-Abelian parallel transport, and the geometric Regge Bianchi identity, distinguishing linear cochain nilpotence ($d_2 \circ d_1 = 0$) from nonlinear holonomy closure in $\mathrm{SO}(4)$.
**Authority:** None. Discrete simplicial differential geometry.

---

## 1. Discrete 4D Simplicial Geometry & Deficit Angles

In discrete 4D Regge calculus, spacetime is triangulated by an oriented 4-dimensional Euclidean simplicial manifold $K$. The metric data is carried entirely by squared edge lengths $l_{ij}^2 \in \mathbb{Q}_{>0}$ (or certified real algebraic extensions).

### 1.1 Simplex Nondegeneracy: Signed Cayley-Menger Determinants
For a $k$-simplex $\sigma = (v_0, \ldots, v_k)$ ($1 \le k \le 4$), the $(k+2) \times (k+2)$ Cayley-Menger matrix is:
$$CM_k = \begin{pmatrix} 0 & 1 & 1 & \cdots & 1 \\ 1 & 0 & l_{01}^2 & \cdots & l_{0k}^2 \\ 1 & l_{10}^2 & 0 & \cdots & l_{1k}^2 \\ \vdots & \vdots & \vdots & \ddots & \vdots \\ 1 & l_{k0}^2 & l_{k1}^2 & \cdots & 0 \end{pmatrix}$$

Under the conventional volume formula, a nondegenerate Euclidean simplex satisfies:
$$\det CM_k = (-1)^{k+1} 2^k (k!)^2 \operatorname{Vol}_k^2$$

Consequently, raw determinants are strictly negative in even simplex dimensions ($k=2, 4$):
- Unit 1-simplex (segment): raw determinant $= +2 > 0$
- Unit 2-simplex (triangle): raw determinant $= -3 < 0$
- Unit 3-simplex (tetrahedron): raw determinant $= +4 > 0$
- Unit 4-simplex (pentatope): raw determinant $= -5 < 0$

Requiring raw determinant positivity incorrectly rejects valid Euclidean triangles and 4-simplices. Geometric nondegeneracy requires **signed positivity**:
$$\boxed{(-1)^{k+1} \det CM_k > 0 \quad \text{for all } 1 \le k \le 4}$$
Equivalently, the edge Gram matrix $G_{ij} = \frac{l_{0i}^2 + l_{0j}^2 - l_{ij}^2}{2}$ ($1 \le i, j \le k$) must be strictly positive definite ($G \succ 0$).

### 1.2 Dihedral Angles via Signed Cofactors
Inside a 4-simplex $\sigma = (v_0, v_1, v_2, v_3, v_4)$, let $CM_4(\sigma)$ be the $6 \times 6$ Cayley-Menger matrix with row/column 0 as border and $1..5$ corresponding to vertices $v_0..v_4$. Let $\tau_i = \sigma \setminus \{v_i\}$ and $\tau_j = \sigma \setminus \{v_j\}$ be two tetrahedral faces intersecting at triangular hinge $h = \sigma \setminus \{v_i, v_j\}$. The internal dihedral angle $\theta_{ij}(\sigma)$ between $\tau_i$ and $\tau_j$ inside $\sigma$ is uniquely determined by the signed cofactors $\operatorname{Cof}(CM_4)_{a,b}$:
$$\cos \theta_{ij}(\sigma) = -\frac{\operatorname{Cof}(CM_4)_{i+1, j+1}}{\sqrt{\operatorname{Cof}(CM_4)_{i+1, i+1} \operatorname{Cof}(CM_4)_{j+1, j+1}}}$$

*Worked check (2026-10-20):* for the regular unit 4-simplex the diagonal cofactors are $4$ and the off-diagonal cofactor is $-1$, so $\cos\theta = 1/4$, the known dihedral angle $\arccos(1/4)$ of the regular 4-simplex. The formula as written relies on the diagonal cofactors being positive, which holds for $CM_4$; for a tetrahedron ($CM_3$) they are negative ($-3$ for the unit case) and the sign must be adjusted. The unit determinants listed in Section 1.1 ($2, -3, 4, -5$) were recomputed with exact rationals.

### 1.3 Simplicial Deficit Angles: Interior vs. Boundary Hinges
Curvature is concentrated on triangular hinges $h \in K^{(2)}$:
- **Interior Hinges:** For an interior hinge $h \in K^{(2)} \setminus \partial K$, the star of 4-simplices $\mathrm{Star}(h)$ forms a closed cyclic fan around $h$. The deficit angle measures the conical defect relative to full $2\pi$ Euclidean closure:
  $$\varepsilon_h := 2\pi - \sum_{\sigma \supset h} \theta_h(\sigma)$$
  When $\varepsilon_h = 0$, the metric geometry in the star of $h$ is locally isometric to flat $\mathbb{R}^4$.
- **Boundary Hinges:** For a boundary hinge $h \in \partial K^{(2)}$, where the star terminates at boundary tetrahedra, the deficit angle relative to flat half-space is:
  $$\varepsilon_h := \pi - \sum_{\sigma \supset h} \theta_h(\sigma)$$

---

## 2. Non-Abelian Parallel Transport and Hinge Holonomy

Because the rotation group $\mathrm{SO}(4)$ is non-Abelian, defining curvature holonomy requires declaring an explicit local frame, basepoint, and path conventions.

### 2.1 The Dual Graph and Basepoint Frame
1. **Simplicial Dual Graph:** Let $K^*$ denote the 1-skeleton of the Poincaré dual cell complex. Each node of $K^*$ corresponds to a 4-simplex $\sigma_a \in K^{(4)}$. Each directed dual edge $e^*_{ab} = (\sigma_a, \sigma_b)$ corresponds to a shared 3-simplex (tetrahedron) $\tau = \sigma_a \cap \sigma_b$.
2. **Declared Basepoint Frame:** Choose an arbitrary reference 4-simplex $\sigma_0 \in K^{(4)}$ and fix an orthonormal frame $e_{\mu}^{(0)}$ on $\sigma_0$.
3. **Face Transports:** Across each shared tetrahedron $\tau = \sigma_a \cap \sigma_b$, rigid face-matching induces a transition rotation $T_{ba} \in \mathrm{SO}(4)$ aligning the orthonormal coordinates of $\sigma_a$ with those of $\sigma_b$.
4. **Path Transport:** For any path $\gamma = (\sigma_0, \sigma_1, \ldots, \sigma_m)$ in the dual graph $K^*$, the total parallel transport is the ordered product:
   $$U(\gamma) = T_{m, m-1} \cdots T_{2, 1} T_{1, 0} \in \mathrm{SO}(4)$$

### 2.2 Local Hinge Rotation
Let $h$ be a triangular hinge. The star $\mathrm{Star}(h)$ consists of a sequence of 4-simplices $(\sigma_1, \sigma_2, \ldots, \sigma_p)$ ordered cyclically around $h$.
Around the minimal dual loop $\gamma_h = (\sigma_1, \sigma_2, \ldots, \sigma_p, \sigma_1)$ circulating $h$, parallel transport yields the local hinge holonomy:
$$R(h, \varepsilon_h) \in \mathrm{SO}(4)$$
In a local frame where the hinge triangle $h$ spans the $(x^1, x^2)$ plane, $R(h, \varepsilon_h)$ acts as a simple rotation by angle $\varepsilon_h$ in the orthogonal $(x^3, x^4)$ normal plane:
$$R(h, \varepsilon_h) = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & \cos \varepsilon_h & -\sin \varepsilon_h \\ 0 & 0 & \sin \varepsilon_h & \cos \varepsilon_h \end{pmatrix}$$

---

## 3. The Geometric Regge Bianchi Identity

### 3.1 Non-Abelian Holonomy Conservation Law & Coherent Boundary Words

In discrete 4D Regge calculus, non-Abelian curvature holonomies satisfy an exact geometric conservation law around closed dual boundaries (Hamber & Kagel, *Exact Bianchi identities in Regge gravity*, gr-qc/0107031, §2).

#### The Algebraic Path-Independence Obstruction
A crucial algebraic subtlety arises from the non-Abelian nature of $\mathrm{SO}(4)$: arbitrary, independently chosen access paths $\gamma_k$ from a basepoint $\sigma_0$ to each hinge $h_k$ do **not** yield an identity product. If an oriented boundary word satisfies $\prod_k \mathcal{R}_k = I$, replacing the access path to the first hinge with a path differing by a basepoint loop of holonomy $H \in \mathrm{SO}(4)$ conjugates only that factor:
$$\mathcal{R}_1' = H^{-1} \mathcal{R}_1 H \implies \mathcal{R}_1' \mathcal{R}_2 \cdots \mathcal{R}_m = H^{-1} \mathcal{R}_1 H \mathcal{R}_1^{-1} \neq I$$
which fails to equal identity for generic non-commuting rotations in $\mathrm{SO}(4)$.

#### Exact Coherent Boundary Construction
To obtain exact closure to $I_{\mathrm{SO}(4)}$, the access paths must be constructed via a **coherent dual boundary spanning tree**:

1. **Dual Boundary 2-Sphere:** Consider a primal edge $e = (v_1, v_2) \in K^{(1)}$. In the Poincaré dual complex $K^*$, the dual cell to $e$ is a 3-dimensional polyhedral cell $C_3^*(e)$, whose boundary is a closed polyhedral 2-sphere:
   $$S^2 = \partial C_3^*(e)$$
2. **Hinge Faces:** The 2-faces of $S^2$ correspond in 1-to-1 bijection with the triangular hinges $h \in K^{(2)}$ containing edge $e$.
3. **Coherent Access Tree:** Choose a basepoint 4-simplex $\sigma_0 \in S^2$. Select a spanning tree $\mathcal{T}$ of the 1-skeleton of $S^2$ rooted at $\sigma_0$. For each hinge face $h_k$, the access path $\gamma_k$ is the unique tree path in $\mathcal{T}$ from $\sigma_0$ to the hinge cycle.
4. **Cancellation of Dual Edge Transports:** When the hinge circulations are traversed in the orientation induced by the topological boundary operator $\partial S^2 = 0$, every dual edge $e^*_{ab} = (\sigma_a, \sigma_b)$ in the boundary complex is traversed exactly twice in opposite orientations: once in the forward direction $T_{ba}$ and once in the reverse direction $T_{ab} = T_{ba}^{-1}$.
5. **The Exact Geometric Regge Bianchi Theorem:**
   Because all internal tree legs and bounding dual edges cancel pairwise ($T_{ba} T_{ab} = I$), the expanded product word evaluates identically to the empty word in $\mathrm{SO}(4)$:
   $$\boxed{ \mathcal{P} \prod_{k=1}^m \left( U(\gamma_k) R(h_k, \varepsilon_k)^{\epsilon_k} U(\gamma_k)^{-1} \right) = I_{\mathrm{SO}(4)} }$$
   where $\epsilon_k \in \{+1, -1\}$ is the orientation sign of hinge face $h_k$ in $\partial C_3^*(e)$.
   *(For a vertex $v \in K^{(0)}$, the dual 4-cell $C_4^*(v)$ has boundary 3-sphere $S^3 = \partial C_4^*(v)$, which is tiled by dual 3-cells $C_3^*(e)$; summing the 3-cell boundary identities enforces total vertex closure).*

### 3.2 Distinction from Linear Cochain Nilpotence ($d_2 \circ d_1 = 0$)

A recurring defect in naive discrete geometric algorithms is conflating the geometric Bianchi identity with algebraic chain nilpotence:

| Property | Combinatorial Chain Nilpotence | Geometric Regge Bianchi Identity |
| :--- | :--- | :--- |
| **Equation** | $\partial_1 \circ \partial_2 = 0$ and $d_2 \circ d_1 = 0$ | $\mathcal{P} \prod_{k} U(\gamma_k) R(h_k, \varepsilon_k)^{\epsilon_k} U(\gamma_k)^{-1} = I_{\mathrm{SO}(4)}$ (same convention as Section 3.1; corrected 2026-10-20) |
| **Algebraic Character** | **Linear** operator identity over $\mathbb{Z}$ or $\mathbb{Q}$ | **Nonlinear** group product identity in $\mathrm{SO}(4)$ |
| **Metric Dependence** | **Metric-independent**: holds on any topology regardless of lengths | **Metric-dependent**: holds only when deficit angles and dihedral angles match Cayley-Menger metric data |
| **Carrier Space** | Abelian chain / cochain spaces $C_k(K), C^k(K)$ | Non-Abelian frame bundle / principal $\mathrm{SO}(4)$ bundle |
| **Linearized Limit** | Identical at all scales | Reduces to $\sum_k \varepsilon_k * h_k = 0$ only in weak-field limit ($\varepsilon_k \to 0$) |

---

## 4. Epistemic Scope Fence & Analogy Quarantine

> **Epistemic Scope Boundary:**
> Discrete 4D simplicial triangulations provide explicit finite carrier models for deficit angles, dihedral angles, and non-Abelian $\mathrm{SO}(4)$ holonomies. They do **not** constitute an empirical proof or mathematical derivation of:
> 1. Continuous Einstein general relativity or smooth pseudo-Riemannian manifolds;
> 2. Continuous Yang-Mills gauge field theories or electroweak unification;
> 3. Spontaneous symmetry breaking via the Higgs mechanism;
> 4. Spacetime supersymmetry (SUSY) or supergravity extensions.
>
> All former titles (such as `gauge_higgs_susy_bridge`) are retired. The mathematical content is strictly limited to discrete simplicial geometry and holonomy closure.

<!-- source: oesos_layers_index.md -->

# 02. Mathematics: Finite Mathematical Spine & Epistemic Calculus

**AuthorityEffect:** `None`  
**Estate:** `education/documentation/004_oepfp/math/`  
**Master Cartography:** [`../docs/00_master_synthesis_and_cartography.md`](../docs/00_master_synthesis_and_cartography.md)  
**Governing Standard:** Examiner Theoretical Minimum & Exact Verification Discipline  

---

## Overview & Role in the Architecture

The **Symbol Game Mathematical Spine** defines the finite, typed calculus that governs state transitions, obstruction measurements, and context extensions across the entire Proposal Fidelity Protocol (PFP).

The mathematics starts from the absolute minimum: a nullary **Primitive Difference** ($\diamond$) and the **Two-Rule OESOS Law**. Richer structures—such as discrete cochain complexes, homology quotients, linear programming dual certificates, and higher-dimensional homotopy types—are introduced strictly when an active obstruction requires them or an interface explicitly declares them.

```mermaid
graph TD
    A["01. Primitive Difference & OESOS Laws<br/>(L0 axioms, SG-L0 independence, R1/R2 rules, 5-branch decision)"] --> B["02. Executable Contexts & Reachability<br/>(L1/L2 contexts C=(X,Q,check,R), reachability, exhaustion E)"]
    B --> C["03. Quotient Obstruction & Homology<br/>(L3/L4 cochain C^0->C^1->C^2, Q^1=coker(d_0), Phi1, Gamma2, LP dual witnesses)"]
    C --> D["04. Context Extension & Descent<br/>(L5/L6 conservative lift, embedding, forget map, skeleton preservation)"]
    D --> E["05. Examiner Theorems Register<br/>(29 extracted theorems ENC-0111..0195 with invariant/boundary/witness/falsifier)"]
    E --> F["06. Higher Dimensions & HoTT<br/>(0/1/2/n-cells, path types for claim identity, HCT operad transport)"]
    F --> G["07. Obligations Register YAML<br/>(Machine-readable formal verification manifest)"]
```

---

## Fundamental State Trichotomy

Every state transition in this calculus adheres strictly to the fundamental trichotomy:

$$\boxed{
\text{Primitive Difference } \diamond \longrightarrow \text{Obstruction } \Omega \longrightarrow
\begin{cases}
\text{Elimination by admitted same-context repair } (\mathsf{Repair}) \\
\text{Certified structural exhaustion } (\mathsf{Survivor}) \\
\text{Conservative context extension } (\mathsf{Extend})
\end{cases}
}$$

---

## Progressive Reading Order

| Index | Document | Purpose & Scope | Key Invariants & Theorems |
|---|---|---|---|
| **01** | [`01_primitive_difference_and_oesos_laws.md`](./01_primitive_difference_and_oesos_laws.md) | **Foundations & Axioms** | Layer 0 ($L_0$), Primitive Difference $\diamond$, SG-L0 graph non-determination theorem, OESOS governing law, SG-L1 R1 priority theorem, and the exact 5-branch decision form. |
| **02** | [`02_executable_contexts_and_reachability.md`](./02_executable_contexts_and_reachability.md) | **Executable Contexts** | Layers 1 & 2 ($L_1, L_2$), context tuple $C = (X_C, Q_C, \operatorname{check}_C, \mathcal{R}_C)$, context depth, reachability closure $\operatorname{Reach}_C(x)$, and structural exhaustion certification. |
| **03** | [`03_quotient_obstruction_and_homology.md`](./03_quotient_obstruction_and_homology.md) | **Homological Calculus** | Layers 3 & 4 ($L_3, L_4$), discrete cochains $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$, $d_1 d_0 = 0$, quotient space $Q^1 = \operatorname{coker}(d_0)$, obstruction mass $\Phi_1$, closure defect $\Gamma_2$, and LP duality certifiers. |
| **04** | [`04_conservative_context_extension_and_descent.md`](./04_conservative_context_extension_and_descent.md) | **Context Extension & Descent** | Layers 5 & 6 ($L_5, L_6$), Context Extension Calculus (CEC), conservative extension predicates, forgetful projections, and skeleton preservation ($\operatorname{skel}_n$). |
| **05** | [`05_examiner_theorems_and_invariant_register.md`](./05_examiner_theorems_and_invariant_register.md) | **The 29 Extracted Theorems** | Register of the 29 extracted spine theorems (ENC-0111 through ENC-0195, with gaps; corrected 2026-10-20 from "31") structured under the Examiner Theoretical Minimum (Invariant, Boundary, Witness, Falsifier). Read its audit note first. |
| **06** | [`06_higher_dimensions_and_hott_typing.md`](./06_higher_dimensions_and_hott_typing.md) | **Higher Geometry & Types** | Symbols in higher dimensions: 0-cells, 1-cells, 2-cells, Homotopy Type Theory (HoTT) identity paths, and higher category theory (HCT) operad transport. |
| **07** | [`07_mathematical_obligations_register.yaml`](./07_mathematical_obligations_register.yaml) | **Obligations Manifest** | Machine-readable YAML register of 38 verification obligations and proof targets; re-statused 2026-10-20 against source (2 PROVED, 6 TESTED-FINITE, 30 OPEN). |
| **08** | [`08_dynamics_and_adjunction_boundaries.md`](./08_dynamics_and_adjunction_boundaries.md) | **Adjunction Dynamics (exploratory)** | Conjecture-grade derivation of operator classes from a lift and forget adjunction; not proved. |
| **09** | [`09_staged_mathematical_scope_and_owner_boundaries.md`](./09_staged_mathematical_scope_and_owner_boundaries.md) | **Staged Scope & Owners** | Staged demonstration families and their code owners, with a 2026-10-20 path check. |

> **Numbering note (2026-10-20):** these Series B files share the prefixes `01_` to `09_` with the canonical spine files `01_math_*` to `09_math_*`, which are different documents indexed in [`README.md`](./README.md). Cite both series by full filename.

---

## Examiner Theoretical Minimum Format

Every formal claim in this spine satisfies the four-part **Examiner Theoretical Minimum**:
1. **Invariant:** The exact formal predicate that holds.
2. **Boundary:** The explicit carrier and hypotheses under which it holds.
3. **Witness:** The exact certificate, rational matrix calculation, or replay receipt deciding truth.
4. **Falsifier:** The precise counterexample, boundary deformation, or defect that invalidates it.

<!-- source: README.md -->

---
documentation_contract: symbol-game-documentation/v1
title: 'Symbol Game Mathematical Estate: 10-Chapter Canonical Spine'
kind: mathematical-reference
audience:
- researchers
- engineers
- coding-agents
status: active
maturity: canonical
claim_status: reference-index
authority_effect: "None"
source_paths:
- education/documentation/004_oepfp/math/README.md
prerequisites: []
verification: scoped Markdown and local-link checks; see architecture review 65; 2026-10-22 recheck at 305b9690f9 of the C4 arithmetic, chapter 08 zeta identity, and the obligation-status counts; the 2026-10-20 file index was not rebuilt
aliases: []
related: []
last_verified: 2026-10-22
---

# Symbol Game Mathematical Estate: 10-Chapter Canonical Spine

**Status:** Canonical Mathematics Master Index
**Authority:** None. Mathematical models, exact rational certifiers, and epistemic fences.

This directory indexes the canonical 10-chapter mathematical spine of the Symbol Game and Minimal Symbol System (MSS). The structure distinguishes these namespaces; the index itself does not execute a gate:

$$\boxed{ \text{Math Chapter } (\text{MATH-}k) \iff \text{Typed Carrier} \iff \text{Packet Family Contract} \iff \text{Row Verifier} \iff \text{Receipt} }$$

distinct from runtime stages or legacy chapter indices ($\text{Genesis } S(n) \neq \text{MSS-}N \neq \text{SG-}N \neq \text{PKT-}K$).

Chapter 09 separates its finite spectral examples from quarantined conjectural bridges. Operational cycle breaking (`GODEL_BREAK`) is discussed in runtime governance, finite non-factorization statements in Chapter 05 (Contexts & Observers), and discrete geometric curvature in downstream application notes. The table's mathematical-status labels describe the indexed documents; they are not a fresh proof audit or build result.

## Start with one finite certificate

For a first reading, take Chapters [02](02_math_cochain_complexes_repairs_and_quotients.md) and [03](03_math_obstruction_mass_duality_and_exact_lp.md), then work [the C4 certificate supplement](10_finite_qm_certificate_scope.md). You need signed arithmetic and ordered lists; the supplement introduces the matrix and dual notation. Read the [workflow walkthrough](../docs/23_finite_qm_workflow_walkthrough.md) when you are ready to prepare a bound request.

The numbered spine remains **00–09**. File `10_finite_qm_certificate_scope.md` is an instructional supplement, not an eleventh spine chapter, a runtime stage, or a physical-QM derivation. Its teaching task is to explain why a residual of three is optimal and why subtracting a coboundary preserves the quotient class. Follow with [residual repair](../rewriting/finite_qm_residual_repair.md) to distinguish a corrected proposal from a changed problem.

**Prediction check:** If the fourth edge points from vertex 0 to vertex 3, should its potential difference be `a3-a0` or `a0-a3`? The first. Write that convention before calculating. A reversed drawing requires a corresponding change in the data and maps.

## Listen, then watch

This block is a recording plan for the index. It was not recorded on 2026-10-22. AuthorityEffect: None.

**Plain opening.** The spine has chapters 00 through 09. File 10 is a worked example, not an eleventh chapter and not a runtime stage. The number to remember from that example is 3.

**Terms at first use.** A spine chapter is one of the ten mathematical notes numbered 00 to 09. A supplement is an extra note, here file 10. A residual is what remains after heights explain the measured edges. Phi one is the smallest such residual, as a sum of absolute values.

**One number before the index.** On the four-edge example, the path 2, minus 3, plus 5 adds to 4. The direct edge says 7. The leftover is 3. Only after that number does the general rule apply: chapter numbers, game levels and runtime stages are different lists, and a matching numeral does not make them the same object.

**A check you can fail.** If you call file 10 "chapter 10" or "stage 10", the check fails. The spine stops at chapter 09. The eleven public runtime stages are a third list.

**Spoken segment.** Duration: 30 seconds. One idea: the leftover 3 is not a stage number.

> Two, minus three, plus five, is four. The direct edge says seven. Seven minus four is three. That three is a leftover on one supplied example. It is not chapter three, not level three, and not stage three. File ten holds the example. The spine stops at chapter nine.

**Check with no screen.** What does the path two, minus three, plus five add to? If you said three, you jumped to the leftover. The path is four. The leftover, against seven, is three.

**Video beats.**

| Time | On screen | Narration |
| --- | --- | --- |
| 0:00–0:10 | spine 00–09 | "The spine is chapters zero through nine. File ten is a supplement." |
| 0:10–0:20 | 2 − 3 + 5 = 4 | "Two, minus three, plus five, is four." |
| 0:20–0:30 | 7 − 4 = 3 | "Seven minus four is three. Three is a leftover, not a stage." |
| 0:30–0:40 | three lists | "Chapters, game levels and runtime stages are three lists. A shared numeral is not an identity." |

Teachers can use the supplement's worked, faded and independent exercises plus its speakable storyboard. The exercises include answer feedback; no learner trial, media playback or native certificate check is claimed by this index update. Six research stages **P0–P5**, eleven public runtime stages, and 101 numbered curriculum specifications are separate indexing systems; see [the levels catalogue](../levels/README.md).

---

## 1. The Canonical 10-Chapter Spine

| Chapter | Title & Link | Mathematical Status | Primary Topics & Governing Discipline |
| :---: | :--- | :--- | :--- |
| **00** | [`00_math_scope_provenance_and_notation.md`](./00_math_scope_provenance_and_notation.md) | Verified Foundation | Namespace firewall ($\text{Genesis } S(n) \neq \text{MSS-}N \neq \text{SG-}N \neq \text{PKT-}K$), naming pressure $NP(n)$, 7-grade claim taxonomy, Declared Exact/Certified Scalar Law, and dependency map. |
| **01** | [`01_math_difference_cuts_and_rigidity.md`](./01_math_difference_cuts_and_rigidity.md) | Prose proofs; Lean statements in `lean4/SnTower.lean`, a default build root (not built in the 2026-10-20 check) | Formal ground `<>` vs primitive difference $R_{\mathrm{diff}}$, $a R b \land \operatorname{Irrefl}(R) \implies a \ne b$, minimal carrier $\mathbb{B}$, directed cut $D_2$ rigidity ($\operatorname{Aut}(D_2)=\{\mathrm{id}\}$), symmetric link $S_2$, no non-constant invariant classifier, rewrite determinism witness tuple, Lean 4 theorems. |
| **02** | [`02_math_cochain_complexes_repairs_and_quotients.md`](./02_math_cochain_complexes_repairs_and_quotients.md) | Verified Core | Altitudes and slopes intuition, cochain complex $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ over declared field $K$ (specializing to $\mathbb{Q}$), pure 1-skeletons vs declared 2-cells, exact repairs $B^1$, quotient space $Q^1 = C^1 / \operatorname{im}(d_0)$. |
| **03** | [`03_math_obstruction_mass_duality_and_exact_lp.md`](./03_math_obstruction_mass_duality_and_exact_lp.md) | LP Core; Lean weak-duality statement not typechecked (file header) | $\ell^1$ quotient obstruction mass $\Phi_n$, closure diagnostic $\Gamma_2$, stabilized survivors in $H^1$, exact dual witnesses ($d_0^* y = 0, |y_e| \le \omega_e$), three-condition optimality certification, Lean 4 weak duality. |
| **04** | [`04_math_minimal_representatives_and_hodge.md`](./04_math_minimal_representatives_and_hodge.md) | Polyhedral & Hodge Core | Minimal representatives vs harmonic cochains, coset projection onto $(\operatorname{im} d_0)^\perp$, harmonic restriction to closed classes $H^1$, filled-triangle counterexample, 3-cycle non-uniqueness/density, canonical selector $\Pi_1$ via finite maximal-sparsity face enumeration, discrete Hodge decomposition $C^1 = \operatorname{im}(d_0) \oplus \mathcal{H}^1 \oplus \operatorname{im}(d_1^*)$. |
| **05** | [`05_math_contexts_observers_and_detector_adequacy.md`](./05_math_contexts_observers_and_detector_adequacy.md) | Verified Semantics & Non-Factorization | Context categories $\mathcal{C}_n$, action $\rho_n$, contextual non-congruence witnesses, de-overloaded observer $\mathcal{O}=(C, p, \sim, W, V, \tau)$, 5 cardinal questions, detector adequacy via calibration fixtures ($[p(s_+)] = [0]$), and finite non-factorization statements (`PaperER007.lggr_global_green_does_not_descend`, local observation cannot factor global truth; Lean wrappers whose `LGGR` import does not load at the pin, per the file header). |
| **06** | [`06_math_extension_descent_and_lift_contracts.md`](./06_math_extension_descent_and_lift_contracts.md) | Verified Contract | Lift contract $\Lambda_n = (w, E, m, F_n, U_n, I_n^\bullet, \pi)$, graded algebraic cochain maps commuting with differentials, syntax retraction $U_n \circ F_n = \mathrm{id}$, inclusion-minimality vs global minimum-cardinality lower bounds, invariant skeleton $\operatorname{Skel}_n$, naming pressure $NP(n+1) = NP(n) + \Delta(W_n)$. |
| **07** | [`07_math_filtered_diagrams_persistence_and_survivors.md`](./07_math_filtered_diagrams_persistence_and_survivors.md) | Verified Category / Formal Series | Conditional filtered diagrams $D: (\mathbb{N}, \le) \to \mathbf{FinSym}$, ind-objects and presheaf colimits as filtered colimits of sets, directed colimit cohomology $H^1_\infty$ via $(I_n^1)^*$, survivor module, free commutative survivor monoid $\mathcal{H}$, formal generating function $\zeta_{\mathrm{surv}}(z) \in \mathbb{Z}[[z]]$, analytic convergence fence. |
| **08** | [`08_math_transfer_operators_periodic_orbits_and_zeta.md`](./08_math_transfer_operators_periodic_orbits_and_zeta.md) | Verified Spectral Example | De Bruijn transition graph $B(2,1)$, formal ground `<>` vs primitive difference $R_{\mathrm{diff}}$, transition matrix $A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, topological entropy $\log 2$, Artin-Mazur dynamical zeta $\zeta_A(z) = (1-2z)^{-1}$ (single pole at $z=1/2$, zero finite zeros in $\mathbb{C}$), primitive periodic orbits $\pi(n)$. |
| **09** | [`09_math_reversal_spectral_shadows_and_quarantine.md`](./09_math_reversal_spectral_shadows_and_quarantine.md) | Spectral Branch & Epistemic Quarantine | Graph orientation reversal, path profunctors, orbit length/weight invariance, refutation of shift path-reversal reflection fallacy ($\zeta_A(0) \neq \zeta_A(1)$), completed regular-graph Ihara functional equation $P((qu)^{-1}) = (qu^2)^{-N} P(u)$ ($s \leftrightarrow 1-s$), infinite prime classes in rational graph zetas, Alon-Boppana on second eigenvalue, finite Ramanujan condition ($|\lambda| \le 2\sqrt{q}, q \ge 2$), tripartite zeta separation, epistemic quarantine ledger. |

---

## 2. Downstream Applications

Downstream applications of the discrete cochain and simplicial mathematics are isolated in modular reference notes:

- **Databases & View Maintenance:** [`bqnf_cochain_views.md`](./bqnf_cochain_views.md)  
  *Discrete Hodge decomposition applied to relational schemas and Boundary-Quotient Normal Form (BQNF) view maintenance; explicit view-output mappings, distinction between constraint preservation and view recomputation, and declaration of normalization as design policy.*
- **Discrete Simplicial Spacetime Geometry & Holonomy:** [`math_regge_geometry_and_holonomy.md`](./math_regge_geometry_and_holonomy.md)  
  *Discrete 4D Regge calculus, signed Cayley-Menger nondegeneracy ($(-1)^{k+1} \det CM_k > 0$), Gram matrix positive-definiteness, signed cofactor dihedral angles, interior vs boundary hinges, non-Abelian $\mathrm{SO}(4)$ parallel transport, coherent dual boundary spanning trees for exact Bianchi closure, and distinction from linear cochain nilpotence ($d_2 \circ d_1 = 0$). Gauge/Higgs/SUSY bridges are explicitly unadmitted.*
- **Higher-Degree Cell Complexes & Discrete Bianchi Identities:** [`math_higher_cochains_and_bianchi_obstructions.md`](./math_higher_cochains_and_bianchi_obstructions.md)  
  *Graded complexes $C^k \xrightarrow{d_k} C^{k+1}$, all-degree nilpotence $d_k \circ d_{k-1} = 0$, the discrete Bianchi identity $d_2 d_1 = 0$, higher-degree quotient obstruction functionals $\Phi_k([H])$, exact rational dual cavity witnesses, and discrete Green-Schwarz cup product anomaly cancellation $d_3 H = \operatorname{Tr}(F \smile F)$. Grounded in Demos 6, 7, 9, 11 and Challenges C011–C020.*
- **Antimorphic Path Algebra & Epistemic Diagnostics:** [`math_antimorphism_and_path_inversion.md`](./math_antimorphism_and_path_inversion.md)  
  *Free path categories $\mathcal{P}(G)$, contravariant involution functor $(-)^{\dagger}$ satisfying $((e)^\dagger)^\dagger = e$ and $(p \cdot q)^\dagger = q^\dagger \cdot p^\dagger$, signed graph frustration index $I(G, \sigma) = \Phi_1([\sigma])$, the 5 empirical failure modes (AM-1 through AM-4, AM-FSP-2), failure of the identity as a sign-reversing involution, and the Epistemic Quarantine Ledger.*
- **Polygraph 2-Cell Rewriting & Confluence:** [`math_polygraph_rewriting_and_confluence.md`](./math_polygraph_rewriting_and_confluence.md)  
  *2-polygraphs $(\Sigma_0, \Sigma_1, \Sigma_2)$, rewriting steps as oriented 2-cells $u \Rightarrow v$, step continuity $v_i = u_{i+1}$, divergent peak claims, Newman's lemma for well-founded confluence, Stage 11 capability floor, and canonical RFC 8785 JSON receipts. Grounded in Demo Polygraph Confluence and Challenges C046, C050.*
- **Constrained Decoding & Token Frontiers:** [`math_constrained_decoding_and_token_frontiers.md`](./math_constrained_decoding_and_token_frontiers.md)  
  *The simplex $\ell_1$ invariance theorem ($\|p\|_1 \equiv 1$ on $\Delta(V)$), syntax-directed dynamic logit masking, Bayesian re-normalization, fail-stop zero retained mass refusal, exact rational probability representation, and the Three-Layer Sovereignty Boundary. Grounded in Demo Token Frontier and Challenges C001–C010.*
- **Quantum MUB(6) Deltoid Cusp Obstruction & Stabilizers:** [`math_quantum_mub_and_stabilizers.md`](./math_quantum_mub_and_stabilizers.md)  
  *Finite Mutually Unbiased Bases, composite dimension $d=6$ obstruction, Segre variety corner-minor locus, Deltoid cusp desingularization, exact rational parameters, 6-cycle circulation $\Gamma = 12133/5000 > 0$, irreducible quotient obstruction $\Phi_1([c_1]) \ge 12133/5000$, and Pauli stabilizer code distance certification over symplectic $\mathbb{F}_2^{2n}$.*
- **Epistemic Immune System & Negative Selection:** [`math_epistemic_immune_system_and_negative_selection.md`](./math_epistemic_immune_system_and_negative_selection.md)  
  *Detector state spaces $\mathcal{D}$, sealed Self-Panel $S_{\mathrm{sealed}}$, the Negative Selection Algorithm (NSA) Thymus Gate with zero false positives on the sealed self-panel when the screened detector is the executed one, the Two-Signal Danger Activation Gate ($\text{Signal}_1 \land \text{Signal}_2$), clonal selection with affinity maturation, and Regulatory T-cell (Treg) peripheral tolerance. Grounded in Challenges C081–C090 and Demo EIS Failure Classes.*

---

## 3. Mathematical Appendices, Runtime Governance & Crosswalks

- **Challenges & Demos Master Crosswalk:** [`math_challenges_and_demos_crosswalk.md`](./math_challenges_and_demos_crosswalk.md)  
  *Comprehensive bi-directional mapping between the 10 canonical math chapters, the 30 executable demos (`pilots/demo_003/`), the 143 challenge specifications (`pilots/demo_004/`), and the 10 downstream application notes.*
- **Information-Theoretic Limits:** [`information_theoretic_limits.md`](./information_theoretic_limits.md)  
  *Fano's inequality and equivocation lower bounds on unverified proposal prediction under declared joint probability distributions.*
- **Runtime Governance & Execution Boundaries:** [`bounded_execution_and_authority_separation.md`](./bounded_execution_and_authority_separation.md)  
  *Operational realization of proposer/verifier separation, the sufficient composite bounded-execution theorem, canonical terminal sum type $\mathbb{T}_S$, dynamic ancestor stack cycle breaking with full evaluation-state keys, the R-B-G master horizon protocol as an explicit projection, and the cleaned-up dependent standing type $\mathsf{Standing}_S(x, y)$.*

---

## 4. Complete File Index (2026-10-20)

This folder holds 33 files. Two numbered series share the prefixes `01_` to `09_`; they are different documents, and the files are not renamed. Cite them by full filename.

**Series A, the canonical spine (`NN_math_*`, this README).**

| No. | File | Topic |
| :---: | :--- | :--- |
| 00 | [`00_math_scope_provenance_and_notation.md`](./00_math_scope_provenance_and_notation.md) | Scope, provenance, notation |
| 01 | [`01_math_difference_cuts_and_rigidity.md`](./01_math_difference_cuts_and_rigidity.md) | Difference, cuts, rigidity |
| 02 | [`02_math_cochain_complexes_repairs_and_quotients.md`](./02_math_cochain_complexes_repairs_and_quotients.md) | Cochains, repairs, quotients |
| 03 | [`03_math_obstruction_mass_duality_and_exact_lp.md`](./03_math_obstruction_mass_duality_and_exact_lp.md) | Obstruction mass, exact LP |
| 04 | [`04_math_minimal_representatives_and_hodge.md`](./04_math_minimal_representatives_and_hodge.md) | Minimal representatives, Hodge |
| 05 | [`05_math_contexts_observers_and_detector_adequacy.md`](./05_math_contexts_observers_and_detector_adequacy.md) | Contexts, observers |
| 06 | [`06_math_extension_descent_and_lift_contracts.md`](./06_math_extension_descent_and_lift_contracts.md) | Extension, descent, lifts |
| 07 | [`07_math_filtered_diagrams_persistence_and_survivors.md`](./07_math_filtered_diagrams_persistence_and_survivors.md) | Filtered diagrams, survivors |
| 08 | [`08_math_transfer_operators_periodic_orbits_and_zeta.md`](./08_math_transfer_operators_periodic_orbits_and_zeta.md) | Transfer operators, zeta |
| 09 | [`09_math_reversal_spectral_shadows_and_quarantine.md`](./09_math_reversal_spectral_shadows_and_quarantine.md) | Reversal, spectral quarantine |
| 10 | [`10_finite_qm_certificate_scope.md`](./10_finite_qm_certificate_scope.md) | Supplement: C4 certificate (not a spine chapter) |

**Series B, the OESOS layer notes (`NN_<topic>`, indexed by [`oesos_layers_index.md`](./oesos_layers_index.md)).**

| No. | File | Topic |
| :---: | :--- | :--- |
| 01 | [`01_primitive_difference_and_oesos_laws.md`](./01_primitive_difference_and_oesos_laws.md) | L0 and the two-rule law |
| 02 | [`02_executable_contexts_and_reachability.md`](./02_executable_contexts_and_reachability.md) | L1 and L2 contexts, reachability |
| 03 | [`03_quotient_obstruction_and_homology.md`](./03_quotient_obstruction_and_homology.md) | L3 and L4 quotient obstruction |
| 04 | [`04_conservative_context_extension_and_descent.md`](./04_conservative_context_extension_and_descent.md) | L5 and L6 extension, descent |
| 05 | [`05_examiner_theorems_and_invariant_register.md`](./05_examiner_theorems_and_invariant_register.md) | Register of 29 extracted theorems |
| 06 | [`06_higher_dimensions_and_hott_typing.md`](./06_higher_dimensions_and_hott_typing.md) | Higher cells, HoTT lens |
| 07 | [`07_mathematical_obligations_register.yaml`](./07_mathematical_obligations_register.yaml) | Machine-readable obligations register |
| 08 | [`08_dynamics_and_adjunction_boundaries.md`](./08_dynamics_and_adjunction_boundaries.md) | Exploratory adjunction dynamics (conjecture grade) |
| 09 | [`09_staged_mathematical_scope_and_owner_boundaries.md`](./09_staged_mathematical_scope_and_owner_boundaries.md) | Staged demonstrations and code owners |
| — | [`oesos_layers_index.md`](./oesos_layers_index.md) | Index of Series B |

**Application notes and appendices (unnumbered).** [`bqnf_cochain_views.md`](./bqnf_cochain_views.md), [`math_regge_geometry_and_holonomy.md`](./math_regge_geometry_and_holonomy.md), [`math_higher_cochains_and_bianchi_obstructions.md`](./math_higher_cochains_and_bianchi_obstructions.md), [`math_antimorphism_and_path_inversion.md`](./math_antimorphism_and_path_inversion.md), [`math_polygraph_rewriting_and_confluence.md`](./math_polygraph_rewriting_and_confluence.md), [`math_constrained_decoding_and_token_frontiers.md`](./math_constrained_decoding_and_token_frontiers.md), [`math_quantum_mub_and_stabilizers.md`](./math_quantum_mub_and_stabilizers.md), [`math_epistemic_immune_system_and_negative_selection.md`](./math_epistemic_immune_system_and_negative_selection.md), [`math_challenges_and_demos_crosswalk.md`](./math_challenges_and_demos_crosswalk.md), [`information_theoretic_limits.md`](./information_theoretic_limits.md) and [`bounded_execution_and_authority_separation.md`](./bounded_execution_and_authority_separation.md), plus this README. Count: 11 + 10 + 11 + 1 = 33.

---

## 5. Historical Disposition of the Legacy 19-File Estate

| Legacy File | Status & Disposition | Destination in Reformed Architecture |
| :---: | :--- | :--- |
| **0** | Merged | [`01_math_difference_cuts_and_rigidity.md`](./01_math_difference_cuts_and_rigidity.md) |
| **1** | Merged | [`01_math_difference_cuts_and_rigidity.md`](./01_math_difference_cuts_and_rigidity.md) |
| **2** | Tightened | [`02_math_cochain_complexes_repairs_and_quotients.md`](./02_math_cochain_complexes_repairs_and_quotients.md) |
| **3** | Merged with 18 | [`03_math_obstruction_mass_duality_and_exact_lp.md`](./03_math_obstruction_mass_duality_and_exact_lp.md) |
| **4** | Merged with 12 | [`05_math_contexts_observers_and_detector_adequacy.md`](./05_math_contexts_observers_and_detector_adequacy.md) |
| **5** | Corrected | [`06_math_extension_descent_and_lift_contracts.md`](./06_math_extension_descent_and_lift_contracts.md) |
| **6** | Merged with 16 | [`07_math_filtered_diagrams_persistence_and_survivors.md`](./07_math_filtered_diagrams_persistence_and_survivors.md) |
| **7** | Corrected & Kept | [`08_math_transfer_operators_periodic_orbits_and_zeta.md`](./08_math_transfer_operators_periodic_orbits_and_zeta.md) |
| **8** | Optimization merged with 17; unproved adjunction removed | [`04_math_minimal_representatives_and_hodge.md`](./04_math_minimal_representatives_and_hodge.md) |
| **9** | Merged with 10 | [`09_math_reversal_spectral_shadows_and_quarantine.md`](./09_math_reversal_spectral_shadows_and_quarantine.md) |
| **10** | Merged with 9; RH / dagger failure claims quarantined | [`09_math_reversal_spectral_shadows_and_quarantine.md`](./09_math_reversal_spectral_shadows_and_quarantine.md) |
| **11** | Extracted Lean/Tarski; 6NF retired | [`01_math_difference_cuts_and_rigidity.md`](./01_math_difference_cuts_and_rigidity.md) |
| **12** | Merged with 4; $\tau$ de-overloaded | [`05_math_contexts_observers_and_detector_adequacy.md`](./05_math_contexts_observers_and_detector_adequacy.md) |
| **13** | Dismantled; pieces moved to runtime & applications | [`bounded_execution_and_authority_separation.md`](./bounded_execution_and_authority_separation.md), [`math_regge_geometry_and_holonomy.md`](./math_regge_geometry_and_holonomy.md) |
| **14** | Moved to governance history | [`bounded_execution_and_authority_separation.md`](./bounded_execution_and_authority_separation.md) |
| **15** | Split into governance & optional info-theory appendix | [`information_theoretic_limits.md`](./information_theoretic_limits.md), [`bounded_execution_and_authority_separation.md`](./bounded_execution_and_authority_separation.md) |
| **16** | Merged with 6; demoted from actual infinite tower | [`07_math_filtered_diagrams_persistence_and_survivors.md`](./07_math_filtered_diagrams_persistence_and_survivors.md) |
| **17** | Hodge merged with 8; BQNF moved to applications | [`04_math_minimal_representatives_and_hodge.md`](./04_math_minimal_representatives_and_hodge.md), [`bqnf_cochain_views.md`](./bqnf_cochain_views.md) |
| **18** | Merged with 3; Zero-Float Law generalized | [`03_math_obstruction_mass_duality_and_exact_lp.md`](./03_math_obstruction_mass_duality_and_exact_lp.md) |
| **19** | Moved to spectral branch (Ihara/Ramanujan, $q \ge 2$) | [`09_math_reversal_spectral_shadows_and_quarantine.md`](./09_math_reversal_spectral_shadows_and_quarantine.md) |
| **20** | Split: `GODEL_BREAK` moved to runtime; non-factorization to math | [`bounded_execution_and_authority_separation.md`](./bounded_execution_and_authority_separation.md), [`05_math_contexts_observers_and_detector_adequacy.md`](./05_math_contexts_observers_and_detector_adequacy.md) |
| **21** | Renamed & generalized to 4D non-Abelian holonomy Bianchi | [`math_regge_geometry_and_holonomy.md`](./math_regge_geometry_and_holonomy.md) |
