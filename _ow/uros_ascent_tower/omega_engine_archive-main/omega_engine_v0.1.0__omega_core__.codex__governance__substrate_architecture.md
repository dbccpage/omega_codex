--- yaml
title: substrate_architecture
file_name: substrate_architecture.md
file_location: ~/anomalon_kernel/docs/reference/architecture/omega_engine_architecture/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 38526510f3101ed6b9a5777ea4090493932525c74b50a56953aa7a738d424502
version: 1
---
# Substrate Architecture: Auto-Poietic Computational Self-Transcendence

**Status:** Phase 0 — Specification
**Owner:** substrate-architect agent
**Integration:** omega_core/src/catkit/substrate/

---

## Executive Summary

The Substrate Architecture enables the Anomalon system to recognize when its current computational substrate (Rust) is insufficient for expressing required mathematical structures, and to design, validate, and implement extensions or entirely new computational substrates.

This is the auto-poietic loop: **the system can modify its own computational foundation**.

---

## 1. The Auto-Poiesis Problem

### 1.1 Current State

Anomalon is implemented in Rust. Rust provides:
- **Affine types** via ownership (resources used at most once)
- **Region types** via lifetimes (scoped validity)
- **Algebraic data types** via enums (sum types)
- **Trait-based polymorphism** (bounded parametric polymorphism)
- **Const generics** (limited dependent types)
- **GATs** (partial higher-kinded types)

### 1.2 What Rust Cannot Express

| Mathematical Structure | Why Rust Fails | Impact on Anomalon |
|-----------------------|----------------|-------------------|
| **Higher-kinded types** (Functor<F>) | No type-level abstraction over type constructors | catkit functors require manual instantiation |
| **Dependent types** | Types cannot depend on runtime values | Cannot encode proof obligations in types |
| **Universe polymorphism** | No Type : Type hierarchy | Cannot abstract over type levels |
| **Effect systems** | No tracking of computational effects | Side effects invisible to type checker |
| **Refinement types** | No constrained subtypes | Invariants checked at runtime, not compile time |
| **Graded modal types** | No quantitative type theory | Resource tracking manual |

### 1.3 The Auto-Poietic Goal

When the system encounters a mathematical structure M that cannot be expressed in Rust:

```
┌─────────────────────────────────────────────────────────────┐
│                    AUTO-POIETIC LOOP                        │
│                                                             │
│  ┌─────────┐     ┌──────────────┐     ┌─────────────────┐  │
│  │ Detect  │ --> │ Design       │ --> │ Implement       │  │
│  │ Limit   │     │ Extension    │     │ Extension       │  │
│  └─────────┘     └──────────────┘     └─────────────────┘  │
│       ^                                        │            │
│       │                                        v            │
│  ┌─────────────────────────────────────────────────────┐   │
│  │              Expanded Substrate                      │   │
│  │         (can now express structure M)                │   │
│  └─────────────────────────────────────────────────────┘   │
└─────────────────────────────────────────────────────────────┘
```

---

## 2. Substrate Hierarchy

### 2.1 Levels of Intervention

| Level | Description | Example | Complexity |
|-------|-------------|---------|------------|
| **L0: Runtime** | Runtime checks, assertions | `assert!(x > 0)` | Trivial |
| **L1: Macros** | Compile-time code generation | `proc_macro` | Low |
| **L2: Embedded DSL** | DSL hosted in Rust | Free monad, tagless final | Medium |
| **L3: Transpilation** | Compile richer language to Rust | Lean → Rust, Agda → Rust | High |
| **L4: New Substrate** | Design new language | Anomalon-specific language | Very High |

### 2.2 Decision Framework

```
Structure M cannot be expressed in Rust
                │
                v
        ┌───────────────┐
        │ Is M a proof  │──Yes──> L3: Use Lean 4 / Agda
        │ obligation?   │         for verified extraction
        └───────────────┘
                │ No
                v
        ┌───────────────┐
        │ Is M purely   │──Yes──> L1: Use proc_macro
        │ syntactic?    │         for code generation
        └───────────────┘
                │ No
                v
        ┌───────────────┐
        │ Does M need   │──Yes──> L2: Embedded DSL
        │ custom eval?  │         (Free monad pattern)
        └───────────────┘
                │ No
                v
        ┌───────────────┐
        │ Is M a new    │──Yes──> L4: New language design
        │ computation   │         (significant undertaking)
        │ paradigm?     │
        └───────────────┘
                │ No
                v
        L0: Runtime checks sufficient
```

---

## 3. Omega Core Integration

### 3.1 Module Structure

```
omega_core/src/catkit/substrate/
├── mod.rs                  # Public exports
├── type_system.rs          # Type/Kind/Universe primitives
├── effect_system.rs        # Effect tracking infrastructure
├── graded_modal.rs         # Quantitative type theory
├── dsl_scaffold.rs         # Free monad + tagless final
├── transpiler.rs           # Source-to-source framework
├── bootstrap.rs            # Self-modification primitives
└── expressibility.rs       # Structure → Verdict analysis
```

### 3.2 Core Traits

```rust
/// Expressibility analysis: can structure M be computed in substrate S?
pub trait SubstrateEvolution {
    /// Analyze whether mathematical structure is expressible
    fn can_express(&self, structure: &MathStructure) -> ExpressibilityVerdict;

    /// Propose an extension to express the structure
    fn propose_extension(&self, structure: &MathStructure) -> SubstrateProposal;

    /// Validate extension preserves existing semantics
    fn validate_extension(&self, proposal: &SubstrateProposal) -> ValidationResult;

    /// Apply extension (triggers rebuild)
    fn apply_extension(&self, proposal: &SubstrateProposal) -> Result<(), BootstrapError>;
}

/// Result of expressibility analysis
pub enum ExpressibilityVerdict {
    /// Directly expressible in current substrate
    Direct { how: String },

    /// Expressible via L0 runtime checks
    RuntimeChecks { assertions: Vec<Assertion> },

    /// Expressible via L1 macro expansion
    MacroExpansion { macro_spec: MacroSpec },

    /// Requires L2 embedded DSL
    EmbeddedDSL { dsl_spec: DSLSpec },

    /// Requires L3 transpilation
    Transpile { source: SourceLanguage, target: RustModule },

    /// Requires L4 new substrate
    NewSubstrate { spec: SubstrateSpec, justification: String },
}
```

### 3.3 Integration with Existing Engines

| Engine | Substrate Concern | Integration Point |
|--------|-------------------|-------------------|
| `sign_problem_latch.rs` | Z₂ grading | `graded_modal.rs` |
| `fermionic.rs` | Supercommutative algebra | `dsl_scaffold.rs` |
| `grassmann.rs` | Grassmann numbers | `type_system.rs` (phantom grading) |
| `prompt/forge.rs` | Morphism evolution | `effect_system.rs` (tracked mutations) |
| `coend_sign.rs` | Coend computation | `type_system.rs` (higher kinds) |
| `prompt/code_presheaf.rs` | Code quality violations | `expressibility.rs` (structure → verdict for code domain) |

---

## 4. The Categorical Semantics

### 4.1 Every Language is a Topos

A programming language with:
- **Types** = objects in category **C**
- **Functions** = morphisms in **C**
- **Products** = categorical products (pairs, structs)
- **Coproducts** = categorical coproducts (enums, unions)
- **Exponentials** = internal hom (function types)

forms a **Cartesian Closed Category (CCC)**.

If it also has:
- **Subobject classifier** (Boolean or Heyting algebra of propositions)
- **Power objects** (set-valued functions)

it forms a **Topos** — a universe where logic and computation are unified.

### 4.2 The Curry-Howard-Lambek Correspondence

| Logic | Type Theory | Category Theory |
|-------|-------------|-----------------|
| Proposition P | Type P | Object P |
| Proof of P | Term of type P | Morphism 1 → P |
| P ∧ Q | (P, Q) | P × Q (product) |
| P ∨ Q | Either P Q | P + Q (coproduct) |
| P → Q | P -> Q | Q^P (exponential) |
| ∀x. P(x) | forall x. P x | Right adjoint |
| ∃x. P(x) | exists x. P x | Left adjoint |
| ⊥ (false) | Void / ! | Initial object 0 |
| ⊤ (true) | () / Unit | Terminal object 1 |

### 4.3 Designing New Substrates

To design a new computational substrate:

1. **Identify the category** where your mathematics lives
2. **Check for CCC structure** (products, coproducts, exponentials)
3. **Identify effects** as monads on this category
4. **Design syntax** that is the internal language of this topos
5. **Design type checking** as morphism composition validation
6. **Design evaluation** as a functor to a semantic domain

---

## 5. FSP-Specific Substrate Needs

### 5.1 Graded Types for Fermion Parity

```rust
/// Graded type with Z₂ annotation
pub struct Graded<const PARITY: Parity, T> {
    inner: T,
}

/// Composition respects grading
impl<const P1: Parity, const P2: Parity, T, U>
    Compose<Graded<P2, U>> for Graded<P1, T>
{
    type Output = Graded<{P1.compose(P2)}, (T, U)>;
}
```

**Problem:** Rust const generics cannot perform computation (`P1.compose(P2)` illegal).

**Solution:** Design DSL where grading is tracked:

```rust
pub trait GradedExpr {
    type Parity: ParityWitness;
    type Value;
}

// Composition at type level
impl<A: GradedExpr, B: GradedExpr> GradedExpr for Compose<A, B>
where
    A::Parity: ComposeWith<B::Parity>,
{
    type Parity = <A::Parity as ComposeWith<B::Parity>>::Output;
    type Value = (A::Value, B::Value);
}
```

### 5.2 Effect Tracking for Sign Accumulation

```rust
/// Effect system for sign tracking
pub enum SignEffect {
    Pure,                    // No sign contribution
    Flip,                    // Contributes (-1)
    Accumulate(SignState),   // Carries accumulated sign
}

/// Tracked computation
pub struct Signed<E: Into<SignEffect>, T> {
    effect: E,
    value: T,
}

/// Composition accumulates signs
impl<E1, E2, T, U> Compose<Signed<E2, U>> for Signed<E1, T>
where
    E1: Into<SignEffect>,
    E2: Into<SignEffect>,
{
    type Output = Signed<CombinedEffect<E1, E2>, (T, U)>;
}
```

### 5.3 Grassmann DSL

```rust
/// Grassmann algebra as embedded DSL
pub trait GrassmannSym {
    type Repr;

    fn generator(&self, index: usize) -> Self::Repr;          // θ_i
    fn wedge(&self, a: Self::Repr, b: Self::Repr) -> Self::Repr;  // θ_i ∧ θ_j = -θ_j ∧ θ_i
    fn scalar(&self, c: Complex64) -> Self::Repr;
    fn add(&self, a: Self::Repr, b: Self::Repr) -> Self::Repr;
}

// Evaluator: Computes actual Grassmann algebra
impl GrassmannSym for GrassmannEvaluator {
    type Repr = GrassmannElement;
    fn wedge(&self, a: Self::Repr, b: Self::Repr) -> Self::Repr {
        // Antisymmetric product with sign tracking
        a.wedge_with_sign(&b)
    }
}

// Sign extractor: Just extracts the sign contribution
impl GrassmannSym for SignExtractor {
    type Repr = SignContribution;
    fn wedge(&self, a: Self::Repr, b: Self::Repr) -> Self::Repr {
        // Only tracks whether result is negated
        a.compose_sign(&b)
    }
}
```

---

## 6. Implementation Roadmap

### Phase 0: Specification (Current)
- [x] Define substrate architecture concept
- [x] Create substrate-architect agent
- [x] Document categorical semantics
- [ ] Review with meta-9-fsp and meta-10-fsp
- [ ] Wire substrate decision framework into bounty pipeline (see [Roadmap §2.4](omega_engine_three_tier_roadmap.md))
- [ ] Cross-reference `alien_paradox.py` as L3 proof-of-concept (BOUNTY_006)

### Phase 1: Infrastructure
- [ ] Create `catkit/substrate/mod.rs`
- [ ] Implement `type_system.rs` (Kind, Type, Term)
- [ ] Implement `expressibility.rs` (verdict analysis)
- [ ] Add PyO3 bridge for Python access

### Phase 2: Graded Types
- [ ] Implement `graded_modal.rs`
- [ ] Integrate with `fermionic.rs`
- [ ] Wire into sign_problem_latch

### Phase 3: Effect System
- [ ] Implement `effect_system.rs`
- [ ] Track sign accumulation as effect
- [ ] Integrate with prompt/forge.rs

### Phase 4: DSL Scaffold
- [ ] Implement Free monad infrastructure
- [ ] Implement tagless final pattern
- [ ] Create Grassmann DSL prototype

### Phase 5: Transpilation (Future)
- [ ] Evaluate Lean 4 → Rust extraction
- [ ] Evaluate Agda → Rust extraction
- [ ] Design verified computation pipeline

---

## 7. Success Criteria

### 7.1 The Substrate Can Express FSP Mathematics

- [ ] Z₂ grading tracked at compile time
- [ ] Sign accumulation tracked via effect system
- [ ] Grassmann algebra operations type-safe
- [ ] Cohomology computations expressible

### 7.2 Auto-Poietic Loop Functional

- [ ] System can detect expressibility limits
- [ ] System can propose extensions
- [ ] Extensions can be validated for soundness
- [ ] Extensions can be applied (with rebuild)

### 7.3 No Semantic Regression

- [ ] Existing catkit code continues to work
- [ ] Existing PyO3 bridges unaffected
- [ ] Existing tests pass

---

## 8. References

### Internal
- `omega_core/src/catkit/` — Current category theory implementation
- `omega_core/src/engines/sign_problem_latch.rs` — FSP solver
- `.claude/agents/substrate-architect.md` — Agent definition
- `.claude/agents/meta-9-fsp.md` — Mathematical structure philosopher

### Sibling Architecture Documents
- [omega_engine.md](omega_engine.md) — Main Omega Engine specification
- [omega_engine_three_tier_roadmap.md](omega_engine_three_tier_roadmap.md) — Implementation tiers (Roadmap §2.4 references substrate L0-L4)
- [self_audit_specification.md](self_audit_specification.md) — Self-audit coherence metric
- [THE_CHALMERS_FLIP_PRINCIPLE.md](THE_CHALMERS_FLIP_PRINCIPLE.md) — Safety constraints for self-modification
- [INTEGRATION_AUDIT_2026-02-22.md](INTEGRATION_AUDIT_2026-02-22.md) — PyO3 wiring status

### External
- Barendregt, H. — *Lambda Calculi with Types* (Handbook of Logic in CS)
- Awodey, S. — *Category Theory* (Oxford Logic Guides)
- Wadler, P. — *Propositions as Types* (CACM 2015)
- Atkey, R. — *Syntax and Semantics of Quantitative Type Theory*
- Orchard, D. et al. — *Graded Modal Types for Fine-Grained Program Reasoning*

---

**Last Updated:** 2026-02-23
**Author:** substrate-architect agent
**Review Status:** Pending meta-10-fsp approval
