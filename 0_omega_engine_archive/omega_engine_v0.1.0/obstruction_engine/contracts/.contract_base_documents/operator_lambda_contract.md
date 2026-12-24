# Operator Lambda Contract (`LambdaOp`)

## Definition

> A `LambdaOp` is a deterministic, stateless, unary internal-descent morphism over admitted `BaseType` states. It maps `S → T` without carrier enlargement, preserves declared invariants, and satisfies declared Φ non-increase over its admitted domain. It performs no search, candidate exploration, ranking, orchestration, hidden lift, or repair.

## Purpose

A Lambda is the canonical **internal-descent** operator in the autopoietic loop. It acts before exhaustion and before any carrier extension. Its role is certified, structure-preserving computation — not arbitrary pure mapping.

## Tower Placement

A Lambda lives at the **computation layer**, below Engines (which may search) and below Meta (which may lift). Therefore a Lambda:

- Must not enlarge the carrier
- Must not silently reinterpret the carrier to make an operation executable
- Must return typed failure rather than hide a lift
- Must not change carrier rank, carrier universe, or admissible execution geometry

If a requested step requires carrier growth, the lawful next unit is `L_h` at Meta, not a Lambda. If `S → T` requires a change of carrier family, that is a MetaLift, not a Lambda.

## Contract Shape

```rust
pub trait LambdaOp<S: BaseType, T: BaseType>: OperatorIdentity {
    fn apply(&self, input: &S) -> Result<T, LambdaFailure>;

    fn law(&self) -> &'static LambdaLaw;
}
```

## Constraints

### 1. Pure

No hidden internal state, no memory manipulation, no side effects.

### 2. Deterministic

Produces identical outputs given identical inputs. No randomness, no time-dependence.

### 3. Unary

Receives exactly one parameter.

### 4. Carrier Preservation

Lambda may change representation type (`S → T`), but `T` must be on the **same admitted carrier family** or a declared invariant-preserving typed bridge.

```text
Lambda may change representation type, but not carrier rank,
carrier universe, or admissible execution geometry.
```

If the target type requires a different carrier family, that is an Adapter or MetaLift, not a Lambda.

### 5. Declared Invariant Preservation

Lambda must **declare** which invariants it preserves and may only alter fields outside that invariant set.

```rust
pub struct LambdaLaw {
    pub preserved_invariants: &'static [InvariantId],
    pub phi_law: PhiLaw,
}
```

This replaces the weaker "does not mutate core semantic structural properties" — preservation is not implicit, it is declared and testable.

### 6. Φ Non-Increase (Certified)

For every admitted input `s`:

```text
Φ(apply(s)) ≤ Φ(s) + ε
```

where:

```text
ε = abs_tol + rel_tol * max(1, |Φ(s)|)
```

Certification must identify the functional used:

```rust
pub struct LambdaWitness {
    pub phi_functional_id: FunctionalId,
    pub before: f64,
    pub after: f64,
    pub tolerance: Tolerance,
}
```

The Φ law is not a hope — it is a testable claim attached to every Lambda.

### 7. Totality Over Admitted Domain

Lambda is **total** over its admitted domain. `Ok(output)` is required for all admitted inputs. Failure means the input was outside the domain or the transformation was undefined by declared law — never that the Lambda "couldn't handle it."

### 8. No Search Traversal

**Forbidden:**
- Traversal over candidate spaces
- Adaptive search traversal
- Convergence-driven exploration
- Iterative refinement loops
- Ranking or scoring of alternatives
- Runtime orchestration

**Allowed:**
- Finite deterministic traversal over input structure (e.g., walking a graph once)
- Fixed-iteration algebraic computation

> **Engine Isolation Limit:** If a purported Lambda performs search, iterative convergence, candidate exploration, ranking, adaptive traversal, or runtime orchestration, it is not a Lambda and must be classified as Engine.

## Error States

Lambda failure is typed and structured. No string-only opaque failure.

```rust
pub enum LambdaFailure {
    /// Input falls outside the Lambda's admitted domain.
    OutsideAdmissibleDomain,
    /// A declared invariant was violated during transformation.
    InvariantViolation {
        invariant: InvariantId,
    },
    /// The transformation is undefined for this input by declared law.
    UndefinedTransformation {
        reason: &'static str,
    },
    /// Input contains non-finite values (NaN, Inf).
    NonFiniteInput,
}
```

`None` outputs are explicitly stripped from the operator schema. Every failure has a typed reason.

## Composability

Lambdas compose only when the codomain of one matches the admitted domain of the next, or when an explicit Adapter bridges representation boundaries.

Composition is **typed, not assumed**:

```text
f: S → T,  g: T → U  ⟹  g ∘ f: S → U  (lawful)
f: S → T,  g: U → V  ⟹  requires Adapter T → U  (explicit bridge)
f: S → T,  g: T → U  but carrier(U) ≠ carrier(S)  ⟹  requires MetaLift  (not Lambda)
```

Silent carrier substitution is coercion, not composition.

## Testing & Certification

Unit tests witness:
- **Determinism:** same input → same output
- **Totality:** all admitted inputs produce `Ok`
- **Φ law:** `Φ(output) ≤ Φ(input) + ε` for witnessed inputs
- **Invariant preservation:** declared invariants hold on output
- **Domain boundary:** inputs outside admitted domain produce typed failure

Tests do not define the contract — they certify compliance with declared laws.
