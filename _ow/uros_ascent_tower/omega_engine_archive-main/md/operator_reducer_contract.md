# Operator Reducer Contract (`ReducerOp`)

## Purpose
A `ReducerOp` is a pure unary endomorphism that removes declared structural redundancy or normalizes admitted state without increasing the declared reduction measure. 

It is designed to systematically eliminate internal noise without modifying dimensionality scope.

## Tower placement

A `ReducerOp` is same-carrier canonicalization inside internal repair. It may remove redundancy, project to canonical form, or collapse noise, but it may not add basis elements, vertices, dimensions, or carrier structure.

If obstruction survives every admissible reducer, exhaustion has been reached on the current carrier. The next lawful move is explicit Meta lift, not a stronger reducer with hidden carrier growth.

## Contract Definition

A `ReducerOp` strictly projects state to a canonical or deflated representative within the same carrier: `S -> S`.

A Reducer MUST declare a reduction measure `κ : S → R≥0`.
Required law: `κ(R(s)) ≤ κ(s)`. Strict reduction is not always required because already-reduced states may be fixed points.

If `R(s) = s`, then `s` is reduced with respect to this Reducer's declared `κ` and canonicality law.

```rust
pub trait ReducerOp<S: BaseType>: OperatorIdentity {
    fn apply(&self, input: &S) -> Result<S, ReducerFailure>;
    fn law(&self) -> &'static ReducerLaw;
}
```

### Constraints:

1. **Unary:** One input structure exactly.
2. **Endomorphic (`S -> S`):** Reducers never shift output typing. Reducers may remove redundancy inside `S`. Reducers may not change the carrier type, carrier rank, representation universe, or admissible execution geometry.
3. **Pure & Deterministic:** No random side-actions or states.
4. **Idempotent:** Single applications achieve optimal bounds directly. Repeating execution is mathematically identical to a single run natively. (`apply(apply(x)) == Ok(apply(x))`)
5. **Structure-Reducing:** Reducers must explicitly execute deflationary behavior mathematically scaling down the localized `S` dimension via defined geometric norms without altering structure complexity thresholds negatively.
6. **Fixed-Point Iteration:** A `ReducerOp` is a single application. Repeated application until stability is Engine orchestration, not reducer semantics.

> **Engine Isolation Limit:** If a ReducerOp performs search, iterative candidate space convergence loops, ranking, heuristics, or external IO calls, it is an Engine component mathematically smuggling state computations and strictly banned.

## Strict Typed Failure

Reducers may legitimately do nothing if structurally reduced natively, generating `Ok(...)`. Raw `None` failures are completely blocked in favor of `ReducerFailure`:

```rust
pub enum ReducerFailure {
    OutsideAdmissibleDomain,
    InvariantViolation { invariant: InvariantId },
    ReductionUndefined { reason: &'static str },
    NonFiniteInput,
}
```

## Validation

Unit tests witness idempotence and reduction claims. They do not replace the reducer contract.

Reducers may follow a lift only as normalization on the already-lifted carrier. They cannot stand in for the lift itself.
