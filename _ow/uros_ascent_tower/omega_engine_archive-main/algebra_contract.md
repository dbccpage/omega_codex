# Algebra Contract

## Purpose

An **AlgebraLaw** defines the **formal composition laws, invariants, and normalization rules** governing operators, adapters, and engine-visible state transitions.

It is **not**:

* an Operator
* an Engine
* a MetaRule
* a Pipeline
* an Adapter
* an Analysis unit

It does **not execute**.
It does **not search**.
It does **not score candidates**.
It does **not hold runtime state**.

It specifies what combinations are valid and what properties must hold.

---

## Hard definition

An AlgebraLaw must satisfy all of the following:

* declarative only
* no execution semantics
* no hidden state
* no search
* no ranking
* no heuristics
* law truth must not depend on runtime polymorphic behavior
* no orchestration
* no runtime policy
* no IO boundary behavior
* explicit objects under law
* explicit composition domain
* explicit invariants
* explicit admissibility or normalization conditions

If any of those are violated, it is **not Algebra**.

---

## Canonical Contract Descriptor (Rust)

```rust
pub const MY_ALGEBRA_DESCRIPTOR: AlgebraLawDescriptor = AlgebraLawDescriptor {
    id: "ALG001",
    name: "OperatorCompositionLaw",
    
    carrier: Carrier {
        objects: &[ObjectKind::BasisOperator, ObjectKind::Adapter, ObjectKind::StateSignature],
        morphisms: &[MorphismKind::TypedMorphism],
        equality: EqualityNotion::Structural,
    },
    
    morphism_types: &[MorphismType {
        domain: Signature { name: "S_1" },
        codomain: Signature { name: "S_2" },
    }],

    composition_rule: CompositionRule::AdapterMediated,
    associativity: AssociativityMode::OrderedOnly,
    has_identity: true,
    closure: ClosureMode::Typed,
    
    normalization: NormalizationStatus::Exists {
        canonical_form: "compressed_operator_lineage",
        uniqueness: true,
    },
    
    phi_compatibility: PhiCompatibility::MonotoneBound { factor: 1.0 },
    
    boundary: BoundaryLaw {
        requires_adapter: true,
        implicit_coercion_forbidden: true,
    },
};
```

---

## Field meaning

### `id`

Stable law identifier. Nothing mystical.

### `kind`

Must be exactly:

```yaml
kind: AlgebraLaw
```

Anything executable is already misclassified.

### `scope`

Defines what objects the law governs.

Example:

* `BasisOperator`
* `Adapter`
* `StateSignature`

And what it explicitly excludes:

* `Engine`
* `Pipeline`
* runtime traces
* external systems

This matters because algebra over engine loops is how people smuggle execution into specification.

### `carrier`

Defines the thing the algebra is actually about.

```yaml
carrier:
  domain: typed_morphisms_over_declared_signatures
  equality: structural | semantic
  composition_symbol: "∘"
```

If you do not define the carrier, the law is fake.

### `identity_law`

Specifies whether an identity element exists over the declared carrier.

If you cannot state identity, stop pretending you have an algebra.

### `associativity_law`

Defines whether composition is associative, partially associative, or ordered only.

Do not assume associativity globally. Most messy systems lie here.

### `closure_law`

States when composition stays inside the carrier.

This is where you forbid illegal cross-boundary composition.

### `normalization_law`

Defines whether expressions or operator chains admit a canonical form.

Useful for:

* compression
* lineage simplification
* equivalence checking

But only if you can actually define it.

### `phi_law`

This is the only place where global Φ behavior belongs at the algebra layer.

Not runtime measurement. Not engine policy.
Only the law of what compositions are allowed to claim about Φ.

### `boundary_law`

This prevents representation drift.

If representation changes, adapter boundaries must be explicit. No silent coercion.

### `admissibility_law`

This is the hard gate for whether an object even participates in the algebra.

It should exclude:

* hidden state
* search
* runtime iteration
* undeclared domain/codomain

Anything else is garbage in the carrier.

### `failure_contract`

This is not runtime failure. This is law failure.

Examples:

* non-composable signatures
* violated boundary rule
* missing identity witness
* illegal Φ claim

---

## Hard admissibility rules

An `AlgebraLaw` is valid only if all are true:

1. The governed objects are explicitly named
2. The carrier is explicitly named
3. Composition semantics are explicit
4. Identity behavior is explicit
5. Associativity behavior is explicit
6. Closure conditions are explicit
7. Boundary conditions are explicit
8. Admissibility conditions are explicit
9. The law does not execute anything
10. The law does not depend on runtime state or search

If any are missing, reject it.

---

## Explicit non-algebra cases

These are **not Algebra**:

### 1. Anything that applies operators

If it runs transformations, it is execution. That is not algebra.

### 2. Anything that selects among alternatives

Selection is policy or engine behavior, not law.

### 3. Anything that measures empirical performance

That is analysis.

### 4. Anything that traces, logs, schedules, or budgets

That is OS/runtime machinery.

### 5. Anything that repairs invalid compositions on the fly

That is engine or adapter behavior, not algebra.

---

## Minimal system-specific law set

For your system, the algebra layer should probably define only a small number of laws.

### 1. Typed composition law

A composition is admissible only if:

```text
codomain(op₁) = domain(op₂)
```

or an explicit Adapter bridges them.

No silent conversion.

---

### 2. Identity law

For each admissible state signature `S`, there may exist an identity morphism:

```text
id_S : S → S
```

with:

```text
id_S ∘ f = f
f ∘ id_S = f
```

Only claim this where it is actually true.

---

### 3. Ordered associativity law

Composition should not be declared fully associative unless your state semantics support it.

Safer default:

```yaml
associativity_law:
  mode: ordered_only
```

That prevents fake algebra over side-sensitive transforms.

---

### 4. Boundary law

If a morphism changes representation but not intended meaning, an Adapter is mandatory.

That law should be absolute.

---

### 5. Φ monotonic admissibility law

You should not globally force all morphisms to be Φ-non-increasing. That is false for `Transform`.

Instead, define admissibility by operator class:

* `Lambda` may claim Φ non-increasing
* `Reducer` may claim structural reduction and idempotence
* `Transform` has unrestricted Φ unless otherwise witnessed

That belongs in algebra as typing and claim compatibility, not runtime evaluation.

---

## Minimal example

```yaml
algebra:
  id: ALG014
  name: TypedOperatorTowerLaw
  kind: AlgebraLaw

  scope:
    objects:
      - BasisOperator
      - Adapter
      - StateSignature
    exclusions:
      - Engine
      - Pipeline
      - RuntimeTrace
      - ExternalIO

  carrier:
    domain: typed_morphisms_over_declared_signatures
    equality: structural
    composition_symbol: "∘"

  identity_law:
    enabled: true
    witness: proofs::alg014::identity_law

  associativity_law:
    mode: ordered_only
    witness: proofs::alg014::ordered_associativity

  closure_law:
    mode: typed
    witness: proofs::alg014::typed_closure

  normalization_law:
    enabled: true
    canonical_form: compressed_operator_lineage
    witness: tests::alg014::normalization_suite

  phi_law:
    mode: constrained
    witness: proofs::alg014::phi_class_compatibility

  boundary_law:
    adapter_required_on_representation_change: true
    implicit_coercion_forbidden: true
    witness: proofs::alg014::boundary_discipline

  admissibility_law:
    requires_declared_domain_codomain: true
    forbids_hidden_state: true
    forbids_search: true
    forbids_runtime_iteration: true
    witness: proofs::alg014::carrier_admissibility

  failure_contract:
    modes:
      - LawNotSatisfied
      - SignatureMismatch
      - NonComposablePair
      - MissingIdentity
      - BoundaryViolation
      - PhiLawViolation
```

---

## Required restrictions for your system

These need to be hard-coded into the algebra layer or it will drift again.

### 1. Algebra cannot mention engine budgets
No time limits, memory limits, retry policies, traces, schedulers, or rollback counters.

### 2. Algebra cannot encode runtime roles like SEARCH or JUDGE
Those are execution/task semantics, not algebraic classes.

### 3. Algebra cannot become a registry dump
Identity metadata should stay thin here. Registry admission is separate.

### 4. Algebra cannot validate by empirical vibes
No "seems equivalent," no "usually associative," no heuristic scoring language.

### 5. Algebra must govern only declared morphisms and boundaries
Anything else is uncontrolled sludge.

### 6. Algebra MUST NOT depend on time or execution traces
Algebra MUST NOT depend on evaluation order over time, execution traces, or history-sensitive semantics. Otherwise, associativity claims become invalid silently.

### 7. YAML must not introduce new semantics
YAML is registry only (indexing, audit). The Rust descriptor is the absolute source of truth. YAML must not introduce new semantics not present in the Rust descriptor.

---

## Final compressed statement

> An `AlgebraLaw` in Omega Engine is a non-executable specification object that defines the legal composition, identity, closure, normalization, boundary, and Φ-compatibility rules over typed operators and adapters. It does not execute, search, judge, trace, schedule, or mutate state.

---

## Rust Enforcement Layer

### Kind Marker

All algebra law types must implement `AlgebraLawKind` from `contracts/base_contracts/kinds.rs`.

### Strict Contract (compile-time flags)

`StrictAlgebraContract` in `contracts/base_contracts/law.rs`:

* `DECLARATIVE_ONLY = true`
* `NO_EXECUTION = true`
* `NO_HIDDEN_STATE = true`
* `NO_RUNTIME_DEPENDENCY = true`

Blanket-implemented for all `AlgebraLawKind` types.

**What this enforces:** classification hooks — the type is tagged as algebra.
**What this does NOT enforce:** semantic absence of execution. That requires audit/tests/static rules.

### AlgebraLaw Trait (`contracts/algebra_contract.rs`)

Every `AlgebraLaw` type must implement:

```rust
pub trait AlgebraLaw: AlgebraLawKind + Sealed {
    const DESCRIPTOR: AlgebraLawDescriptor;

    fn descriptor(&self) -> &'static AlgebraLawDescriptor {
        &Self::DESCRIPTOR
    }

    fn failure_modes(&self) -> &'static [AlgebraFailureMode];
}
```

The `AlgebraLawDescriptor` requires ALL of the following (no partial descriptors):

| Field | Type | Mandatory |
|---|---|---|
| `id` | `&'static str` | ✓ |
| `name` | `&'static str` | ✓ |
| `carrier` | `Carrier` | ✓ |
| `morphism_types` | `&'static [MorphismType]` | ✓ |
| `composition_rule` | `CompositionRule` | ✓ |
| `associativity` | `AssociativityMode` | ✓ |
| `has_identity` | `bool` | ✓ |
| `closure` | `ClosureMode` | ✓ |
| `normalization` | `NormalizationStatus` | ✓ |
| `phi_compatibility` | `PhiCompatibility` | ✓ |
| `boundary` | `BoundaryLaw` | ✓ |

### Typed Φ Claims

`PhiCompatibility` is bounded per operator class:

| Variant | Operator class | Claim |
|---|---|---|
| `NonIncreasing` | Lambda | `Φ(output) ≤ Φ(input)` |
| `StrictlyReducing` | Reducer | `Φ` strictly decreases + idempotence |
| `Unconstrained` | Transform | No Φ claim at law level |
| `PreservedAcrossAdapter` | Adapter | Semantic Φ preserved across representation change |
| `NotApplicable` | — | Law does not govern Φ |

### Anti-smuggling clause

An `AlgebraLaw` implementation must NOT include helper methods that apply operators, traverse compositions at runtime, normalize by execution, inspect runtime traces, or resolve admissibility through search. The trait takes `&self` only and returns static descriptors.

### Shape Gate

```rust
require_algebra_law_shape::<T>()
```

Proves at compile-time: `T: AlgebraLawKind + Sealed + AlgebraLaw`.

### Schema Validation

`schema.rs` validates `AlgebraLaw` descriptors with negative checks:

* Must NOT carry a `LawBlock` (operator-layer laws — algebra uses `algebra_laws` instead)
* Must NOT declare `runtime_state_type`
* Must NOT declare `governed_layer` (the `Kind`-typed field — algebra uses `governed_algebra_layer` instead)

#### New Algebra-Specific Fields (ContractDescriptor)

| Field | Type | Purpose |
|---|---|---|
| `algebra_laws` | `Option<Vec<String>>` | String-based algebra law declarations (e.g., `"left_identity: pure(a).flat_map(f) == f(a)"`) — distinct from operator `LawBlock` |
| `governed_algebra_layer` | `Option<String>` | String label for the algebra tower layer (e.g., `"1_Scalars"`, `"4_CategoryTheory"`) — distinct from the `Kind`-typed `governed_layer` |

These fields exist because the algebra layer needs **law declarations as human-readable strings** (not enum variants like `PhiLawDecl`), and **layer labels as free-form strings** (not constrained to the `Kind` enum).

#### Algebra Validation Gate (`validate_algebra`)

```rust
fn validate_algebra(&self) -> Result<(), String> {
    // Must NOT use operator-layer LawBlock
    if self.laws.is_some() { return Err(...) }
    // Must NOT hold runtime state
    if self.runtime_state_type.is_some() { return Err(...) }
    // Must use governed_algebra_layer, NOT governed_layer
    if self.governed_layer.is_some() { return Err(...) }
    Ok(())
}
```

---

## YAML Registry Requirement

Every algebra contract descriptor in `contracts/algebra/` **must** have a corresponding entry in:

```
contracts/yaml/algebra.yaml
```

### Schema

Each entry follows the `operator_transforms.yaml` schema:

```yaml
algebra:
  - id: ALG_SCALAR_NNN
    kind: AlgebraLaw | BaseType
    name: ContractName
    domain: <type variable or null>
    codomain: <type variable or null>
    laws:
      law_name: true
    tests_required:
      - test_function_name
    execution_constraints:
      hidden_state_forbidden: true
      search_forbidden: true
      iteration_forbidden: true
      mutation_forbidden: true
```

### Rules

1. The `id` in YAML must exactly match the `id` field in the Rust `ContractDescriptor`.
2. The `laws` map must contain one key per law string in the Rust descriptor.
3. `tests_required` must list every `#[test]` function in the contract file.
4. `execution_constraints` must mirror the `ConstraintBlock` in the Rust descriptor.
5. A contract without a YAML entry is **not registered** and will fail audit.
