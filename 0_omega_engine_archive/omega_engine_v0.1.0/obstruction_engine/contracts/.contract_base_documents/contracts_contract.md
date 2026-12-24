ebr# Contracts Contract

## What a contract is in this system

A **contract** is a **declarative admissibility object**.

It is not execution.
It is not orchestration.
It is not policy search.
It is not analysis.
It is not a wrapper around behavior.

A contract exists to state, in typed form:

* what a unit **is**
* what it may **consume**
* what it may **produce**
* what it must **guarantee**
* what it is forbidden to do
* how it is rejected when those guarantees do not hold

In your system, a contract is the thing that prevents category collapse.

Without contracts, everything degrades into:

* functions pretending to be operators
* engines pretending to be operators
* adapters smuggling repair logic
* algebra docs smuggling runtime behavior
* registry metadata pretending to be ontology

So the definition should be hard:

> A contract is a non-executable, typed declaration of structural identity, boundary, guarantees, and admissibility for a system component.

---

## Purpose

A `Contract` defines the **minimum lawful shape** of any classified unit in the Omega system.

It is the common specification layer beneath:

* `operator_contract`
* `adapter_contract`
* `algebra_contract`
* `engine_contract`
* `meta_contract`
* `analysis_contract`

It is **not** itself one of those kinds.
It is the schema of schemas.
It defines what it means for a thing to have a valid contract at all.

---

## ContractSchema vs ContractInstance

A strict separation must exist at the specification layer:

```text
ContractSchema:
  defines required structure for a given SubjectKind

ContractInstance:
  binds a concrete component to that schema
```

> A ContractSchema defines admissibility rules for a class of components.
> A ContractInstance declares a specific component under that schema.

---

## Hard definition

A Contract must satisfy all of the following:

* declarative only
* typed
* non-executable
* explicit scope
* explicit subject kind
* explicit guarantees
* explicit prohibitions
* explicit failure/rejection modes
* no hidden state
* no operational behavior
* no runtime orchestration
* no search
* no heuristics
* no implicit conversion
* no category ambiguity

If any of those are missing, the contract is weak garbage.

---

## Canonical text (Rust Representation)

```rust
pub struct TypeRef(pub &'static str);

pub enum Totality { Total, Partial }

pub struct ImplementationRef {
    pub module: &'static str,
    pub type_name: &'static str,
}

pub struct WitnessRef {
    pub test: &'static str,
}

#[derive(Debug, Clone)]
pub struct ContractInstance {
    pub id: &'static str,
    pub name: &'static str,
    pub subject_kind: SubjectKind,
    pub version: &'static str,

    pub boundary: Boundary,
    pub totality: Totality,

    pub schema_ref: Option<&'static str>,
    pub implementation: ImplementationRef,

    pub guarantees: &'static [Guarantee],
    pub prohibitions: &'static [Prohibition],

    pub witnesses: &'static [WitnessRef],

    pub admissibility: Admissibility,
}
```

---

## Field meaning

### `subject_kind`

This is the first hard discriminator.

A contract must say **what kind of thing it governs**.

Not "unit."
Not "component."
Not "service."
Those are sludge words.

Use a strict kind:

* `BasisOperator`
* `Adapter`
* `AlgebraLaw`
* `Engine`
* `MetaRule`
* `AnalysisUnit`
* `BaseType`

No ambiguity.

---

### `scope`

This defines what the contract is allowed to talk about.

Valid scope includes:

* identity
* type boundaries
* guarantees
* admissibility
* rejection

Invalid scope includes:

* runtime traces
* execution loops
* search plans
* engine policies

The moment a contract contains runtime machinery, it stops being a contract and becomes an engine/config blob.

---

### `identity`

Every lawful component must have stable identity.

Absolute minimum:

* `id`
* `name`
* `subject_kind`
* `version`

No anonymous ontology.

---

### `typing`

A contract must define the type boundary of the thing it governs.

For some kinds:

* `BasisOperator` needs domain and codomain
* `Adapter` needs source and target signatures
* `AlgebraLaw` governs a carrier rather than a concrete codomain
* `BaseType` may have no codomain at all

So `codomain_required` cannot be globally hardcoded true.

That is why this must live at the contract meta-layer.

---

### `law_surface`

A contract must expose:

* what is guaranteed
* what is forbidden
* what witnesses those claims, where applicable

This is the part that turns a description into a contract.

Without guarantees and prohibitions, it is documentation fluff.

---

### `admissibility`

This is the real enforcement surface.

A contract is only valid if:

* its rules are explicit
* defaults are not doing hidden work
* layer mixing is forbidden
* hidden state is forbidden unless the governed kind explicitly permits it
* undeclared effects are forbidden

This is the anti-sludge block.

---


### `Layer Separation Invariant`

A ContractInstance MUST NOT reference types from a higher execution layer.

Ordering:
  `Algebra < Operator < Generator < Engine < Runtime`

Violation example:
An Operator contract referencing Engine policy → mechanically rejected.

### `Non-Executable Precisely Defined`

A contract contains no functions that transform state, select actions, or produce outputs dependent on runtime data.
Allowed: static data, descriptors, references.
Forbidden: `fn apply(...)`, `fn evaluate(...)`, `fn choose(...)`.

### `Negative Guarantees Consistency`

Enforce mechanical checks for overlapping guarantees and prohibitions.
Example invalid: `Guarantee::Pure` + `Prohibition::NoMutation`.
These overlap semantically → redundancy or contradiction. `if overlap(guarantees, prohibitions) { reject }`.

---

### `rejection`

Contracts must fail in typed form.

Not:

* "invalid"
* "bad config"
* "something went wrong"

That is garbage.

Use structural rejection modes.

---

## What a contract is not

These are not contracts:

### 1. A Rust trait with methods

A trait can encode behavior. A contract is declarative. Do not confuse interface dispatch with law declaration.

### 2. A runtime config object

Budgets, timeouts, trace retention, retry counts: not contract-core.

### 3. A test suite

Tests witness a contract. They are not the contract.

### 4. A registry row

Registry metadata catalogs a component. It does not define its essence.

### 5. A docstring

Narrative text is not enforceable.

---

## What is a contract in your system, in one sentence

> A Contract is a non-executable, typed declaration that fixes the identity, classification, boundary, totality, guarantees, prohibitions, and admissibility conditions of a component, and binds those claims to verifiable witnesses, without encoding runtime behavior or execution semantics. It enforces disjointness of semantic roles and prevents execution, policy, analysis, and representation layers from merging into a single untyped system.

---

## Most primitive Rust implementation

Do not start with traits.
Do not start with macros.
Do not start with generic runtime builders.
Do not start with derive-heavy schema theater.

The most primitive Rust implementation is a **plain data struct plus enums**.

That is the correct base because a contract is **data**, not behavior.

### Primitive Rust core

```rust
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SubjectKind {
    BaseType,
    BasisOperator,
    Adapter,
    AlgebraLaw,
    Engine,
    MetaRule,
    AnalysisUnit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Boundary {
    None,
    Domain { domain: &'static str },
    DomainCodomain { domain: &'static str, codomain: &'static str },
    SourceTarget { source: &'static str, target: &'static str },
    Carrier { carrier: &'static str },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Guarantee {
    Deterministic,
    Pure,
    ReadOnly,
    PhiNonIncreasing,
    Idempotent,
    BoundedComputation,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Prohibition {
    NoSearch,
    NoMutation,
    NoHiddenState,
    NoRuntimeExecution,
    NoOperatorSimulation,
    NoImplicitCoercion,
    NoPolicyInference,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Admissibility {
    pub explicit: bool,
    pub hidden_state_forbidden: bool,
    pub mixed_roles_forbidden: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RejectionMode {
    InvalidContract,
    MissingIdentity,
    MissingBoundary,
    MissingGuarantee,
    MissingProhibition,
    MixedClassification,
    HiddenEffect,
    NonExecutableSpecViolation,
    MissingImplementationRef,
}

// ─── Contract Meta-Layers ────────────────────────────────────

/// The structural shape a contract must follow based on its `SubjectKind`.
#[derive(Debug, Clone)]
pub struct ContractSchema {
    pub subject_kind: SubjectKind,
    pub required_fields: &'static [&'static str],
    pub allowed_boundary_modes: &'static [std::mem::Discriminant<Boundary>],
    pub required_guarantees: &'static [Guarantee],
    pub required_prohibitions: &'static [Prohibition],
}

/// The concrete instance of a contract bound to an implementation.
#[derive(Debug, Clone)]
pub struct TypeRef(pub &'static str);

pub enum Totality { Total, Partial }

pub struct ImplementationRef {
    pub module: &'static str,
    pub type_name: &'static str,
}

pub struct WitnessRef {
    pub test: &'static str,
}

#[derive(Debug, Clone)]
pub struct ContractInstance {
    pub id: &'static str,
    pub name: &'static str,
    pub subject_kind: SubjectKind,
    
    pub boundary: Boundary,
    
    // Optional or required depending on SubjectKind
    pub schema_ref: Option<&'static str>,
    
    // The actual rust module/path that implements this contract.
    pub implementation_ref: &'static str,

    pub guarantees: &'static [Guarantee],
    pub prohibitions: &'static [Prohibition],

    pub admissibility: Admissibility,
}
```

That is the primitive form. 
It cleanly separates the definition of the contract schema constraints from the instance describing the component.

---

### Why this is the most primitive correct form

Because it gives you exactly what a contract needs:

* identity
* governed kind
* structured boundary
* explicit representation binding (`implementation_ref`)
* strongly typed `Guarantee` and `Prohibition` limits
* admissibility structure
* typed rejection modes

And nothing else. No stringly-types.

---

### Minimal validation layer

Validation must exist in two dimensions:

1. **Schema Check**: Does the instance conform to its `SubjectKind`?
2. **Implementation Compliance**: Does the `implementation_ref` code actually pass tests proving the `ContractInstance` guarantees?

```rust
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractViolation {
    pub mode: RejectionMode,
    pub message: &'static str,
}

pub trait ValidatesContractInstance {
    fn validate_base(instance: &ContractInstance) -> Result<(), ContractViolation> {
        if instance.id.is_empty() || instance.name.is_empty() {
            return Err(ContractViolation { mode: RejectionMode::MissingIdentity, message: "identity missing" });
        }
        if instance.implementation_ref.is_empty() {
            return Err(ContractViolation { mode: RejectionMode::MissingImplementationRef, message: "unbound contract" });
        }
        if instance.guarantees.is_empty() || instance.prohibitions.is_empty() {
            return Err(ContractViolation { mode: RejectionMode::MissingGuarantee, message: "must declare limits" });
        }
        Ok(())
    }

    fn validate_subject_specific(instance: &ContractInstance, schema: &ContractSchema) -> Result<(), ContractViolation> {
        // Enforce boundary type conditionally, e.g.:
        if instance.subject_kind == SubjectKind::Adapter {
            if !matches!(instance.boundary, Boundary::SourceTarget{..}) {
                return Err(ContractViolation{ mode: RejectionMode::MissingBoundary, message: "Adapter needs source/target" });
            }
        }
        Ok(())
    }
}
```

This is still primitive and correct.

The validator executes.
The contract does not.

That separation matters.

---

### Recommended canonical contract text

Use this as the formal prose definition in your system docs:

> A Contract is a non-executable, typed declaration that fixes the identity, classification, boundary, totality, guarantees, prohibitions, and admissibility conditions of a component, and binds those claims to verifiable witnesses, without encoding runtime behavior or execution semantics. It enforces disjointness of semantic roles and prevents execution, policy, analysis, and representation layers from merging into a single untyped system.
