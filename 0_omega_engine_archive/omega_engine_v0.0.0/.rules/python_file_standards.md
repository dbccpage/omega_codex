--- yaml
title: python_file_standards
file_name: python_file_standards.md
file_location: ~/anomalon/anomalon_kernel/.rules/
status: Crystallized
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
schema_version: "S=142"
uros_mapping:
  - section: "Header Geometry"
    uros: UROS-1
    role: "Physical Invariant Definition"
  - section: "Architecture & Layers"
    uros: UROS-9
    role: "Subobject Classifier / Logic Gate"
  - section: "Type Safety"
    uros: UROS-3
    role: "Bridge Formalism"
  - section: "Error Handling"
    uros: UROS-7
    role: "Evolution / Gödel Sensor"
---

# Python File Standards — Anomalon Kernel

> **Status:** Crystallized | **Invariance Level:** Tier 0 | **Schema:** S=142
>
> Defines every structural, stylistic, and architectural constraint for
> Python files in `anomalon_kernel/`. Each section is a diamond-hard invariant
> enforced by the Sovereign Inversion scan and pre-commit hooks.

```jsonl
{"header": "python_file_standards", "diamond_hardness": 10, "tier": "T0", "verification": "ruff + mypy + Sovereign Inversion scan", "schema_version": "S=142", "sections": 12}
```

---

## Table of Contents

| § | Section | Enforcement | Diamond Hardness |
|---|---------|-------------|------------------|
| 1 | Sovereign Header | ThermodynamicError | 10 |
| 2 | Architecture & Layers | Code Review | 10 |
| 3 | Type Safety & Annotations | mypy --strict | 10 |
| 4 | Immutability & Domain Integrity | Latch / Code Review | 10 |
| 5 | Dependency Injection | Code Review | 10 |
| 6 | Error Handling & Exception Discipline | ruff / Code Review | 10 |
| 7 | Logging & Observability | ruff ban on print() | 10 |
| 8 | Configuration & Secrets | Code Review | 10 |
| 9 | CQRS & Event-Driven Design | Code Review | 9 |
| 10 | Morphism Mandate | Code Review | 10 |
| 11 | IO Purge & Side-Effect Isolation | ruff / Code Review | 10 |
| 12 | Formatting & Linting | ruff format + ruff check | 10 |

---

## 1. Sovereign Header (RULE 002)

```jsonl
{"header": "sovereign_header", "diamond_hardness": 10, "tier": "T0", "enforcement": "ThermodynamicError", "rule_ref": "RULE 002"}
```

Every Python file must begin with a triple-quote YAML block as its **first
expression** — before all imports, before all code.

```python
"""
--- yaml
title: <unique_slug>
file_name: <actual_filename.py>
file_location: <~/anomalon/anomalon_kernel/path/to/dir/>
status: <Goo | Mature | Crystallized>
invariance_level: <Tier 0 - Tier 10>
logic_system: <Subobject Classifier (Ω) | Topos | etc.>
substrate: <Python | PyTorch | Git-Hook>
---
"""
```

**Field Reference:**

| Field | Type | Required | Constraint |
|-------|------|----------|------------|
| `title` | `str` | Yes | Unique `snake_case` slug matching the module name |
| `file_name` | `str` | Yes | Actual filename including `.py` extension |
| `file_location` | `str` | Yes | Absolute path from `~` |
| `status` | `enum` | Yes | `Goo` → `Mature` → `Crystallized` (promotion only) |
| `invariance_level` | `enum` | Yes | `Tier 0` through `Tier 10` (maps to UROS tier) |
| `logic_system` | `str` | Yes | Categorical logic governing the file |
| `substrate` | `str` | Yes | Runtime substrate |

**Status Lifecycle:**

```
Goo ──(tests added)──→ Mature ──(hardness ≥ 8)──→ Crystallized
                                                       │
                                          (regression) │
                                                       ▼
                                                  PROBATIONARY
```

- `Goo`: Prototype. No tests. Hardness 0-4.
- `Mature`: Tests exist. Hardness 5-7.
- `Crystallized`: Diamond-hard. Hardness 8-10. Full invariant coverage.

---

## 2. Architecture & Layers [ARCH]

```jsonl
{"header": "architecture_layers", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review + import linting", "pattern": "DDD + Clean Architecture"}
```

Every file inside `anomalon_kernel/` must belong to a defined layer.

| Layer | Directory | May Import From | Must Not Import From |
|-------|-----------|-----------------|----------------------|
| **Domain** | `domain/` | Nothing external (pure) | `infrastructure/`, `agents_mcp/` |
| **Application** | `application/` | `domain/` | `infrastructure/` (direct) |
| **Infrastructure** | `infrastructure/` | `domain/`, `application/` | — |
| **Engines** | `engines/` | `domain/` | `infrastructure/` (direct) |
| **Gates** | `gates/` | `domain/`, `invariant/` | `infrastructure/` |
| **Invariant** | `invariant/` | Nothing (self-contained) | Everything else |

**Constraints:**

- Logic in `domain/` **cannot** import from `infrastructure/`.
- Use the **Repository Pattern** for all IO.
- Cross-layer communication uses **Protocols** (interfaces), never concrete classes.

---

## 3. Type Safety & Annotations [TYPES]

```jsonl
{"header": "type_safety", "diamond_hardness": 10, "tier": "T0", "enforcement": "mypy --strict", "ban": ["Any", "untyped public methods"]}
```

**Hard Bans:**

- **No `Any`.** If a type is unknown, use `object` or `Generic[T]`.
- **No untyped public methods.** All public methods must have complete
  type hints and return type annotations.
- **No bare `dict` or `list` as parameter types.** Use `dict[str, X]` or
  `list[X]` with concrete type parameters.

**Mandates:**

- Use `typing.Final` for class-level constants.
- Use `TypeAlias` to give primitive types domain meaning:

```python
# Bad
def calculate(value: float) -> float: ...

# Good
Mass: TypeAlias = float
Force: TypeAlias = float
def calculate(m: Mass) -> Force: ...
```

- Use `Protocol` for dependency boundaries, not abstract base classes.
- Prefer `TypeVar` with bounds over unconstrained generics.

---

## 4. Immutability & Domain Integrity [IMMUTABILITY]

```jsonl
{"header": "immutability", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review + frozen=True check", "pattern": "Transformation over Mutation"}
```

**The Immutable Default:**

- All Domain Entities and Value Objects must be immutable.
- Use `@dataclass(frozen=True)` or Pydantic `BaseModel` with `model_config = ConfigDict(frozen=True)`.

**Transformation over Mutation:**

```python
# Bad — mutates state
candidate.status = "mature"

# Good — produces new instance
new_candidate = candidate.with_status("mature")
```

**Side-Effect Isolation:**

- Functions in the `domain/` layer must be **pure**.
- Any function that performs IO or changes global state must live in
  `application/` or `infrastructure/`.

---

## 5. Dependency Injection [DI-INJECTION]

```jsonl
{"header": "dependency_injection", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review", "ban": ["Singleton pattern", "Service Locators", "global state"]}
```

**Constructor Injection Only:**

```python
# Bad — Service Locator
class WatchdogEngine:
    def __init__(self) -> None:
        self._logger = GlobalLogger.get_instance()

# Good — Constructor Injection
class WatchdogEngine:
    def __init__(self, logger: ILogger, config: UsageDensityConfig) -> None:
        self._logger = logger
        self._config = config
```

**Rules:**

- **No Singletons.** Use a Composition Root (`main.py` or a `Container` class).
- **No Service Locators** or global variables to access services.
- Dependencies must be passed via `__init__`.
- Use `Protocol` types for injected dependencies, not concrete classes.

**Testability Constraint:** Classes must be instantiable in a test environment
by passing mock/stub dependencies manually.

---

## 6. Error Handling & Exception Discipline [ERROR-REVEAL] [SCOPE-DEFENSE]

```jsonl
{"header": "error_handling", "diamond_hardness": 10, "tier": "T0", "enforcement": "ruff + Code Review", "ban": ["bare except", "silent swallow", "Exception without type"]}
```

### 6.1 No Bare Excepts

Catching `Exception` without a specific type is forbidden unless it is the
**final Global Catch** at the entry point of a thread or task.

```python
# Bad
try:
    risky_operation()
except Exception:
    pass

# Good
try:
    risky_operation()
except ValidationError as exc:
    logger.error("validation_failed", error=str(exc), exc_info=True)
    return Err(f"Validation failed: {exc}")
```

### 6.2 The Aletheia Rule

Exceptions must **never** be swallowed silently. If an error is caught and
not re-raised, it must be logged with full context (`exc_info=True`).

### 6.3 The Initialization Law

Any variable intended for use after or outside a `try/except/finally` block
must be initialized with a safe default **before** the `try` block begins.

```python
# Bad
try:
    result = compute()
except ComputeError:
    logger.error("compute_failed", exc_info=True)
# result may be unbound here

# Good
result: Result[int, str] = Err("not computed")
try:
    result = Ok(compute())
except ComputeError as exc:
    logger.error("compute_failed", exc_info=True)
    result = Err(str(exc))
```

### 6.4 Atomic Try Blocks

Keep `try` blocks as small as possible. Do not wrap entire functions in a
single `try` block. Isolate only the volatile IO or risky logic.

### 6.5 Result Monad Preference

For domain/application logic, prefer `Ok[T]` / `Err[E]` over exceptions:

```python
from anomalon_kernel.domain.result import Ok, Err, Result

def lift_candidate(candidate: AbstractionCandidate) -> Result[EvolutionOutcome, str]:
    if candidate.current_status != "mature":
        return Err(f"Cannot lift: status is {candidate.current_status}")
    return Ok(EvolutionOutcome(candidate=candidate, lifted=True))
```

---

## 7. Logging & Observability [LOGGING]

```jsonl
{"header": "logging_observability", "diamond_hardness": 10, "tier": "T0", "enforcement": "ruff ban on print()", "ban": ["print()", "standard logging", "f-string log messages"]}
```

### 7.1 The Structlog Mandate

Standard `logging` and `print()` are **strictly forbidden**. All output
must flow through a `structlog` logger injected via `ILogger` protocol.

### 7.2 Event-Centric Pattern

Every log call must begin with a clear, `snake_case` event name as the
first argument, followed exclusively by keyword arguments:

```python
# Bad
logger.info(f"Started workflow {instance_id}")

# Good
logger.info("workflow_instance_started", instance_id=instance_id, schema=schema)
```

### 7.3 The Seq Visibility Rule

Logs must be written with Seq filtering in mind:

- Always include relevant IDs (`user_id`, `request_id`, `instance_id`)
  as **separate keys**, never embedded in the event string.
- Use `logger.error` only for actual exceptions. Include `exc_info=True`
  to ensure Seq captures the full stack trace.

### 7.4 Level Discipline

| Level | Use For |
|-------|---------|
| `debug` | High-volume technical chatter (raw SQL, internal state) |
| `info` | Significant lifecycle events (started, completed, promoted) |
| `warning` | Handled errors or suspicious states |
| `error` | Unhandled failures requiring human intervention |

### 7.5 No Logger Instantiation in Domain

Do not instantiate loggers inside domain logic. Inject an `ILogger` protocol
into the constructor to maintain the architecture boundary.

---

## 8. Configuration & Secrets [CONFIG]

```jsonl
{"header": "configuration", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review", "ban": ["hardcoded credentials", "os.getenv() in business logic", "f-string URIs"]}
```

**The ENV Mandate:**

- All configuration must be sourced from environment variables or `.env`.
- **No `os.getenv()`** inside business logic or deep infrastructure classes.
- Create a dedicated `Settings` or `ConfigService` (Pydantic-Settings)
  at the entry point.
- Inject configuration via Dependency Injection.

**The URI Mandate:**

- **No manual f-strings** for database URIs. Use `sqlalchemy.engine.URL.create`.
- URI construction must reside inside `infrastructure/` only.

---

## 9. CQRS & Event-Driven Design [CQRS] [EDD]

```jsonl
{"header": "cqrs_edd", "diamond_hardness": 9, "tier": "T0", "enforcement": "Code Review", "pattern": "CQRS + Outbox + DomainEvents"}
```

### 9.1 Split Reads and Writes

Separate the logic for updating state (Commands) from the logic for
retrieving data (Queries).

### 9.2 Event-First Communication

Cross-council communication must happen via `DomainEvent` objects.

### 9.3 The Outbox Pattern

Any database write that triggers an external event must use a transactional
outbox to ensure consistency.

### 9.4 Schema-Strict Events

All events must have a strictly typed schema (Pydantic). No generic `dict`
payloads. Every event must include:

```python
@dataclass(frozen=True)
class WorkflowStartedEvent:
    correlation_id: UUID
    timestamp: datetime
    workflow_id: str
    # ... domain-specific fields
```

---

## 10. Morphism Mandate [META]

```jsonl
{"header": "morphism_mandate", "diamond_hardness": 10, "tier": "T0", "enforcement": "Code Review", "law": "All high-order functions must implement dimap and compose"}
```

### 10.1 The dimap/compose Pattern

All high-order functions must implement `dimap` and `compose` patterns.

```python
# Every profunctor-aware class must support:
def dimap(self, f: Callable[[A], B], g: Callable[[C], D]) -> "Self": ...
def compose(self, other: "Self") -> "Self": ...
```

### 10.2 Symbolic-First Logic

Code should be written as **Terms** (`Var`, `Lam`, `App`) first, then
compiled to **Values**. This ensures Aletheia (Truth) is inspectable
before it is executed.

```python
# Bad — directly executing without inspection
result = compute_truth(data)

# Good — build term, inspect, then evaluate
term = TruthTerm(data)  # inspectable symbolic form
assert term.is_well_formed()
result = term.evaluate()  # compile to value
```

---

## 11. IO Purge & Side-Effect Isolation [IO-PURGE]

```jsonl
{"header": "io_purge", "diamond_hardness": 10, "tier": "T0", "enforcement": "ruff ban + Code Review", "ban": ["print()", "sys.stdout.write()", "open() in domain"]}
```

**Hard Ban on `print()`:** The `print()` function is strictly forbidden in
all non-test files.

**The Presenter Pattern:** If the application is a CLI tool, output must
be handled by a `Presenter` or `View` service in the `ui/` layer.

**The Logger Mandate:** All technical telemetry must use the injected `ILogger`.

**Domain Purity:** No IO operations (`open()`, `Path.read_text()`, network
calls) in the `domain/` layer. All IO lives in `infrastructure/` and is
accessed through Repository protocols.

---

## 12. Formatting & Linting [INTEGRITY]

```jsonl
{"header": "formatting_linting", "diamond_hardness": 10, "tier": "T0", "enforcement": "pre-commit hook", "tools": ["ruff format", "ruff check", "mypy --strict"]}
```

### 12.1 The Zero-Error Mandate

- Before saving any file, run all active linters and type-checkers.
- **Zero-Warning Tolerance:** No file shall be saved with unresolved errors.
- If a modification introduces a new error, fixing it is the **highest priority**.

### 12.2 Tool Chain

| Tool | Purpose | Config |
|------|---------|--------|
| `ruff format` | Auto-formatting (Black-compatible) | `pyproject.toml` |
| `ruff check` | Linting (flake8 + isort + pyupgrade) | `pyproject.toml` |
| `mypy --strict` | Type checking | `pyproject.toml` |
| `pytest --cov` | Test coverage | `pyproject.toml` |

### 12.3 Import Order

1. Standard library
2. Third-party packages
3. `anomalon_kernel` internal (absolute imports only)

Enforced by `ruff` with `isort` rules.

---

## Appendix: Quick Reference Card

```jsonl
{"header": "quick_reference", "diamond_hardness": 10, "tier": "T0", "bans": ["Any", "print()", "bare except", "Singleton", "os.getenv() in logic", "f-string URIs", "mutable domain objects", "untyped public methods"]}
```

| What | Rule | Section |
|------|------|---------|
| Every `.py` starts with YAML header | RULE 002 | §1 |
| No `Any` type | [TYPES] | §3 |
| `frozen=True` on all domain objects | [IMMUTABILITY] | §4 |
| Constructor injection only | [DI-INJECTION] | §5 |
| No bare `except` | [ERROR-REVEAL] | §6 |
| No `print()` | [IO-PURGE] | §7, §11 |
| Structlog only | [LOGGING] | §7 |
| No hardcoded config | [CONFIG] | §8 |
| Events must be Pydantic/dataclass | [EDD] | §9 |
| `dimap` + `compose` on high-order fns | [META] | §10 |
| Zero linter errors before save | [INTEGRITY] | §12 |

---

> **End of Python File Standards**
>
> All sections are Tier 0 invariants. Violations trigger `ThermodynamicError`
> or block the pre-commit hook. No exceptions.
>
> _Anomalon Kernel — S=142_
