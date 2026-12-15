---
name: python-architect
description: Design Python applications using Clean Architecture, DDD, and Event-Driven patterns. Use when architecting new modules, designing domain models, or choosing architectural patterns.
---

# Python Architecture Patterns

Decision framework for choosing and implementing architectural patterns in Python.

## When to Activate

| Pattern | Use When | Skip When |
|---------|----------|-----------|
| **Clean Architecture** | Complex domain logic, need testability, multiple entry points (API + CLI + workers) | Simple CRUD, scripts, prototypes |
| **DDD** | Complex business rules, ubiquitous language matters, multiple bounded contexts | Anemic domain, data-centric apps |
| **Event-Driven** | Audit trails needed, eventual consistency OK, decoupled services | Strong consistency required, simple sync flows |

## Anomalon Project Patterns

Reference implementation: `mcp_servers/agents_mcp/workflow/`

### Layer Structure
```
module/
├── domain/           # Entities, Value Objects, Domain Events (NO external deps)
│   ├── aggregates.py # Root entities with invariants
│   ├── events.py     # Immutable domain events
│   └── value_objects.py
├── commands/         # Command definitions and handlers
├── infrastructure/   # PostgreSQL repos, external services
└── handlers/         # MCP/API handlers (entry points)
```

### Key Decisions

**1. Aggregate Design**
- One transaction = one aggregate
- Reference other aggregates by ID, not object
- Keep aggregates small (prefer more, smaller aggregates)

**2. Value Objects**
- Immutable (`@dataclass(frozen=True)`)
- Equality by value, not identity
- Use for: Money, DateRange, Email, Address

**3. Domain Events**
- Past tense naming: `OrderPlaced`, `UserCreated`
- Immutable, include timestamp and aggregate ID
- Use for audit trails, not for control flow in simple cases

**4. Repository Pattern**
```python
# Domain defines interface (Protocol)
class WorkflowRepository(Protocol):
    async def get_by_id(self, id: UUID) -> Optional[WorkflowInstance]: ...
    async def save(self, instance: WorkflowInstance) -> None: ...

# Infrastructure implements
class PostgresWorkflowRepository:
    # PostgreSQL-specific implementation
```

**5. Protocol Parameter Alignment**

When defining a `Protocol`, parameter names MUST match the canonical implementation.
Python's structural typing does not enforce parameter names for positional arguments, but:
- Keyword-argument callers will get `TypeError` at runtime
- IDE autocompletion will suggest wrong names
- `**kwargs` forwarding will silently drop mismatched keys

**Practice:** Copy the parameter signature from the canonical implementation
when defining the Protocol, then verify with `isinstance()` at the composition root.

Source: Sprint 143 Diamond Press (PipelineInvokerProtocol.invoke_phase param drift)

**6. Result Types (ROP)**
```python
from mcp_servers.agents_mcp.result import Ok, Err, Result

def create_user(email: str) -> Result[User, ValidationError]:
    if not valid_email(email):
        return Err(ValidationError("Invalid email"))
    return Ok(User(email=email))
```

## Anti-Patterns to Avoid

| Anti-Pattern | Problem | Fix |
|--------------|---------|-----|
| Anemic domain | Logic in services, not entities | Move behavior to entities |
| God aggregate | One aggregate does everything | Split by invariant boundaries |
| Event soup | Events for everything | Events only for audit/async needs |
| Premature abstraction | Interfaces with one implementation | Add interface when second impl needed |

## Quick Reference

**Entity vs Value Object:**
- Entity: Has identity (User, Order) - compare by ID
- Value Object: No identity (Money, Address) - compare by attributes

**Command vs Event:**
- Command: Request to do something (imperative: `CreateOrder`)
- Event: Something that happened (past tense: `OrderCreated`)

**When to add Domain Events:**
- Need audit trail? → Yes
- Need to notify other bounded contexts? → Yes
- Simple CRUD with no downstream effects? → No, skip events

## Related Skills

| Skill | Relationship |
|-------|--------------|
| fastapi | API layer implementation |
| sqlalchemy-orm | ORM and repository patterns |
| pydantic-models | Domain model serialization |
| async-patterns | Async infrastructure patterns |

**Family:** code-generation (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED

Summary:
- Architectural decisions require explicit user approval before implementation (APPROVAL_REQUIRED)
