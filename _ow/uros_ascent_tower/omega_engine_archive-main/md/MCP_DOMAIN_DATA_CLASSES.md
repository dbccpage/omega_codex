--- yaml
title: mcp_domain_data_classes
file_name: MCP_DOMAIN_DATA_CLASSES.md
file_location: ~/anomalon/anomalon_kernel/application/agents/workflow/MCP_DOMAIN_DATA_CLASSES.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Data Structure Selection: MCP Workflow Domain Layer

## Requirements Analysis

### Operations Needed

| Operation | Frequency | Latency Requirement |
|-----------|-----------|---------------------|
| Lookup UOW by ID | High | O(1) |
| Lookup Eval by agent+phase | Medium | O(1) |
| State transition validation | High | O(1) |
| Event collection/clear | High | O(n) amortized |
| Check all work complete | Medium | O(n) |
| Check eval completeness | Medium | O(n) |
| Iterate spawned agents | Medium | O(n) |
| Serialize to JSON | Low | O(n) |

### Constraints

| Constraint | Value | Priority |
|------------|-------|----------|
| Memory | Low (few hundred items max) | Nice-to-have |
| Immutability | Required for events, commands | Critical |
| Worst-case vs amortized | Amortized OK | Important |
| Persistence | JSONB serialization | Critical |
| Concurrency | Single-writer per instance | Important |
| Cache efficiency | Not critical | Nice-to-have |

### Data Characteristics

- **Size:** ~10-50 UOWs, ~10-100 spawned agents, ~20-200 eval submissions per workflow
- **Key type:** UUID (for lookups), str (for objective_key)
- **Key distribution:** Uniform (UUIDs), unique (objective_key)
- **Update pattern:** Insert-heavy during creation, then read-heavy

---

## Current Data Structures Analysis

### 1. Value Objects (Correct Pattern)

| Class | Current Implementation | Assessment |
|-------|----------------------|------------|
| `WorkflowState` | `str, Enum` | **CORRECT** - Proper finite state enum |
| `CommandStatus` | `str, Enum` | **CORRECT** - Proper status enum |
| `EvalPhase` | `str, Enum` | **CORRECT** - Binary enum |
| `SprintNumber` | `frozen dataclass` | **CORRECT** - Immutable value object |
| `WorkItem` | `frozen dataclass` | **CORRECT** - Immutable value object |
| `AgentMatch` | `frozen dataclass` | **CORRECT** - Immutable result object |
| `IdempotencyKey` | `frozen dataclass` | **CORRECT** - Immutable key |

### 2. Problematic Structures

#### CapabilitySet & ToolSet - **DEPRECATED PATTERN**

**Current:**
```python
@dataclass(frozen=True)
class CapabilitySet:
    bitmap: int  # Uses integer bitmap

    def has(self, bit_position: int) -> bool:
        return bool(self.bitmap & (1 << bit_position))
```

**Problem:**
- Bitmaps require position-to-capability mapping table
- Infrastructure layer expects `List[str]` (per `postgres.py:598-610`)
- Domain-infrastructure type mismatch

**Recommendation:** Migrate to `frozenset[str]`

---

#### UnitOfWork - **ANTI-PATTERN: MUTABLE ENTITY**

**Current:**
```python
@dataclass
class UnitOfWork:  # NOT frozen!
    uow_id: UUID
    status: str = "pending"  # Mutable!
    assigned_agent_id: Optional[UUID] = None  # Mutable!
```

**Problems:**
1. Can bypass state machine: `uow.status = "completed"`
2. Violates aggregate boundary - child entities should be immutable
3. Status strings are not type-safe

**Recommendation:** Freeze + return new instances

---

#### EvalSubmission - **ANTI-PATTERN: MUTABLE ENTITY**

**Current:**
```python
@dataclass
class EvalSubmission:  # NOT frozen!
    is_valid: Optional[bool] = None  # Mutable
    written_at: Optional[datetime] = None  # Mutable
```

**Problems:**
1. Validation state can be mutated externally
2. No enforcement of transition rules

**Recommendation:** Freeze + return new instances

---

#### WorkflowInstance Collections - **SUBOPTIMAL LOOKUP**

**Current:**
```python
units_of_work: List[UnitOfWork] = field(default_factory=list)
spawned_agents: List[UUID] = field(default_factory=list)
eval_submissions: List[EvalSubmission] = field(default_factory=list)
```

**Problem:** `_get_uow(uow_id)` is O(n) linear scan:
```python
def _get_uow(self, uow_id: UUID) -> UnitOfWork:
    for uow in self.units_of_work:
        if uow.uow_id == uow_id:
            return uow
    raise WorkflowInvariantViolation(f"UOW not found: {uow_id}")
```

**Impact:** With 50 UOWs, every lookup scans all items.

**Recommendation:** Use `Dict[UUID, UnitOfWork]` or keep list + build index on access

---

#### Commands - **TYPE IGNORE SMELL**

**Current:**
```python
@dataclass(frozen=True)
class Command(ABC):
    instance_id: UUID = field(default=None)  # type: ignore
```

**Problem:**
- Violates type safety
- Requires callers to always provide instance_id
- `None` is an invalid UUID

**Recommendation:** Use `field(default_factory=uuid4)` or make required (no default)

---

#### Events - **SAME TYPE IGNORE PATTERN**

**Current:**
```python
@dataclass(frozen=True)
class WorkflowCreated(DomainEvent):
    instance_id: UUID = field(default=None)  # type: ignore
```

**Same problem as commands.**

---

## Recommended Changes

### Change 1: Migrate CapabilitySet/ToolSet to frozenset

```python
@dataclass(frozen=True)
class CapabilitySet:
    """Immutable set of agent capabilities."""
    capabilities: frozenset[str] = field(default_factory=frozenset)

    def has(self, capability: str) -> bool:
        return capability in self.capabilities

    def has_all(self, required: "CapabilitySet") -> bool:
        return required.capabilities.issubset(self.capabilities)

    def match_score(self, required: "CapabilitySet") -> float:
        if not required.capabilities:
            return 1.0
        matched = len(self.capabilities & required.capabilities)
        return matched / len(required.capabilities)

    def __or__(self, other: "CapabilitySet") -> "CapabilitySet":
        return CapabilitySet(self.capabilities | other.capabilities)

    def __and__(self, other: "CapabilitySet") -> "CapabilitySet":
        return CapabilitySet(self.capabilities & other.capabilities)

    @classmethod
    def from_list(cls, capabilities: list[str]) -> "CapabilitySet":
        return cls(frozenset(capabilities))

    @classmethod
    def empty(cls) -> "CapabilitySet":
        return cls(frozenset())

    def to_list(self) -> list[str]:
        """For JSON serialization."""
        return sorted(self.capabilities)


@dataclass(frozen=True)
class ToolSet:
    """Immutable set of agent tools."""
    tools: frozenset[str] = field(default_factory=frozenset)

    def has(self, tool: str) -> bool:
        return tool in self.tools

    def has_all(self, required: "ToolSet") -> bool:
        return required.tools.issubset(self.tools)

    def match_score(self, required: "ToolSet") -> float:
        if not required.tools:
            return 1.0
        matched = len(self.tools & required.tools)
        return matched / len(required.tools)

    @classmethod
    def empty(cls) -> "ToolSet":
        return cls(frozenset())

    def to_list(self) -> list[str]:
        return sorted(self.tools)
```

**Complexity:**
| Operation | List | frozenset |
|-----------|------|-----------|
| `has()` | O(n) | O(1) |
| `has_all()` | O(n*m) | O(m) |
| `match_score()` | O(n) | O(min(n,m)) |
| Memory | Lower | ~2x |

**Verdict:** frozenset is correct for membership operations.

---

### Change 2: Freeze UnitOfWork with State Transitions

```python
class UOWStatus(str, Enum):
    """Unit of Work status states."""
    PENDING = "pending"
    ASSIGNED = "assigned"
    IN_PROGRESS = "in_progress"
    COMPLETED = "completed"
    FAILED = "failed"


@dataclass(frozen=True)
class UnitOfWork:
    """Immutable entity representing a unit of work."""

    uow_id: UUID
    objective_key: str
    objective_description: str
    work_items: tuple[WorkItem, ...]  # tuple for immutability

    assigned_agent_id: Optional[UUID] = None
    assigned_agent_role: Optional[str] = None
    status: UOWStatus = UOWStatus.PENDING
    started_at: Optional[datetime] = None
    completed_at: Optional[datetime] = None
    activation_eval_id: Optional[UUID] = None
    deactivation_eval_id: Optional[UUID] = None

    @property
    def items_completed(self) -> int:
        return len(self.work_items) if self.status == UOWStatus.COMPLETED else 0

    def with_assignment(self, agent_id: UUID, agent_role: str) -> "UnitOfWork":
        """Return new UOW with assignment."""
        if self.status != UOWStatus.PENDING:
            raise WorkflowInvariantViolation(f"Cannot assign UOW in status {self.status}")
        return dataclasses.replace(
            self,
            assigned_agent_id=agent_id,
            assigned_agent_role=agent_role,
            status=UOWStatus.ASSIGNED,
        )

    def with_start(self) -> "UnitOfWork":
        """Return new UOW in started state."""
        if self.status != UOWStatus.ASSIGNED:
            raise WorkflowInvariantViolation(f"Cannot start UOW in status {self.status}")
        return dataclasses.replace(
            self,
            status=UOWStatus.IN_PROGRESS,
            started_at=datetime.now(timezone.utc),
        )

    def with_completion(self) -> "UnitOfWork":
        """Return new UOW in completed state."""
        if self.status != UOWStatus.IN_PROGRESS:
            raise WorkflowInvariantViolation(f"Cannot complete UOW in status {self.status}")
        return dataclasses.replace(
            self,
            status=UOWStatus.COMPLETED,
            completed_at=datetime.now(timezone.utc),
        )
```

**Key Changes:**
1. `frozen=True` - Immutable
2. `List[WorkItem]` → `tuple[WorkItem, ...]` - Immutable collection
3. `str` status → `UOWStatus` enum - Type safety
4. `.assign()` → `.with_assignment()` - Returns new instance

---

### Change 3: Freeze EvalSubmission

```python
@dataclass(frozen=True)
class EvalSubmission:
    """Immutable evaluation submission record."""

    submission_id: UUID
    agent_id: UUID
    eval_phase: EvalPhase
    template_id: UUID
    eval_json: dict  # Note: dict contents should be treated as immutable

    is_valid: Optional[bool] = None
    validation_errors: Optional[tuple[str, ...]] = None  # tuple, not dict
    written_at: Optional[datetime] = None
    target_eval_id: Optional[UUID] = None

    def with_validation(self, is_valid: bool, errors: Optional[list[str]] = None) -> "EvalSubmission":
        """Return new submission with validation result."""
        return dataclasses.replace(
            self,
            is_valid=is_valid,
            validation_errors=tuple(errors) if errors else None,
        )

    def with_write(self, target_eval_id: UUID) -> "EvalSubmission":
        """Return new submission marked as written."""
        if not self.is_valid:
            raise WorkflowInvariantViolation("Cannot write invalid evaluation")
        return dataclasses.replace(
            self,
            written_at=datetime.now(timezone.utc),
            target_eval_id=target_eval_id,
        )
```

---

### Change 4: Optimize WorkflowInstance Lookups

```python
@dataclass
class WorkflowInstance:
    # ... existing fields ...

    # Change collections to support O(1) lookup
    _uow_by_id: Dict[UUID, UnitOfWork] = field(default_factory=dict, repr=False)
    _uow_by_key: Dict[str, UUID] = field(default_factory=dict, repr=False)
    _eval_by_agent_phase: Dict[tuple[UUID, EvalPhase], EvalSubmission] = field(default_factory=dict, repr=False)

    @property
    def units_of_work(self) -> List[UnitOfWork]:
        """Ordered list of UOWs for serialization."""
        return list(self._uow_by_id.values())

    def _get_uow(self, uow_id: UUID) -> UnitOfWork:
        """O(1) lookup by ID."""
        if uow_id not in self._uow_by_id:
            raise WorkflowInvariantViolation(f"UOW not found: {uow_id}")
        return self._uow_by_id[uow_id]

    def _update_uow(self, uow: UnitOfWork) -> None:
        """Replace UOW in index (for immutable updates)."""
        self._uow_by_id[uow.uow_id] = uow

    def get_eval(self, agent_id: UUID, phase: EvalPhase) -> Optional[EvalSubmission]:
        """O(1) lookup for evaluation."""
        return self._eval_by_agent_phase.get((agent_id, phase))
```

**Complexity Improvement:**

| Operation | Before | After |
|-----------|--------|-------|
| `_get_uow(id)` | O(n) | O(1) |
| Check duplicate objective_key | O(n) | O(1) |
| Check duplicate eval | O(n) | O(1) |

---

### Change 5: Fix UUID Default Pattern

**Instead of:**
```python
instance_id: UUID = field(default=None)  # type: ignore
```

**Use:**
```python
# Option A: Required field (recommended for instance_id)
instance_id: UUID  # No default - must be provided

# Option B: Auto-generated (for event_id, command_id)
event_id: UUID = field(default_factory=uuid4)
```

---

## Comparison Matrix

| Class | Current | Proposed | Improvement |
|-------|---------|----------|-------------|
| CapabilitySet | bitmap int | frozenset[str] | Type alignment, O(1) membership |
| ToolSet | bitmap int | frozenset[str] | Type alignment, O(1) membership |
| UnitOfWork | mutable dataclass | frozen dataclass | Aggregate integrity |
| EvalSubmission | mutable dataclass | frozen dataclass | Aggregate integrity |
| UOW lookup | List scan O(n) | Dict O(1) | Performance |
| Eval lookup | List scan O(n) | Dict O(1) | Performance |
| UUID defaults | `None # type: ignore` | Proper defaults | Type safety |

---

## Implementation Priority

### P0 - Must Fix (Data Integrity)

1. **Freeze `UnitOfWork`** - Prevents bypassing state machine
2. **Freeze `EvalSubmission`** - Prevents invalid state mutations
3. **Migrate `CapabilitySet`/`ToolSet`** - Fixes domain-infrastructure mismatch

### P1 - Should Fix (Performance)

4. **Add lookup indexes** to WorkflowInstance
5. **Fix UUID defaults** - Type safety

### P2 - Nice to Have

6. **Add `UOWStatus` enum** - Type-safe status

---

## Anti-Patterns to Avoid

| Pattern | Why Bad | In Current Code |
|---------|---------|-----------------|
| Mutable child entities | Bypasses aggregate invariants | `UnitOfWork`, `EvalSubmission` |
| `# type: ignore` on fields | Hides real type errors | Commands, Events |
| Linear scan for keyed data | O(n) instead of O(1) | `_get_uow()`, eval duplicate check |
| Bitmap for string membership | Type mismatch with persistence | `CapabilitySet`, `ToolSet` |
| `dict` for immutable data | Dict is mutable | `EvalSubmission.validation_errors` |

---

## Migration Notes

### Breaking Changes

1. **CapabilitySet/ToolSet** - Callers using `bitmap` property must change to `capabilities`/`tools`
2. **UnitOfWork** - `.assign()` → `.with_assignment()` returns new instance
3. **EvalSubmission** - Direct field assignment no longer works

### Database Migration

If bitmaps are persisted in database:
```sql
-- Example migration for capabilities
ALTER TABLE agents.workflow_unit_of_work
ADD COLUMN required_capabilities_v2 TEXT[] DEFAULT '{}';

UPDATE agents.workflow_unit_of_work
SET required_capabilities_v2 = (
    SELECT array_agg(c.capability_name)
    FROM agents.capability_definitions c
    WHERE (required_capabilities & (1 << c.bit_position)) != 0
);
```

---

## Evaluation Checklist

- [x] All required operations identified
- [x] Frequency and latency requirements specified
- [x] Multiple candidates compared
- [x] Trade-offs explicitly discussed
- [x] Recommendation matches requirements
- [x] Implementation guidance provided
- [x] Anti-patterns noted
- [x] Migration path documented
