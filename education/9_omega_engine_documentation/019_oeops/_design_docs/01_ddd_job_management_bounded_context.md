# Job Management Bounded Context: DDD Entity, Aggregate, and Value Object Spec

**Status:** APPROVED ARCHITECTURAL SPECIFICATION  
**Location:** `omega_engine_education/documentation/16_the_omega_engine/omega_engine_operations/_design_docs/01_ddd_job_management_bounded_context.md`  
**Governing Standards:** Clean Architecture, Domain-Driven Design (DDD), Railway-Oriented Programming (ROP), Event-Driven Design (EDD)  
**AuthorityEffect:** `None`

---

## 1. Domain Overview & Purpose

The **Job Management** bounded context (`omega_engine_operations/domain/job_management`) coordinates asynchronous task dispatching, worker lease acquisition, execution barriers, and job lifecycle state machines across the Omega Engine operations estate.

```text
┌────────────────────────────────────────────────────────────────────────────────────────┐
│                               Job Management Aggregate                                 │
│                                                                                        │
│  ┌──────────────────────────────────────────────────────────────────────────────────┐  │
│  │                            JobExecution (Aggregate Root)                         │  │
│  │   - job_id: JobId                                                                │  │
│  │   - status: JobStatus (PENDING | RUNNING | COMPLETED | FAILED | TIMEOUT)         │  │
│  │   - worker_lease: WorkerLease                                                    │  │
│  │   - budget: StepBudget                                                           │  │
│  │   - retry_policy: RetryPolicy                                                    │  │
│  └────────────────────────────┬─────────────────────────────┬───────────────────────┘  │
│                               │                             │                          │
│                ┌──────────────┴──────────────┐┌─────────────┴─────────────┐            │
│                │      JobAttempt (Entity)    ││   Strongly-Typed VOs      │            │
│                │ - attempt_index: int        ││ - JobId (Value Object)    │            │
│                │ - worker_id: WorkerId       ││ - WorkerId (Value Object) │            │
│                │ - outcome: AttemptOutcome   ││ - StepBudget (VO)         │            │
│                │ - execution_duration_ms: ms ││ - WorkerLease (VO)        │            │
│                └─────────────────────────────┘└───────────────────────────┘            │
└────────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 2. Core Entities, Aggregates & Value Objects

### 2.1 Aggregate Root: `JobExecution`

- **Identity**: `JobId` (e.g. `job:sha256:...`).
- **Invariants**:
  - A job cannot transition from `COMPLETED` or `FAILED` back to `RUNNING`.
  - Lease renewals are valid only if current lease timestamp has not expired.
  - Attempts cannot exceed `retry_policy.max_attempts`.
- **Domain Methods**:
  - `acquire_lease(worker_id: WorkerId, lease_duration: Duration) -> Result[WorkerLease, Refusal]`
  - `record_attempt_outcome(attempt: JobAttempt) -> Result[JobStatus, Refusal]`
  - `terminate(reason: TerminationReason) -> Result[JobReceipt, Refusal]`

### 2.2 Strongly-Typed Value Objects

- **`JobId`**: Immutable `@dataclass(frozen=True)` wrapping unique prefixed job identifier. Enforces exact-type equality (`type(self) is type(other)`).
- **`WorkerId`**: Immutable identifier of the processing worker/agent.
- **`WorkerLease`**: Contains lease token, acquisition timestamp, expiration timestamp, and heartbeat state.
- **`StepBudget`**: Execution quota limiting CPU instructions or execution steps.

---

## 3. Ports & Adapters Architecture

### 3.1 Domain Ports (`domain/job_management/ports.py`)

```python
class JobRepositoryPort(Protocol):
    def load_job(self, job_id: JobId) -> Result[JobExecution, Refusal]: ...
    def save_job(self, job: JobExecution) -> Result[None, Refusal]: ...

class LeaseStorePort(Protocol):
    def acquire(self, job_id: JobId, worker_id: WorkerId, duration_ms: int) -> Result[WorkerLease, Refusal]: ...
    def release(self, lease: WorkerLease) -> Result[None, Refusal]: ...
```

### 3.2 Infrastructure Adapters (`infrastructure/job_management/`)

- `SqliteJobRepositoryAdapter`: SQLite-WAL unit-of-work repository.
- `InMemoryLeaseStoreAdapter`: High-throughput atomic lease manager for testing.

---

## 4. Railway-Oriented Programming (ROP) & Errors

All use cases return `Result[T, Refusal]`. Business rejections use the closed error catalog:

- `REFUSAL_LEASE_ALREADY_ACQUIRED`: Another worker holds the active lease.
- `REFUSAL_JOB_BUDGET_EXCEEDED`: Job steps exceeded configured `StepBudget`.
- `REFUSAL_INVALID_STATE_TRANSITION`: Job state transition violates lifecycle axioms.
