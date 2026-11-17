# CI/CD Verification Suite Bounded Context: DDD Entity, Aggregate, and Value Object Spec

**Status:** APPROVED ARCHITECTURAL SPECIFICATION  
**Location:** `omega_engine_education/documentation/16_the_omega_engine/omega_engine_operations/_design_docs/08_ddd_cicd_verification_suite_bounded_context.md`  
**Governing Standards:** Clean Architecture, Domain-Driven Design (DDD), Railway-Oriented Programming (ROP), Local CI Discipline  
**AuthorityEffect:** `None`

---

## 1. Domain Overview & Purpose

The **CI/CD Verification Suite** bounded context (`omega_engine_operations/domain/cicd_verification_suite` & `use_cases/cicd`) orchestrates local continuous integration gates, clippy checks, AST linters, and strict local evidence receipt emission without whole-suite sweeps.

```text
┌────────────────────────────────────────────────────────────────────────────────────────┐
│                              CI Verification Run Aggregate                             │
│                                                                                        │
│  ┌──────────────────────────────────────────────────────────────────────────────────┐  │
│  │                        CiVerificationRun (Aggregate Root)                        │  │
│  │   - run_id: CiRunId                                                              │  │
│  │   - target_modules: Sequence[ModuleTarget]                                       │  │
│  │   - gate_results: Sequence[GateResult]                                           │  │
│  │   - overall_status: CiStatus (PASSED | FAILED | BLOCKED)                         │  │
│  │   - sealed_receipt: Optional[LocalCiReceipt]                                     │  │
│  └────────────────────────────┬─────────────────────────────┬───────────────────────┘  │
│                               │                             │                          │
│                ┌──────────────┴──────────────┐┌─────────────┴─────────────┐            │
│                │      GateResult (Entity)    ││   Strongly-Typed VOs      │            │
│                │ - gate_id: GateId           ││ - CiRunId (Value Object)  │            │
│                │ - gate_type: GateType       ││ - GateId (Value Object)   │            │
│                │ - passed: bool              ││ - ModuleTarget (VO)       │            │
│                │ - diagnostic_log: LogHash   ││ - CiStatus (Value Object) │            │
│                └─────────────────────────────┘└───────────────────────────┘            │
└────────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 2. Core Entities, Aggregates & Value Objects

### 2.1 Aggregate Root: `CiVerificationRun`

- **Identity**: `CiRunId` (e.g. `cirun:sha256:...`).
- **Invariants**:
  - No Whole-Suite Sweep Invariant: Batch size must be $\le 3$ test files per execution run.
  - Fail-Closed Policy: If any gate fails, `overall_status` is strictly `FAILED`.
  - Evidence Immutability: Receipt emission writes only to caller-specified path under `evidence/`.
- **Domain Methods**:
  - `evaluate_gate(gate_id: GateId, runner: GateRunnerPort) -> Result[GateResult, Refusal]`
  - `conclude_run() -> Result[CiStatus, Refusal]`
  - `emit_local_receipt(target_path: ReceiptPath) -> Result[LocalCiReceipt, Refusal]`

### 2.2 Strongly-Typed Value Objects

- **`CiRunId`**: Unique identifier for the CI verification run.
- **`GateId`**: Strongly-typed gate identifier (e.g. `GATE-LINT-01`, `GATE-AST-02`, `GATE-TEST-03`).
- **`GateType`**: Closed enum (`LINT`, `TYPE_CHECK`, `UNIT_TEST`, `FITNESS_TEST`, `SORRY_SCAN`).

---

## 3. Ports & Adapters Architecture

### 3.1 Domain Ports (`domain/cicd_verification_suite/ports.py`)

```python
class GateRunnerPort(Protocol):
    def run_gate(self, gate_id: GateId, target: ModuleTarget) -> Result[GateResult, Refusal]: ...

class ReceiptEmitterPort(Protocol):
    def emit_receipt(self, receipt: LocalCiReceipt, target_path: ReceiptPath) -> Result[None, Refusal]: ...
```

### 3.2 Infrastructure Adapters (`infrastructure/cicd_verification_suite/`)

- `PytestGateRunnerAdapter`: Executes targeted pytest runs.
- `LocalFileReceiptEmitterAdapter`: Writes formatted JSON receipts to the caller-selected receipt path. Committed historical records are held under `omega_engine_operations/receipts/<custody-id>/`.

---

## 4. Railway-Oriented Programming (ROP) & Errors

- `REFUSAL_GATE_EXECUTION_FAILED`: One or more CI verification gates failed.
- `REFUSAL_UNBOUNDED_TEST_SWEEP`: Attempted to run more than 3 test files concurrently.
- `REFUSAL_RECEIPT_EMISSION_ERROR`: Failed to write sealed receipt to disk.
