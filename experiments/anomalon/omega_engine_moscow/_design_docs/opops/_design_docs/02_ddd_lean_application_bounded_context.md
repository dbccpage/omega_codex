# Lean Application Bounded Context: DDD Entity, Aggregate, and Value Object Spec

**Status:** APPROVED ARCHITECTURAL SPECIFICATION  
**Location:** `omega_engine_education/documentation/16_the_omega_engine/omega_engine_operations/_design_docs/02_ddd_lean_application_bounded_context.md`  
**Governing Standards:** Clean Architecture, Domain-Driven Design (DDD), Railway-Oriented Programming (ROP), Lean 4 Kernel Integrity  
**AuthorityEffect:** `None`

---

## 1. Domain Overview & Purpose

The **Lean Application** bounded context (`omega_engine_operations/domain/lean_application`) manages formal theorem compilation, Lake module resolution, borrowed `LEAN_PATH` cold-cache caching, sorry-scans, and Lean 4 public snippet export under Panepistimion Council governance.

```text
┌────────────────────────────────────────────────────────────────────────────────────────┐
│                              Lean Proof Session Aggregate                              │
│                                                                                        │
│  ┌──────────────────────────────────────────────────────────────────────────────────┐  │
│  │                        LeanProofSession (Aggregate Root)                         │  │
│  │   - session_id: LeanSessionId                                                    │  │
│  │   - target_module: LakeModulePath                                                │  │
│  │   - build_status: LeanBuildStatus (UNCOMPILED | COMPILED | FAILED | SORRY_DETECTED)│
│  │   - sorry_count: SorryCount                                                      │  │
│  │   - axiom_audit: AxiomAllowListAudit                                             │  │
│  └────────────────────────────┬─────────────────────────────┬───────────────────────┘  │
│                               │                             │                          │
│                ┌──────────────┴──────────────┐┌─────────────┴─────────────┐            │
│                │   ProofObligation (Entity)  ││   Strongly-Typed VOs      │            │
│                │ - theorem_name: TheoremName ││ - LeanSessionId (VO)      │            │
│                │ - source_file: SourcePath   ││ - LakeModulePath (VO)     │            │
│                │ - has_sorry: bool           ││ - SorryCount (VO)         │            │
│                │ - proof_term_hash: Hash     ││ - SnippetByteLimit (VO)   │            │
│                └─────────────────────────────┘└───────────────────────────┘            │
└────────────────────────────────────────────────────────────────────────────────────────┘
```

---

## 2. Core Entities, Aggregates & Value Objects

### 2.1 Aggregate Root: `LeanProofSession`

- **Identity**: `LeanSessionId` (e.g. `lean:sha256:...`).
- **Invariants**:
  - A proof session cannot be marked `COMPILED` if `sorry_count > 0`.
  - Axiom honesty rule: only axioms explicitly permitted in `SemiringTransportAxiomAudit` may appear in the `#print axioms` closure.
  - Public export snippets must be strictly $\le 80$ lines.
- **Domain Methods**:
  - `record_compilation_outcome(outcome: LakeBuildOutcome) -> Result[LeanBuildStatus, Refusal]`
  - `audit_axioms(declared_axioms: Sequence[AxiomName]) -> Result[AxiomAuditResult, Refusal]`
  - `export_public_snippet(theorem_name: TheoremName) -> Result[PublicSnippet, Refusal]`

### 2.2 Strongly-Typed Value Objects

- **`LeanSessionId`**: Immutable identifier for the proof compilation session.
- **`LakeModulePath`**: Validated path to Lakefile target (e.g. `OmegaCosmology.Primitives.FiniteCochainComplex`).
- **`SorryCount`**: Non-negative integer representing unproven proof obligations (`sorry`).
- **`AxiomName`**: Strongly-typed name of a Lean 4 foundational axiom (e.g. `propext`, `Classical.choice`, `Quot.sound`).

---

## 3. Ports & Adapters Architecture

### 3.1 Domain Ports (`domain/lean_application/ports.py`)

```python
class LakeRunnerPort(Protocol):
    def build_module(self, target: LakeModulePath) -> Result[LakeBuildOutcome, Refusal]: ...
    def scan_sorries(self, target: LakeModulePath) -> Result[Sequence[SorryLocation], Refusal]: ...
    def print_axioms(self, theorem: TheoremName) -> Result[Sequence[AxiomName], Refusal]: ...
```

### 3.2 Infrastructure Adapters (`infrastructure/lean_application/`)

- `SubprocessLakeRunnerAdapter`: Executes `lake build` and extracts diagnostic outputs.
- `FixtureLakeRunnerAdapter`: In-memory fixture runner for deterministic CI testing.

---

## 4. Railway-Oriented Programming (ROP) & Errors

- `REFUSAL_SORRY_DETECTED`: Lean 4 module contains incomplete proofs.
- `REFUSAL_UNAUTHORIZED_AXIOM`: Prover introduced undeclared non-standard axioms.
- `REFUSAL_LAKE_BUILD_FAILED`: Lake compiler returned non-zero exit code.
