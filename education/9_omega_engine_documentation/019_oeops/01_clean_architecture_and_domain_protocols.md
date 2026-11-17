# Clean Architecture & Domain Protocols

**Bounded Context:** `omega_engine_operations`  
**Location:** `omega_engine_education/documentation/14_the_omega_engine/omega_engine_operations/01_clean_architecture_and_domain_protocols.md`  
**Status:** Canonical Architectural Specification  
**AuthorityEffect:** `None`  

---

## 1. Clean Architecture Inward Dependency Invariant

The `omega_engine_research_papers` bounded context strictly adheres to Clean Architecture inward dependency boundaries:

```mermaid
graph TD
    subgraph InfrastructureLayer ["Infrastructure & External Adapters"]
        RUST_BR["rust_bridge/<br/>(Crates RS Bridge)"]
        LEAN_BR["lean4_bridge/<br/>(Lake Process Runner)"]
        LIT_CAT["literature/<br/>(Literature Catalog Adapter)"]
        PERSIST["persistence/<br/>(Deposit Envelope Builder)"]
    end

    subgraph ControllersLayer ["Controllers & Presentation"]
        CLI["controllers/cli.py<br/>(Unified Swarm CLI)"]
        PRESENTER["controllers/report_presenter.py<br/>(ReportPresenter)"]
    end

    subgraph UseCasesLayer ["Use Cases (Application Services)"]
        V52["verification_52_gate.py<br/>(Verification52Gate)"]
        H6["six_step_harmonization.py<br/>(SixStepHarmonizationUseCase)"]
        LAKE["lake_totality_guard.py<br/>(LakeTotalitySyncGuardUseCase)"]
        ATLAS["atlas_reconciliation.py<br/>(AtlasReconciliationUseCase)"]
        SWARM["swarm_orchestrator.py<br/>(SwarmOrchestrator)"]
        CHE["channel_e_verification.py<br/>(ChannelEVerificationUseCase)"]
        DEP["deposit_packaging.py<br/>(DepositPackagingService)"]
    end

    subgraph DomainLayer ["Domain Core (Entities, Value Objects & Protocols)"]
        MODELS["domain/models/<br/>(PaperPackage, ClaimLedger, LakeTotality)"]
        PORTS["domain/ports/<br/>(Domain Protocols / Ports)"]
        CODA_DOM["domain/coda/<br/>(Nine Layers, Dual Witness, Halt Guards)"]
        DDC_DOM["domain/ddc/<br/>(Alphabet, Runtime Laws, Trace)"]
        PRIME_DOM["domain/prime_algos/<br/>(Prime Triad, Genesis Primitives)"]
        SWARM_DOM["domain/swarms/<br/>(Personas, Deliberation, Operad Colours)"]
        SYM_DOM["domain/symbol_game/<br/>(Manifold Retraction, MSS-N Tower)"]
    end

    CLI --> V52
    CLI --> H6
    CLI --> LAKE
    CLI --> ATLAS
    CLI --> SWARM
    CLI --> CHE
    CLI --> DEP
    CLI --> PRESENTER

    V52 --> MODELS
    V52 --> CODA_DOM
    V52 --> DDC_DOM
    V52 --> PORTS

    H6 --> MODELS
    H6 --> PORTS
    LAKE --> MODELS
    LAKE --> PORTS

    ATLAS --> MODELS
    ATLAS --> CODA_DOM
    SWARM --> SWARM_DOM
    SWARM --> MODELS
    CHE --> MODELS

    RUST_BR -.->|Implements| PORTS
    LEAN_BR -.->|Implements| PORTS
    LIT_CAT -.->|Implements| PORTS
    PERSIST -.->|Implements| PORTS
```

### Architectural Directives:
1. **Domain Purity (`domain/`)**:
   - Contains pure business logic, mathematical definitions, aggregate roots, and abstract protocols (`ports`).
   - Zero dependencies on `use_cases/`, `controllers/`, or `infrastructure/`.
   - Zero standard I/O, subprocess calls, network access, or external database drivers.
2. **Use Case Isolation (`use_cases/`)**:
   - Contains application-specific workflows orchestrating domain models.
   - Depends only on `domain/`.
   - External dependencies (e.g. executing `lake env lean`, querying external literature, or invoking Rust FFI) are accessed strictly through domain protocols (`ports/`).
3. **Controller Decoupling (`controllers/`)**:
   - Entrypoints that parse CLI arguments, handle input normalization, configure console encodings, and invoke use cases.
   - Transforms use case outputs into human-readable tables, ANSI boxes, or canonical JSON envelopes via `ReportPresenter`.
4. **Infrastructure Pluggability (`infrastructure/`)**:
   - Implements domain protocols defined in `domain/ports/`.
   - Injected into use cases via dependency inversion at the composition root.

---

## 2. Domain Protocols (Ports)

Domain protocols reside in [`domain/ports/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_research_papers/domain/ports) and define the typed interfaces required by the research papers engine:

### 2.1 `RustSolversPort`
Defines the sovereign delegation boundary between Python use cases and high-performance Rust crates:

```python
class RustSolversPort(Protocol):
    """Protocol for delegating exact rational math and contractions to Rust crates."""

    def run_ddc_contraction(
        self,
        rune_trace: Sequence[str],
        initial_state: Mapping[str, Any],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Execute zero-allocation discrete deformation contraction in Rust."""
        ...

    def solve_discrete_laplacian(
        self,
        boundary_matrix: Sequence[Sequence[int]],
        rhs_vector: Sequence[int],
    ) -> Result[Sequence[Fraction], Refusal]:
        """Solve discrete Laplacian with exact rational arithmetic."""
        ...

    def compute_betti_numbers(
        self,
        simplicial_complex: Mapping[str, Any],
    ) -> Result[tuple[int, ...], Refusal]:
        """Compute Betti numbers (b_0, b_1, b_2, ...) with topological guarantee."""
        ...
```

### 2.2 `Lean4VerifierPort`
Governs interaction with the Lean 4 proof kernel:

```python
class Lean4VerifierPort(Protocol):
    """Protocol for Lean 4 Lake build, proof verification, and axiom audits."""

    def verify_lake_totality(
        self,
        lakefile_path: Path,
    ) -> Result[LakeTotalityReceipt, Refusal]:
        """Execute 'lake build' and verify all proof modules compile without error."""
        ...

    def audit_axiom_honesty(
        self,
        lean_module_path: Path,
        theorem_name: str,
    ) -> Result[tuple[str, ...], Refusal]:
        """Run '#print axioms <theorem>' to detect unadmitted axioms or 'sorry' escapes."""
        ...
```

### 2.3 `LiteratureCatalogPort`
Governs lookup and resolution of academic preprints and literature catalogs:

```python
class LiteratureCatalogPort(Protocol):
    """Protocol for literature lookup and bibliography verification."""

    def resolve_citation(
        self,
        citation_key: str,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Resolve a citation key against local YAML spine catalogs and DOI indexes."""
        ...

    def verify_bibtex_integrity(
        self,
        bib_file_path: Path,
    ) -> Result[bool, Refusal]:
        """Verify syntax, field completeness, and DOI consistency of BibTeX entries."""
        ...
```

### 2.4 `ReceiptAttestationPort` & `RenderExportPort`
- **`ReceiptAttestationPort`**: Verifies cryptographic Merkle trees, hash chains, and two-tier checksum manifests.
- **`RenderExportPort`**: Renders verified monographs into PDF, HTML, or Pandoc artifacts.

---

## 3. Railway-Oriented Programming (ROP)

All state transitions, compiler steps, and use case invocations follow Railway-Oriented Programming using `Result[T, Refusal]`:

```python
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

def evaluate_gate(spec: PaperSpecification) -> Result[GateReceipt, Refusal]:
    if not spec.title.strip():
        return Err(
            Refusal(
                code="EMPTY_TITLE",
                message="PaperSpecification title must not be blank",
                locus="omega_engine_research_papers.domain.models.paper_spec",
            )
        )
    # Success track continues
    return Ok(receipt)
```

### ROP Directives:
1. **Never Raise Untyped Exceptions**: Business domain failures are typed `Refusal` objects containing a machine-readable `code`, descriptive `message`, and exact `locus`.
2. **Explicit Error Propagation**: Results are composed via `.map()`, `.and_then()`, or explicit pattern matching.
3. **Fail-Closed Gatekeeper**: If any verification predicate fails, execution terminates immediately on the error track without mutating persistent state.

---

## 4. Value Object Purity & Strict Field Disciplines

All domain entities and receipts are implemented as `@dataclass(frozen=True)` Value Objects:
- **Immutability**: Once constructed, fields cannot be modified.
- **Strict Boolean Type Assertions**: Booleans must be exact `bool` instances (`type(flag) is bool`), rejecting integer coercion (`1` or `0`).
- **Normalized Strings**: String fields must be stripped and non-empty where required.
- **Deterministic Hashing**: Custom `__hash__` and `__eq__` implementations enforce structural equality across all fields.
