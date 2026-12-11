# Clean Architecture Runtime & StructureBench Quad-Persistence

**Bounded Context:** `omega_engine_woland`  
**Location:** `omega_engine_education/documentation/woland_swarm/08_clean_architecture_runtime_and_persistence.md`  
**Status:** Canonical Architectural Specification  
**AuthorityEffect:** `None` (Every terminal verdict is a proposal; human holds minting and promotion authority)  

---

## 1. Clean Architecture Layer Organization

The `omega_engine_woland` bounded context follows strict Clean Architecture inward dependency boundaries. All dependencies point inward toward the core domain entities and value objects:

```mermaid
graph TD
    subgraph InfrastructureLayer ["Infrastructure & External Services"]
        INT_ROOT["intelligence_root.py<br/>(Git Worktree & Repo Root Resolver)"]
        COCH_ADAPT["cochain_adapter.py<br/>(Cochain AST Scorer)"]
        PRIME_CONT["prime_continuation_adapter.py<br/>(Prime 002 Continuation Adapter)"]
    end

    subgraph ControllersLayer ["Controllers & Entrypoints"]
        CLI["entrypoints/cli.py<br/>(CLI Dispatcher)"]
        CTRL["controllers/woland_controller.py<br/>(Controller Interface)"]
        FACADE["facade.py<br/>(Unified Facade)"]
    end

    subgraph UseCasesLayer ["Use Cases (Application Services)"]
        BOUT_SVC["bout_service.py<br/>(WolandBoutExecutionService)"]
        PERSIST["persistence.py<br/>(persist_bout_run_folder)"]
        SKILL_PERSIST["skill_run_persistence.py<br/>(persist_skill_run)"]
        ACT_HELPERS["act_helpers.py<br/>(Acts 1-7 Pure Step Executors)"]
        RENDER_NOV["render/render_novella.py<br/>(7-Act Novella Markdown Renderer)"]
    end

    subgraph ProfileLayer ["Profile & Strategy Engine"]
        TOPOLOGY["profile/topology.py<br/>(8-Scene Nonlinear Graph)"]
        ADJUDICATION["profile/adjudication.py<br/>(Scene Adjudicator)"]
        SELECTION["profile/selection.py<br/>(Candidate Selection)"]
        PROF_LOADER["profile/profile_loader.py<br/>(Woland Profile Loader)"]
    end

    subgraph DomainLayer ["Domain Core (Entities & Ports)"]
        REQ["WolandBoutRequest (VO)"]
        RCPT["WolandBoutReceiptV1 (VO)"]
        RES["WolandBoutResult (VO)"]
        PORTS["domain/ports.py<br/>(CochainScoringPort)"]
    end

    CLI --> CTRL
    CLI --> FACADE
    CTRL --> BOUT_SVC
    FACADE --> BOUT_SVC
    BOUT_SVC --> ACT_HELPERS
    BOUT_SVC --> PERSIST
    BOUT_SVC --> RENDER_NOV
    SKILL_PERSIST --> PERSIST
    BOUT_SVC --> PROF_LOADER
    PROF_LOADER --> TOPOLOGY
    PROF_LOADER --> SELECTION
    BOUT_SVC --> REQ
    BOUT_SVC --> RCPT
    BOUT_SVC --> RES
    BOUT_SVC --> PORTS
    COCH_ADAPT -.->|Implements| PORTS
```

### Inward Dependency Rules:
1. **Domain (`domain/`)**: Pure Python value objects (`WolandBoutRequest`, `WolandBoutReceiptV1`, `WolandBoutResult`) and protocols (`CochainScoringPort`). Zero imports of external I/O, subprocesses, or presentation code.
2. **Use Cases (`use_cases/`)**: Application orchestrators (`bout_service.py`, `act_helpers.py`, `persistence.py`, `skill_run_persistence.py`). Depends strictly on `domain/`.
3. **Profile & Rendering (`profile/`, `render/`)**: Dramatic casting, scene graph topology, and markdown rendering. Operates under `AuthorityEffect: None`.
4. **Controllers & Entrypoints (`controllers/`, `entrypoints/`, `facade.py`)**: Handles CLI arguments, console formatting, and process exit codes.
5. **Infrastructure (`infrastructure/`)**: External repo-root resolution, AST parsing, and cochain adapters. Injected through domain ports.

---

## 2. Runtime Composition & The Emitter Suite

The production runtime is composed in [`runtime.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/runtime.py) via `build_woland_runtime()`:

```python
def build_woland_runtime(
    *,
    profile: SwarmProfileV1 | tuple[Any, ...] | None = None,
    council_assembly: tuple[Any, ...] | None = None,
    output_dir: str | Path = "_intelligence",
    request_external_admission: bool = False,
    fixture_mode: bool = False,
    max_critique_rounds: int = 4,
    cochain_adapter: Any = None,
) -> SwarmRuntimeV1:
```

### Emitter Suite Components:
- **`DiscreteDeformationAlgebraDdaSink`**: Records discrete transformation events ($\mathcal{A}_{\mathrm{DDA}}$) into append-only JSONL files.
- **`UniversalNarrativeUnsSink`**: Emits universal narrative event streams for multi-character dramatic coordination.
- **`UniversalTraceUtsSink`**: Records execution trace timestamps, execution costs, and memory footprints.
- **`SymbolGameSgtSink`**: Dispatches candidate states to the Symbol Game discrete manifold retraction harness.
- **`DeterministicSchedulerV1`**: Governs turn order across retinue agents without nondeterministic race conditions.

---

## 3. StructureBench Quad-Persistence Protocol

All runs—whether executed by the automated bout engine or authored via the `/woland` skill—are persisted using the **Reverse Write Order Protocol** implemented in [`persistence.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/persistence.py).

### The Four Canonical Artifacts:
Every run folder under `_intelligence/<namespace>/runs/<run_key>/` contains exactly four tightly coupled files:

| Order | Artifact | Format | Description |
| :---: | :--- | :--- | :--- |
| **1** | `novella.md` | Pure UTF-8 Markdown | Human-readable dramatic narrative detailing the 7 acts, character dialogue, and gauge breaks. |
| **2** | `dda_actions.jsonl` | Hash-Chained JSON Lines | Machine-readable sequence of discrete deformation calculus actions, where each record binds `parent_sha256`. |
| **3** | `summary.json` | Canonical Sorted JSON | Metrics summary including $\Phi_1$, $\Gamma_2$, defect counts, objective, and terminal disposition. |
| **4** | `receipt.json` | Sealed JSON Receipt | Canonical StructureBench receipt binding the cryptographic SHA-256 digests of `novella.md`, `dda_actions.jsonl`, `summary.json`, and `dda_head_sha256`. |

### Reverse Write Order Pipeline:
```mermaid
sequenceDiagram
    autonumber
    participant App as Bout / Skill Service
    participant Tmp as Temporary Directory (.tmp)
    participant Disk as Central Store (_intelligence)

    App->>Tmp: 1. Write novella.md
    App->>Tmp: Compute SHA-256(novella.md)
    App->>Tmp: 2. Write hash-chained dda_actions.jsonl
    App->>Tmp: Compute SHA-256(dda_actions.jsonl) & dda_head_sha256
    App->>Tmp: 3. Write summary.json (sorted keys)
    App->>Tmp: Compute SHA-256(summary.json)
    App->>Tmp: 4. Seal receipt.json binding all 3 digests + dda_head_sha256
    App->>Disk: 5. Atomic directory rename (os.replace)
    Note over Disk: Zero partial-write windows
```

### Invariant Guarantees:
1. **Collision Resistance**: Unsafe run keys receive a stable SHA-256 suffix (`<stem>-<suffix>[:12]`) to prevent directory collisions.
2. **Atomic Directory Rename**: Files are authored in an isolated temporary directory within the same filesystem and atomically moved via `os.replace`.
3. **No Overwrite**: Existing run directories return typed error `RUN_FOLDER_EXISTS` rather than mutating historical intelligence.
4. **Digest Binding**: Tampering with `novella.md`, `dda_actions.jsonl`, or `summary.json` immediately invalidates the digests recorded in `receipt.json`.

---

## 4. Centralized `_intelligence/` Storage Root Resolution

To support developer workflows in linked git worktrees without losing execution history when a worktree branch is deleted, repository root resolution is handled by [`infrastructure/intelligence_root.py`](../../../omega_engine_operating_system/python/adapters/intelligence_custody/intelligence_root.py):

1. **`OMEGA_INTELLIGENCE_ROOT`**: Highest priority environment variable override.
2. **Linked Git Worktree Parent**: Queries `git rev-parse --git-common-dir` and resolves the main checkout directory.
3. **Main Checkout Root**: Resolves `git rev-parse --show-toplevel`.
4. **Fallback**: Local working directory.

### Dual-Sink Destinations:
- **Woland Runs**: Land in `_intelligence/_woland/runs/<run_key>/`.
- **Symbol Game Runs**: Land in `_intelligence/symbol_game/runs/<run_key>/`.

---

## 5. Domain Value Objects & Authority Discipline

All outputs and receipts strictly enforce `AuthorityEffect: None`. Under no circumstances does the Woland swarm have the power to certify, promote, or merge changes without explicit human authorization:

```python
@dataclass(frozen=True)
class WolandBoutReceiptV1:
    task_key: str
    receipt_id: str
    status: str
    selected_candidate_id: str
    novella_sha256: str = ""
    dda_actions_sha256: str = ""
    summary_sha256: str = ""
    lean4_proof_hash: str | None = None
    phi1: float = 0.0
    gamma2: float = 0.0
    defect_count: int = 0
    ablation_flags: dict[str, bool] = field(default_factory=dict)
    authority_effect: str = "None"
    final_state: Any = None
    selection_proposal: Any = None
    letter_tape: str = ""
```

Any attempt to construct a `WolandBoutRequest` or `WolandBoutReceiptV1` with `authority_effect != "None"` raises an immediate `ValueError`.
