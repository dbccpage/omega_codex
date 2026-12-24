# Architecture Audit: Anomalon Kernel

> [!NOTE]
> **Objective**: Review current setup for Clean Architecture, DDD, EDD, and Railway Oriented Programming.
> **Date**: 2026-02-14

## 1. Clean Architecture (Layers)

The codebase has successfully migrated to a Layered Architecture.

* `anomalon_kernel.domain` (Core Business Logic, Invariants)
  * **Status**: Strong. Contains `manifest.py`, `primitives/`, `invariants/`.
* `anomalon_kernel.application` (Use Cases, Engines)
  * **Status**: Active. Contains `engines/evolution`, `symmetry_hunter.py`.
* `anomalon_kernel.infrastructure` (I/O, Adapters)
  * **Status**: Valid. Contains `adapters/embedding.py`, `vector_search.py`.
* `anomalon_kernel.interfaces` (UI, API)
  * **Status**: Emerging. Includes `ui/` and the new `frontend/dotnet` (Hybrid).

## 2. Domain-Driven Design (DDD)

* **Value Objects**:
  * `Prompt` (`domain/primitives/prompt.py`) - [GOOD] Immutable, validates itself.
  * `Result` (`domain/primitives/result.py`) - [GOOD] Functional primitive.
  * `UtilityVector` (`evo/candidate.py`) - [OK] Mutable (pragmatic for Evo), but conceptually a VO.
* **Entities**:
  * `Candidate` (`evo/candidate.py`) - [GOOD] Has Identity (`id`), mutable state (`fitness`).
* **Aggregates**:
  * `EvoLoop` acts as an Aggregate Root for the population.

## 3. Railway Oriented Programming (ROP)

* **The Result Monad**:
  * Located at `domain/primitives/result.py`.
  * Used in `laws.py`: `Result[bool, str]`.
  * **Usage**: Consistent in core domains. Needs to be enforced in `application` layer (often mixed with Exceptions).
* **Combinators**:
  * `domain/invariants/combinators.py`: `Bluebird` (Compose), `Kestrel` (Tap), `Starling` (Ap).
  * **Adoption**: Low. Needs to be propagated to replace imperative piping.

## 4. Event-Driven Design (EDD)

* **Status**: Weak.
* **Observation**: `driver.py` is sequential (SAGA). `EvoLoop` is iterative.
* **Recommendation**:
  * Refactor `ProcessController` (.NET) to emit events (`SprintRequested`, `DaemonToggled`).
  * Implement an Event Bus (local `Queue` or Redis) for the Daemon to subscribe to.

## 5. Efficiency Review

* **Pros**:
  * Strict separation of concerns (Domain vs Infra).
  * Sovereign AI integration (Ollama) works seamlessly.
  * Symmetry Hunter ensures hygiene.
* **Cons**:
  * `driver.py` is still a monolithic script. Needs breaking into Observers/Handlers.
  * Config is global singleton (`config.py`).
  * Mixing Python and .NET triggers complexity in IPC (Process.Start is fragile).

## 6. UROS (Unknown -> Sovereign)

* **Lambda Hunter**: Needed to map files to the 0-420 stack.
* **Current State**: Most files are "Organized" (Meta-20s). Integration with "Sovereign" (Meta-40s) requires the Semantic Audit.
