# 14. Provider Absorption, Single Swarm SPOE & Direct-to-Rust Pipeline

**Bounded Context:** `omega_engine_woland`  
**Location:** [`omega_engine_education/documentation/011_oewoland/14_provider_absorption_single_swarm_spoe_and_rust_pipeline.md`](14_provider_absorption_single_swarm_spoe_and_rust_pipeline.md)  
**Status:** Canonical Architectural Specification  
**AuthorityEffect:** `None`  
**Governing Workflow:** [`OE-WF-WOLAND-001`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/workflows/woland.md)  
**Governing Invariant:** `RULE_WOLAND_BASE_SWARM_001`  

---

## 1. Executive Summary & Core Architectural Directives

The Woland bounded context has undergone a foundational consolidation, establishing three irrevocable system architectural boundaries:

1. **The One and Only True Swarm (SPOE):** Woland is the repository-wide **Single Point of Entry (SPOE)**. No separate, shadow, or parallel swarms exist. Every multi-agent workload—software engineering, research derivation, cognitive operations, teamwork coordination, and developer loops—routes exclusively through Woland's 22-role Retinue.
2. **Singular Controller / Adapter / Daemon:** Woland is the **one and only controller, adapter, and daemon** that communicates with Large Language Models (LLMs). All model interactions strictly use PFP (Proposal Fidelity Protocol) for schema preparation, response validation, token accounting, and refusal custody.
3. **Provider Absorption:** The legacy standalone package `omega_engine_providers` has been completely decommissioned and absorbed directly into `omega_engine_woland` (`infrastructure/providers/`, `domain/providers/`, and `use_cases/providers/`).
4. **Direct-to-Rust Pipeline & Migration Direction:** Woland communicates directly with sovereign compiled Rust crates under `omega_engine/crates_rs/`. The system migration vector is unidirectional: **business logic, algebraic normal forms, and mathematical evaluators are systematically pushed from Python applications into compiled Rust**, driving toward a single, sovereign executable binary.
5. **Application Layer & Anomalon Target:** User- and client-facing applications reside exclusively in `omega_engine_applications/`. The production serving topology routes API requests through `api.anomalon.com` and web interfaces through `anomalon.com`.

```
               [ User / Client / External API (api.anomalon.com) ]
                                       │
                                       ▼
                         [ omega_engine_applications ]
                         (anomalon.com Web / Products)
                                       │
                                       ▼
                   [ Woland Swarm Single Point of Entry ]
                   (omega_engine_woland: Singular Daemon)
                                       │
                    ┌──────────────────┴──────────────────┐
                    ▼                                     ▼
        [ PFP LLM Communications ]             [ Direct-to-Rust Core ]
     (OpenRouter, Anthropic, Ollama,        (omega_engine/crates_rs/
       Budget Ledger, Refusal Gates)         target: Single Sovereign Binary)
```

---

## 2. Decommissioning & Absorption of `omega_engine_providers`

Historically, model provider gateways, credential resolvers, and pricing registries resided in a loose, semi-autonomous package (`omega_engine_providers`). This violated Clean Architecture boundaries and allowed downstream applications to bypass swarm governance.

Under the consolidated architecture:
- `omega_engine_providers` is retired and deleted.
- All provider adapters, wire formats, rate limiters, and budget ledgers reside in `omega_engine_woland/infrastructure/providers/`:
  - `llm_gateway.py`: Centralized LLM gateway routing requests through registered providers.
  - `anthropic_messages.py`: Native Anthropic Messages API wire serialization.
  - `openai_compat.py`: OpenAI-compatible completions and chat endpoints.
  - `openrouter_transport.py`: OpenRouter accounted transport with deadline policies.
  - `ollama_local.py`: Local offline model execution adapter.
  - `budget_ledger.py`: Strict financial accounting enforcing run-wide dollar ceilings ($\le \$0.05$).
  - `credential_source.py`: Safe environment and secret resolution.

---

## 3. Woland as the Singular Daemon for LLMs via PFP

No other engine or package is permitted to initiate network connections to model providers. Model communication is guarded by the **Proposal Fidelity Protocol (PFP)**:

```
[ Woland Retinue Role ]
          │
          ▼
[ PFP Turn Stepper (teamwork_pfp.py) ]
  - Generates role prompt from immutable Retinue casting
  - Emits strict Pydantic JSON schema (response_schema)
  - Enforces task and candidate byte binding
          │
          ▼
[ Accounted Transport (infrastructure/providers/) ]
  - Checks budget ceiling in budget_ledger
  - Issues HTTP POST to provider endpoint
  - Captures raw wire bytes and latency
          │
          ▼
[ PFP Response Validator ]
  - Validates reply against response_schema
  - Refuses non-conforming responses (shape alone is UNVERIFIED)
  - Records typed observation into DDC tape
```

This ensures that:
- Model hallucinations cannot corrupt state machines.
- Unbound or unprompted prose is never treated as verified output.
- All financial liabilities are settled deterministically before state transition.

---

## 4. The Direct-to-Rust Pipeline & Migration Vector

### 4.1 System Principle: Code Moves into Rust
Python in Omega Engine is explicitly designated as an **adapter, orchestrator, and test harness layer**. All heavy mathematical algorithms, exact arithmetic, normal form decoders, discrete deformation algebras (DDA), and solver kernels belong in Rust:

- **Current State:** 55 production crate directories in `omega_engine/crates_rs/` covering exact rational LP (`omega_solvers`), tensor contractions (`omega_tensor`), functional metrics (`omega_functional`), and contracts (`omega_contracts`).
- **Target Architecture:** Compilation into a **single sovereign binary** (`omega_binary` / `symbol_game_core`), exposing a zero-overhead C/FFI or socket interface directly to Woland.

### 4.2 Invariant Directives
1. **Zero-Allocation Math in Production:** Mathematical solvers must not perform heap allocation in inner loops. Contraction endomorphisms must be pure.
2. **Fail-Closed Gate Sovereignty:** Security, license, and verification gates must execute compiled Rust or deterministic gate engines; markdown rules carry zero operational authority.
3. **No Duplicate Python Shadow Implementations:** When an algorithm is verified in Rust, any parallel prototype in Python must be converted into a thin FFI wrapper or retired.

---

## 5. Applications Layer & Anomalon Target Topology

### 5.1 `omega_engine_applications`
External-facing applications, demonstrator tools, and client adapters reside exclusively in `omega_engine_applications/`:
- `omega_engine_applications/front_end/`: Web dashboard components and interactive state visualizers.
- `omega_engine_applications/wdp_products/`: WDP-based domain tools and research interfaces.

### 5.2 Anomalon Web Architecture
The upcoming production deployment targets a clean two-tier external interface:
- **`api.anomalon.com`**: The public API gateway. Routes REST, WebSocket, and gRPC endpoints to Woland daemon instances. Handles authentication, rate limiting, and request isolation.
- **`anomalon.com`**: The client-facing frontend. Provides the user interface, session management, interactive proof trees, and real-time execution dashboards.

---

## 6. Verification and Reference Commands

```powershell
# 1. Verify absorbed provider adapters under Woland
py -3.12 -m pytest omega_engine_woland/tests/providers/ -v

# 2. Verify PFP model communication and budget ledger
py -3.12 -m pytest omega_engine_woland/tests/test_teamwork_pfp.py -v

# 3. Verify sovereign Rust crates compile and pass tests
cargo test -p omega_solvers -p omega_contracts -p omega_workflows_agents_skills

# 4. Verify Woland turn stepper and CLI entrypoint
py -3.12 -m omega_engine_woland.entrypoints.cli --help
```
