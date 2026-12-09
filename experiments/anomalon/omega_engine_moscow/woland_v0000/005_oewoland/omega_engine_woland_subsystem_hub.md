---
documentation_contract: symbol-game-documentation/v1
title: "omega_engine_woland: Woland Retinue Swarm, Dialectic Bouts & StructureBench"
kind: documentation-hub
audience:
  - engineers
  - researchers
  - coding-agents
status: active
maturity: production
claim_status: source-grounded
authority_effect: "None"
source_paths:
  - omega_engine_woland
  - omega_engine_woland/domain
  - omega_engine_woland/use_cases/base_swarm
  - omega_engine_woland/use_cases/teamwork.py
  - omega_engine_woland/entrypoints/cli.py
prerequisites:
  - README.md
aliases: []
related:
  - README.md
  - 13_shared_teamwork_and_base_swarm_runtime.md
last_verified: 2026-10-11
---

# omega_engine_woland: Woland Retinue Swarm, Dialectic Bouts & StructureBench

**AuthorityEffect:** None.

## 1. Executive Scope & Architectural Role

The `omega_engine_woland` package implements the dialectical prosecution and stress-testing architecture of the Woland Retinue Swarm. Inspired by Bulgakovian dramatic dialectics, it orchestrates 7-Act dialectical bouts where specialized agent personas (Woland, Koroviev, Begemot, Azazello) interrogate candidate code and mathematical models, emitting lossless visual receipts via StructureBench.

It serves as the repository-wide Single Point of Entry (SPOE) for swarms (except `omega-paper-review-swarm`), hosting the shared teamwork coordinator and the sovereign base swarm class (`OmegaEngineWolandSwarm`) from which all domain-specific swarms narrow.

- **Domain Scope:** Woland dialectical prosecution swarm, Act I-VII dialectic bout execution, shared teamwork coordination, base swarm specialization, and StructureBench rendering.
- **Primary Source Anchor:** [`omega_engine_woland`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland)

---

## 2. Key Subsystems & Core Paths

| Subsystem / Path | Architectural Responsibility |
|---|---|
| **`use_cases/base_swarm/`** | Sovereign `OmegaEngineWolandSwarm` base class with narrowing-only specializations (`specializations.py`) and dual-gate pre-dispatch/pre-seal screening. |
| **`use_cases/teamwork.py`** | Shared host/Python build, review, and repair coordinator (`TeamworkObservation`, `TeamworkContinuation`, `TaskCheck`). |
| **`entrypoints/cli.py`** | Unified turn-stepper CLI (`run-bout`, `software-dev`, `research-paper`, `governing-councils`, `product-mgmt`, `thanatos`, `persist-run`, `teamwork`). |
| **`entrypoints/teamwork_cli.py`** | Teamwork CLI commands (`start`, `submit`, `persist`, `intake`, `learn`, `recheck`, `digest`, `resume`). |
| **`runtime.py`** | Dialectical bout execution runtime managing actor turns, gauge breaks, and dialogue trees. |
| **`program_profiles/`** | Persona specifications, rhetorical strategies, and dialectical operator definitions. |
| **`render/`** | StructureBench rendering pipeline outputting lossless ASCII and visual Markdown diagrams. |
| **`domain/`** | Dialectical bout state models, polarity vectors, conviction metrics, and estate connection receipts. |

---

## 3. Governing Architectural Invariants

- **Clean Architecture Seam:** Character lore is isolated within Woland program profiles; core algorithms and base swarm mechanics remain pure.
- **Base Swarm Invariant (`RULE_WOLAND_BASE_SWARM_001`):** All swarms specialize `OmegaEngineWolandSwarm` with narrowing-only contracts; estate connections are declared only from observed effects; model access routes strictly through Symbol Game turn packets.
- **Act Structure Totality:** Formal dialectic bouts must progress through declared Acts (I through VII) without skipped gates.
- **Non-Destructive Elenchus:** Interrogation bouts stress-test assumptions without mutating candidate code directly.
- **Reverse Write Order Protocol:** Run artifacts are persisted under `_ic/darpa/woland/runs/<task_key>/` in strict sequence: `novella.md` $\to$ `dda_actions.jsonl` $\to$ `ddc.jsonl` $\to$ `summary.json` $\to$ `receipt.json`.

---

## 4. Claim Hygiene Quadrant

```text
====================================================================================================
CLAIM HYGIENE QUADRANT: OMEGA_ENGINE_WOLAND
====================================================================================================
1. What this module supports:
   - Adversarial dialectical code reviews, 7-act bout orchestration, and StructureBench visual rendering.
   - Shared host/Python teamwork coordination and base swarm specialization.
   - Fail-closed regression refusal against cemetery headstones and active antibodies.

2. What this module does NOT support:
   - Superstitious mysticism, unauthorized code deletion, or unconstrained persona drift.
   - Sovereign authority minting from model consensus or persona agreement alone.

3. The narrowest defensible claim:
   - omega_engine_woland executes structured adversarial dialectical reviews across defined persona profiles
     and provides deterministic multi-agent teamwork coordination via typed port interfaces.

4. The next test needed:
   - Run Woland dialectical and teamwork test suites under omega_engine_woland/tests/.
====================================================================================================
```
