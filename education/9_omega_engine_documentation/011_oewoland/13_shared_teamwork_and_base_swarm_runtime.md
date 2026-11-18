# 13. Shared Teamwork Coordinator, Base Swarm Runtime & Woland Skills Ecosystem

**Bounded Context:** `omega_engine_woland`  
**Location:** [`omega_engine_education/documentation/011_oewoland/13_shared_teamwork_and_base_swarm_runtime.md`](13_shared_teamwork_and_base_swarm_runtime.md)  
**Status:** Canonical Architectural Specification  
**AuthorityEffect:** `None`  
**Governing Workflow:** [`OE-WF-WOLAND-001`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/workflows/woland.md)  
**Governing Invariant:** `RULE_WOLAND_BASE_SWARM_001`  

---

## 1. Executive Summary & Single Point of Entry (SPOE)

The Woland bounded context acts as the repository-wide **Single Point of Entry (SPOE)** for autonomous swarms across software development, research, cognitive operations, teamwork coordination, and developer loops. The sole exception is the dedicated paper review and falsification swarm (`omega-paper-review-swarm` / `rip-papers`), which preserves an independent bounded entrypoint. All other swarm workloads enter through Woland.

Under this architecture:
1. **Host-Agnostic Coordination:** The current IDE host session and Python runners use one shared teamwork coordinator ([`omega_engine_woland/use_cases/teamwork.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/teamwork.py)). The IDE carries out file edits, tool executions, and scoped subagent delegations; the Python backend returns deterministic build, review, and bounded repair actions.
2. **Base Swarm Decoupling:** the city Swarm Runtime ([`omega_engine_woland/stage`](../../../omega_engine_woland/stage/)) provides pure, generic state transitions, scene graph scheduling, and polygraph consensus without domain lore (retired from legacy standalone estate). Woland provides the concrete base swarm (`OmegaEngineWolandSwarm`), which all task-specific agent teams specialize through declared, narrowing-only contracts.
3. **Hermetic Skills Family:** Five specialized agent skills under `.agents/skills/` (`woland`, `woland-claim-audit`, `woland-digests`, `woland-hermetic-task-audit`, `woland-scope-falsifier`) guard execution boundaries, audit evidence scopes, and prevent sycophantic claim drift.

```
                           [ User Request: /woland <objective> ]
                                             │
                                             ▼
                      [ Woland Swarm Single Point of Entry (SPOE) ]
                                             │
      ┌──────────────────────────────────────┼──────────────────────────────────────┐
      ▼                                      ▼                                      ▼
[ Shared Teamwork Backend ]      [ OmegaEngineWolandSwarm ]             [ Woland Skills Suite ]
- use_cases/teamwork.py          - use_cases/base_swarm/                - woland (SPOE CLI)
- TeamworkObservation            - SwarmSpecializationV1                - woland-claim-audit
- TeamworkContinuation           - Pre-Dispatch Anti-Skill Gate         - woland-digests
- Reverse Write Order Protocol   - Pre-Seal Scope Falsifier             - woland-hermetic-task-audit
- _ic/darpa/woland/runs/         - Trace Turn & Antibody Compost        - woland-scope-falsifier
```

---

## 2. Shared Teamwork Coordinator (`use_cases/teamwork.py`)

The teamwork subsystem defines typed contracts for multi-step host-to-backend task progression without requiring direct provider discovery, unmonitored background daemons, or implicit state mutation:

### 2.1 Core Domain Models

| Model | Schema Invariant | Purpose |
|---|---|---|
| **`TeamworkObservation`** | `extra="forbid"`, `frozen=True` | Records an execution observation from a bound worker. Reports actual exit codes, findings, touched artifacts, and check digests. Not an oracle certificate. |
| **`TeamworkContinuation`** | `extra="forbid"`, `frozen=True` | Captures explicit operator or host resumption, enforcing action allowances and tracking open findings across repair cycles. |
| **`TaskCheck`** | `strict=True` exit status | Records a host-executed command observation (e.g., test runner or linter execution) bound to an exact SHA-256 output digest. |
| **`IntelligenceRead`** | Readback binding | Captures non-authoritative readback from historical intelligence sources without conflating discovery with admission. |

### 2.2 CLI Subcommands & Operational Lifecycle

The teamwork CLI ([`entrypoints/teamwork_cli.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/entrypoints/teamwork_cli.py)) unifies session interactions under `py -3.12 -m omega_engine_woland.entrypoints.cli teamwork`:

- **`teamwork start --objective "<request>" --state task.json`**: Initializes a task state container with a unique task key and declared step sequence.
- **`teamwork submit --state task.json --result observation.json`**: Ingests a completed step's observation, evaluates candidate results against the diff oracle, and returns the next pending action.
- **`teamwork persist --state task.json`**: Persists the completed run bundle under `_ic/darpa/woland/runs/<task_key>/` following the Reverse Write Order Protocol:
  $$\text{novella.md} \longrightarrow \text{dda_actions.jsonl} \longrightarrow \text{ddc.jsonl} \longrightarrow \text{summary.json} \longrightarrow \text{receipt.json}$$
- **`teamwork intake` & `teamwork learn`**: Extracts candidate lessons from historical logs or defect reports and binds them into structured lesson contracts.
- **`teamwork recheck` & `teamwork resume`**: Verifies repaired artifacts against regression controls and resumes interrupted multi-turn workflows.

---

## 3. Woland Base Swarm Architecture (`use_cases/base_swarm/`)

In compliance with **`RULE_WOLAND_BASE_SWARM_001`**, all agent swarms in the repository specialize a single base implementation:

### 3.1 Architectural Principles

1. **One Base Swarm Class:** [`OmegaEngineWolandSwarm`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/base_swarm/woland_swarm.py) is the sole base class. Task-specific teams (Techne, Episteme, Councils, Product, Thanatos) define narrowing-only specializations (`SwarmSpecializationV1`).
2. **Zero Adapters in Base:** The base swarm owns zero physical adapters. It receives a `WolandSpineV1` of domain ports from the composition root (`omega_engine_woland.runtime.build_woland_swarm`).
3. **Estate Connections from Observed Effects:** Estate connections (OEEIS, Prompt Civilization, Coda, LGGR) are registered strictly based on verified execution effects, not speculative declarations.
4. **Model Access via Symbol Game:** Direct unmediated LLM calls are prohibited; all model interactions route through typed Symbol Game turn packets (`SgtTurnPort`).

### 3.2 Dual-Gate Enforcement: PRE_DISPATCH and PRE_SEAL

```mermaid
sequenceDiagram
    autonumber
    participant Host as Host Session / IDE
    participant Swarm as OmegaEngineWolandSwarm
    participant PreGate as Pre-Dispatch Anti-Skill Gate
    participant Circuit as 7-Act Dialectic Circuit
    participant PostGate as Pre-Seal Scope Falsifier
    participant Sinks as SGT / OEEIS / Genealogy Sinks

    Host->>Swarm: execute_deliberation(request)
    Swarm->>PreGate: require_pre_dispatch_clear(instruction)
    alt Anti-Skill Detected
        PreGate-->>Swarm: Refusal (HOLD / REFUSE)
        Swarm-->>Host: Refused Deliberation (Zero model dispatch)
    else CLEAR
        PreGate-->>Swarm: Ok(CLEAR)
        Swarm->>Circuit: run_bout(request)
        Circuit-->>Swarm: BoutOutcomeV1
        Swarm->>PostGate: verify_scope(claim_scope, evidence_scope)
        alt Claim Exceeds Evidence
            PostGate-->>Swarm: Refusal (CLAIM_SCOPE_EXCEEDS_EVIDENCE)
            Swarm->>Sinks: compost_blocker_antibody()
            Swarm-->>Host: Refused Deliberation (Preserves outcome bytes)
        else Scope Valid
            PostGate-->>Swarm: Ok(CLEAR)
            Swarm->>Sinks: emit_trace_turn() + record_genealogy()
            Swarm-->>Host: Completed Deliberation
        end
    end
```

---

## 4. The Five Woland Skills Suite

| Skill Name | Canonical Path | Primary Contract / Responsibility |
|---|---|---|
| **`woland`** | [`.agents/skills/woland/SKILL.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/skills/woland/SKILL.md) | Single Point of Entry (SPOE) for natural language user requests (`/woland <request>`). Selects Retinue lenses, drives the shared teamwork coordinator, and invokes post-run AutoP learning. |
| **`woland-claim-audit`** | [`.agents/skills/woland-claim-audit/SKILL.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/skills/woland-claim-audit/SKILL.md) | Audits a typed claim subject against declared evidence scope using the replayed Woland scope falsifier (`omega_engine_operads/catalog/contracts/v1/woland_claim_audit.json`). |
| **`woland-digests`** | [`.agents/skills/woland-digests/SKILL.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/skills/woland-digests/SKILL.md) | Ingests old files, reports, and intelligence; derives concrete failure causes and corrections; and applies HIGH-confidence improvements to existing code and skills (`/woland-digests <paths>`). |
| **`woland-hermetic-task-audit`** | [`.agents/skills/woland-hermetic-task-audit/SKILL.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/skills/woland-hermetic-task-audit/SKILL.md) | Audits run bundles under `_ic/darpa/woland/runs/` enforcing zero evidence borrowing across tasks, verified test counts $> 0$, and strict schema validation without silent scalar coercion. |
| **`woland-scope-falsifier`** | [`.agents/skills/woland-scope-falsifier/SKILL.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/skills/woland-scope-falsifier/SKILL.md) | Pre-seal anti-skill executing the `NOT_SUBSET_FIELDS` predicate to detect whether claimed scope elements lack declared evidence backing before sealing receipts. |

---

## 5. Four Operating Modes

1. **Default Interactive IDE Session:** Routine engineering tasks run in the current session with zero provider costs. The IDE reads files, executes shell commands, runs tests, and applies code changes.
2. **OpenRouter Text Driver:** Invoked via `teamwork run --executor openrouter`. Uses the shared coordinator with strict financial caps and model selection for automated text drafting without local code execution.
3. **Paid Native Circuit (`run-live`):** Invoked via `/woland run-live <arguments>`. Engages the compiled Rust/Python cryptographic circuit with signed configuration, strict spending limits, and multi-host parity checks.
4. **Research Mode (WF_RESEARCH_PFP):** Invoked via `/research` or `/deep-research`. Executes the 9-stage research loop (Explore $\to$ Hypothesize $\to$ Formalize $\to$ Verify $\to$ Falsify $\to$ Compact $\to$ Recheck $\to$ Review $\to$ Land) with non-resettable budget envelopes.

> **Status at `201dc8d` (2026-10-15).** The `/research` and `/deep-research`
> skills named in item 4 do not exist. The research profiles in
> `omega_engine_woland/use_cases/base_swarm/specializations.py:39,81` require
> them, so `omega_engine_woland/tests/spine/test_swarm_specialization_gate.py`
> fails 2 of 23. The research stage routes are strings, not OEWAS op ids; the
> binding is workstream I3 of
> [EPIC-OE-OEWAS-012](https://github.com/dbccpage/the_symbol_game/blob/82eab88b4b7ec3cd88367796971b3cda174ef0d5/omega_engine_ppo/plans/epics/oewas/epic_oe_oewas_012_woland_operad_binding_and_management_ladder_pilot_plan.md).

---

## 6. Applied Learning & Post-Run Hooks

Upon completion, partial execution, or failure of an outer `/woland` or `/woland-digests` invocation:
1. **AutoP Invocation:** The host triggers [`/auto-oe-autop`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/skills/auto-oe-autop/SKILL.md).
2. **Single-Pass Auto-Learn:** AutoP invokes [`/auto-learn`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/skills/auto-learn/SKILL.md) exactly once.
3. **Concrete Derivation:** Lessons must derive from concrete, observed obstructions or test failures. Speculative lesson generation is strictly prohibited.
4. **Deduplication:** Findings are deduplicated against existing rule, skill, and pattern owners.
5. **No Infinite Recursion:** Learning edits and their post-edit rechecks never trigger recursive finish hooks.

---

## 7. Claim Hygiene Summary

```text
====================================================================================================
CLAIM HYGIENE QUADRANT: WOLAND SHARED TEAMWORK & BASE SWARM
====================================================================================================
1. WHAT IT SUPPORTS:
   - Coordinated multi-agent teamwork via a shared host/Python backend (use_cases/teamwork.py).
   - Base swarm specialization (OmegaEngineWolandSwarm) with narrowing-only contracts.
   - Dual-gate pre-dispatch anti-skill and pre-seal scope verification.
   - Hermetic persistence of quad-artifact run bundles under _ic/darpa/woland/runs/.

2. WHAT IT DOES NOT SUPPORT:
   - Does not support model self-certification or autonomous authority minting.
   - Does not claim that persona consensus or multi-agent agreement establishes mathematical truth.
   - Does not permit unmonitored provider access or silent credit spend.

3. NARROWEST DEFENSIBLE CLAIM:
   - omega_engine_woland provides a deterministic, port-mediated multi-agent coordination runtime
     governed by fail-closed contract gates and reproducible receipt persistence.

4. NEXT TEST NEEDED:
   - Execute pytest suites: test_teamwork.py, test_teamwork_cli.py, and spine/test_swarm_specialization_gate.py
     (test_base_swarm_specialization.py does not exist at 201dc8d).
====================================================================================================
```
