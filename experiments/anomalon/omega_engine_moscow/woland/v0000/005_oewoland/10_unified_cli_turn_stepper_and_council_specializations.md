# 10. Unified CLI Turn-Stepper & Council Specializations

**Bounded Context:** `omega_engine_woland`  
**Location:** `omega_engine_education/documentation/120_the_woland_retinue_swarm/10_unified_cli_turn_stepper_and_council_specializations.md`  
**Status:** Canonical Architectural Specification  
**AuthorityEffect:** `None` (Terminal gate verdicts are proposals; minting authority resides with human operators)  

---

## 1. Executive Summary & Purpose

The `omega_engine_woland` bounded context provides a sovereign execution engine that orchestrates multi-agent adversarial dialectic bouts. To prevent fractured operational interfaces and unprincipled swarm proliferation, Woland unifies all execution workflows under a single turn-stepper command-line interface ([`entrypoints/cli.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/entrypoints/cli.py)).

Under the governing directive **`RULE_WOLAND_BASE_SWARM_SPECIALIZATION_001`**, all task-specific agent teams operate as narrowing-only specializations of the base Woland runtime (`OmegaEngineWolandSwarm`). Council workflows (Techne, Episteme, Councils, Product, Thanatos) map their specialized personas directly into Bulgakovian Retinue seats without creating redundant swarm codebases.

---

## 2. Unified CLI Command Architecture

The turn-stepper CLI exposes seven primary commands:

```mermaid
flowchart TD
    CLI["entrypoints/cli.py"]
    
    CLI --> RB["run-bout<br/>(Standard 7-Act Dialectic Bout)"]
    CLI --> SD["software-dev<br/>(Techne Council Bout)"]
    CLI --> RP["research-paper<br/>(Episteme Council Bout)"]
    CLI --> GC["governing-councils<br/>(Councils Deliberation Bout)"]
    CLI --> PM["product-mgmt<br/>(Product Office Bout)"]
    CLI --> TH["thanatos<br/>(Defensive Security Bout)"]
    CLI --> PR["persist-run<br/>(External Ingress Sealer)"]

    RB --> SB["StructureBench Quad Bundle<br/>(receipt.json, novella.md, dda_actions.jsonl, summary.json)"]
    SD --> SB
    RP --> SB
    GC --> SB
    PM --> SB
    TH --> SB
    PR --> SB
```

### 2.1 Standard 7-Act Bout (`run-bout`)
Executes an end-to-end dialectic bout across Acts I through VII:
```powershell
py -3.12 -m omega_engine_woland.entrypoints.cli run-bout `
  --objective "Verify discrete 4D Bianchi identity on candidate cochain" `
  --fixture
```
- **Inputs:** Objective string $p$, optional target output directory, optional model name, and `--fixture` flag for zero-cost hermetic execution.
- **Outputs:** StructureBench quad bundle persisted under `_intelligence/_woland/runs/<run_key>/`.
- **DDC Trace:** Discrete Deformation Algebra actions recorded in `dda_actions.jsonl`.

### 2.2 Specialized Council Bouts

Each specialized bout maps domain-specific council roles into the 7-Act Retinue structure:

| Command | Council Domain | Use Case Implementation | Key Retinue Seat Mappings |
|---|---|---|---|
| **`software-dev`** | Techne Council | [`software_dev_bout_use_case.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/software_dev_bout_use_case.py) | **Koroviev:** Adversarial code inspector (`techne-code-soviet-inspector`).<br/>**Begemot:** Orthogonal gauge-break solver.<br/>**Azazello:** Fail-closed contract certifier. |
| **`research-paper`** | Episteme Council | [`use_cases/research/`](https://github.com/dbccpage/anomalon/tree/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/research) | **Master:** 8-stage paper loop orchestrator.<br/>**Margarita:** Epistemic evaluator & candidate freeze gate. |
| **`governing-councils`** | Lead Councils | [`governing_councils_bout_use_case.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/governing_councils_bout_use_case.py) | **Procurator Protocol:** Deliberative quorum evaluation with social graph echo-chamber auditing. |
| **`product-mgmt`** | Product Planning | [`product_mgmt_bout_use_case.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/product_mgmt_bout_use_case.py) | **Voland:** Epic & saga decomposition with strict Definition of Done verification. |
| **`thanatos`** | Defensive Security | [`thanatos_bout_use_case.py`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/thanatos_bout_use_case.py) | **Abadonna:** Truth firewalls, anti-dime filtration, and isolation breach containment. |

Example invocation for a Software Development bout:
```powershell
py -3.12 -m omega_engine_woland.entrypoints.cli software-dev `
  --objective "Refactor cochain boundary contract to exact rational representation" `
  --fixture
```

### 2.3 Persisting Externally Authored Runs (`persist-run`)
When an agent or external pipeline generates a novella, DDC trace, and summary independently, `persist-run` validates and seals the artifacts into the canonical repository root:
```powershell
py -3.12 -m omega_engine_woland.entrypoints.cli persist-run `
  --objective "p" `
  --novella path/to/novella.md `
  --dda-actions path/to/dda_actions.jsonl `
  --summary path/to/summary.json `
  --verdict PASS_TO_MASTER
```

---

## 3. Multi-Round Critique Loop & Diff Oracle

When a prompt objective requires iterative code generation, AST linting, and falsifying test suites, Woland invokes [`MultiRoundCritiqueService`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/multi_round_critique_service.py) coupled with an external [`DiffOracleCandidateChecker`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/infrastructure/diff_oracle.py).

```mermaid
sequenceDiagram
    participant Caller
    participant Service as MultiRoundCritiqueService
    participant Proposer as Model Port (Symbol Game)
    participant Oracle as DiffOracleCandidateChecker
    participant Retinue as Retinue Critique Seats
    participant Store as Quad Bundle Persistence

    Caller->>Service: execute_critique_loop(objective, base_file, test_file)
    loop Up to max_rounds (default: 3)
        Service->>Proposer: Generate candidate diff / code patch
        Proposer-->>Service: Candidate text
        Service->>Oracle: check_candidate(candidate, workspace, test_file)
        Oracle-->>Service: CandidateCheckReceipt (AST status, pytest status)
        alt Oracle reports PASS
            Service->>Retinue: Act V / VII terminal crystallization
            Retinue-->>Service: Verdict (PASS_TO_MASTER)
            Service->>Store: Persist quad bundle
            Service-->>Caller: Result.ok(Outcome: PASS_TO_MASTER)
        else Oracle reports FAIL / REFUSAL
            Service->>Retinue: Formulate dialectical critique & defect witness
            Retinue-->>Service: Critique feedback prompt
        end
    end
    opt Max rounds exceeded without pass
        Service->>Store: Persist terminal REFUSE / OPEN_RESIDUAL
        Service-->>Caller: Result.ok(Outcome: REFUSE)
    end
```

### Invariants:
1. **Zero Raw Subprocess Escapes:** All pytest and AST executions run within isolated temporary workspace directories allocated via `basetemp`.
2. **Reverse Write Order:** Run artifacts are written in strict reverse dependency order (`novella.md` $\to$ `dda_actions.jsonl` $\to$ `summary.json` $\to$ `receipt.json`).
3. **No Float Leakage:** Verification scores and cochain residuals are represented as exact integers or rationals.

---

## 4. Deterministic Replay & Evidence Auditing

Any completed Woland run can be replayed and audited offline without network connectivity or model API expenditure using [`verify_bout_replay`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/replay.py):

```python
from pathlib import Path
from omega_engine_woland.replay import verify_bout_replay

# Re-verifies prompt hashes, diffs, oracle receipts, and cryptographic seals
result = verify_bout_replay(Path("_intelligence/_woland/runs/task_software_dev_001/"))
assert result.is_ok
```

Replay validation enforces that:
- Every prompt hash in `novella.md` matches the input objective and intermediate prompts.
- All candidate unified diffs apply cleanly against the designated base files.
- Diff oracle receipts match the re-executed test and AST results byte-for-byte.
- The sealed SHA-256 digests in `receipt.json` tie out with the on-disk artifacts.

---

## 5. Claim Discipline & Epistemic Boundaries

1. **What this document supports:**
   - Supports the operational command structure and usage patterns of `entrypoints/cli.py` across standard and specialized council bouts.
   - Supports the interaction protocol between `MultiRoundCritiqueService` and `DiffOracleCandidateChecker`.
   - Supports deterministic offline replay verification procedures for StructureBench quad bundles.

2. **What this document does not support:**
   - Does not support that passing an AST or test oracle in a boutique sandbox demonstrates correctness across unstated edge cases.
   - Does not support that multi-agent consensus among Retinue personas establishes mathematical validity without an external sovereign verifier.

3. **Narrowest defensible claim:**
   - The Woland CLI turn-stepper orchestrates 7-act bouts and specialized council workloads while enforcing reverse write order quad-bundle persistence and offline replay verification.

4. **Next test needed:**
   - Author an integration test verifying end-to-end replay fidelity of an externally persisted multi-round software development bout with multiple failed candidate rounds prior to acceptance.
