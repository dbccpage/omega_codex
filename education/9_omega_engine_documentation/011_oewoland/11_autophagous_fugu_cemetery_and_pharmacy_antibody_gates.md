# 11. Autophagous "Fugu" Cemetery & Pharmacy Antibody Gates

**Bounded Context:** `omega_engine_woland`  
**Location:** `omega_engine_education/documentation/120_the_woland_retinue_swarm/11_autophagous_fugu_cemetery_and_pharmacy_antibody_gates.md`  
**Status:** Canonical Architectural Specification  
**AuthorityEffect:** `None` (Gate decisions are mechanical refusals; authority remains strictly bounded)  

---

## 1. The Autophagous "Fugu" Paradigm

In traditional evolutionary or multi-agent search architectures, rejected candidates, syntax errors, and hallucinated paths are discarded into oblivion. This discard pattern causes recurring regression loops where subsequent generations or independent agents re-explore previously falsified hypothesis spaces.

Under the **Autophagous "Fugu" Paradigm**, the swarm feeds on its own operational remnants (intelligence, failure traces, and buried casualties). Every failed candidate or invalid mutation is:
1. Formatted as an immutable, typed headstone record (`CemeteryHeadstoneV1`).
2. Buried permanently in the local filesystem cemetery (`_intelligence/_woland/cemetery/`).
3. Farmed into negative-selection antibodies within the epistemic pharmacy (`PharmacySeeder`).
4. Re-loaded into subsequent agent bouts to mechanically refuse identical regressions before computation is expended.

```mermaid
flowchart TD
    subgraph BoutGeneration1 ["Generation g = 1 (Bout)"]
        PROP1["Candidate Generation<br/>(Seat Turns / Mutation)"]
        ACT4_1["Act IV Sandbox Gate<br/>(Compiler / Linter / Test Oracle)"]
        FAIL1["Oracle Failure Witness<br/>(Syntax error, contract breach, etc.)"]
        
        PROP1 --> ACT4_1
        ACT4_1 -->|Fails Oracle| FAIL1
    end

    subgraph AutophagousMetabolism ["Autophagous Metabolism Engine"]
        CEM_DEPOSIT["Cemetery Adapter<br/>Deposit Headstone"]
        PHARM_SEED["Pharmacy Seeder<br/>Synthesize Antibody"]
        CEM_STORE[("Cemetery Store<br/>_intelligence/_woland/cemetery/*.headstone.json")]
        PHARM_STORE[("Active Pharmacy Repertoire<br/>Antibody Patterns")]

        FAIL1 --> CEM_DEPOSIT
        CEM_DEPOSIT --> CEM_STORE
        FAIL1 --> PHARM_SEED
        PHARM_SEED --> PHARM_STORE
    end

    subgraph BoutGeneration2 ["Generation g = 2 (Subsequent Bout)"]
        PROP2["Candidate Generation<br/>(Mutated or Recurring Candidate)"]
        PRE_GATE["Act IV Pre-Execution Screen<br/>(execute_act4_sandbox_verification)"]
        BLOCK_CEM["REGRESSION_AGAINST_CEMETERY_REFUSED<br/>(Matches Buried Casualty)"]
        BLOCK_AB["REGRESSION_AGAINST_ANTIBODY_REFUSED<br/>(Matches Active Antibody)"]
        EXEC_OK["Pass to Seat Turns & Oracles"]

        CEM_STORE -.->|State Reload| PRE_GATE
        PHARM_STORE -.->|Repertoire Ingestion| PRE_GATE

        PROP2 --> PRE_GATE
        PRE_GATE -->|Cemetery Match| BLOCK_CEM
        PRE_GATE -->|Antibody Match| BLOCK_AB
        PRE_GATE -->|Clean| EXEC_OK
    end
```

---

## 2. State-Reloading Cemetery Architecture

The cemetery is managed by [`FileCemeteryAdapter`](../../../omega_engine_woland/stage/infrastructure/default_adapters.py) in `omega_engine_woland/stage`.

To allow independent processes and subsequent evolutionary generations to immediately recognize past casualties without shared in-memory state, `FileCemeteryAdapter` provides dynamic filesystem state reloading:

```python
class FileCemeteryAdapter:
    def __init__(self, cemetery_dir: Path | str) -> None:
        self.cemetery_dir = Path(cemetery_dir)
        self.cemetery_dir.mkdir(parents=True, exist_ok=True)
        self._headstones: dict[str, CemeteryHeadstoneV1] = {}
        self._load_state()

    def _load_state(self) -> None:
        """Reload all *.headstone.json artifacts from disk."""
        for path in self.cemetery_dir.glob("*.headstone.json"):
            # Load and index by casualty_id
            ...

    def load_headstones(self) -> Result[tuple[CemeteryHeadstoneV1, ...], Refusal]:
        """Expose immutable tuple of all buried casualties."""
        self._load_state()
        return Result.ok(tuple(self._headstones.values()))
```

Each headstone records:
- `casualty_id`: SHA-256 digest of the falsified candidate content.
- `failure_mode`: Typed error classification (e.g., `SYNTAX_ERROR`, `AST_IMPORT_VIOLATION`, `TEST_ASSERTION_FAILURE`).
- `witness_summary`: Exact error string, traceback, or cochain residual defect.
- `interred_at_utc`: ISO 8601 timestamp of interment.

---

## 3. Act IV Sandbox Pre-Execution Screening

The core enforcement point lives in [`execute_act4_sandbox_verification`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/omega_engine_woland/use_cases/act_helpers.py).

Before any seat turns are called or any subprocesses are launched in the sandbox, the candidate payload is screened against both the cemetery and the active pharmacy antibodies:

```python
# 1. Screen against buried cemetery casualties
cemetery_refusal = _check_cemetery_regression(
    candidate_content=candidate_payload,
    cemetery_adapter=cemetery_adapter,
    ablation_flags=ablation_flags,
)
if cemetery_refusal is not None:
    return Result.err(cemetery_refusal)

# 2. Screen against active pharmacy antibodies
antibody_refusal = _check_antibody_regression(
    candidate_content=candidate_payload,
    pharmacy_adapter=pharmacy_adapter,
    ablation_flags=ablation_flags,
)
if antibody_refusal is not None:
    return Result.err(antibody_refusal)
```

### 3.1 Refusal Semantics
- **`REGRESSION_AGAINST_CEMETERY_REFUSED`**:
  Raised when the candidate payload matches the exact content or defect string of an interred headstone.
- **`REGRESSION_AGAINST_ANTIBODY_REFUSED`**:
  Raised when the candidate payload matches an active antibody pattern or structural lint template (e.g., raw network sockets, circular module imports, Clean Architecture inward boundary violations).

### 3.2 Ablation & Sensitivity Fences
To support controlled ablation studies and benchmark sensitivity without modifying production gate logic, the gate inspects `ablation_flags`:
```python
if ablation_flags and ablation_flags.get("no_cemetery_defense", False):
    # Bypass screening to permit measurement of regression incidence under raw conditions
    return None
```

---

## 4. Verification & Integration Testing

The autophagous closed-loop mechanism is tested in [`omega_engine_prompt_civilization/tests/integration/test_fugu_cemetery_blocking_loop.py`](../../../omega_engine_prompt_civilization/tests/integration/test_fugu_cemetery_blocking_loop.py).

The test suite validates four canonical invariants:
1. **Generational Inter-Bout Blocking ($g=1 \to g=2$):** A candidate that fails in generation $1$ is deposited in the cemetery; generation $2$ attempts to evaluate the same candidate and is immediately refused with `REGRESSION_AGAINST_CEMETERY_REFUSED`.
2. **Antibody Pattern Matching:** A candidate containing a prohibited structural pattern is blocked with `REGRESSION_AGAINST_ANTIBODY_REFUSED`.
3. **Clean Candidate Admission:** A candidate that does not match any cemetery headstone or antibody passes through to seat execution without obstruction.
4. **Controlled Ablation:** Setting `ablation_flags={"no_cemetery_defense": True}` disables the gate, allowing the test to verify that the failure mode would otherwise recur in the execution sandbox.

---

## 5. Claim Discipline & Epistemic Boundaries

1. **What this document supports:**
   - Supports the design, data contracts, and implementation of the autophagous cemetery and antibody gate within Woland Act IV sandbox verification.
   - Supports that exact-match and regex-match failure patterns recorded in local cemetery stores are refused prior to seat execution under the declared test harnesses.

2. **What this document does not support:**
   - Does not support that string-based or regex-based cemetery screening detects semantically rephrased or obfuscated regressions.
   - Does not support that an antibody repertoire is complete or provides unconditional security against adversarial prompts.

3. **Narrowest defensible claim:**
   - Within this local environment, the Act IV screening routines detect and refuse candidates matching previously buried cemetery casualties and active antibody templates before executing seat turns or external test suites.

4. **Next test needed:**
   - Author a semantic embedding distance or AST-hash abstraction test to measure cemetery gate resilience against trivial variable-renaming transformations.
