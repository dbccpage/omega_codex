# Prompt hierarchy preflight contracts

The Prompt Hierarchy bounded context owns prompt addresses, gate declarations,
and diagnostic preflight outcomes. OEEIS owns antibody admission. OEWAS owns
procedural anti-op implementations. Rust owns SBE and Symbol Game computation
and native verification; proof checking belongs to the proof toolchain.

This refactor keeps one domain folder with cohesive files named for their
concepts. The former `models`, `parser`, and `evaluator` modules remain import
compatibility facades. They do not own duplicate implementations.

## Domain roles

| Concept | Role and responsibility |
| --- | --- |
| `PromptUri` | Value object; canonical address and components must agree. |
| `AntiOpBinding`, `AntibodyBinding`, `ImmuneFenceBinding`, `OperadPromptBinding` | Immutable declaration value objects; no admission or execution authority. |
| `PromptTreeNode` | Immutable declaration snapshot identified by a URI; no lifecycle or transactional consistency boundary is modeled. It is not an aggregate root. |
| `PromptGateReceipt`, `DerivationMapOperadReport` | Diagnostic outcome value objects with consistent status and refusal evidence. |
| `PromptHierarchyParser` | Pure mapper from decoded external data to validated declarations. |
| `PromptGateEvaluator`, `OperadDofEvaluator`, `DerivationMapCollector` | Pure domain services; inspect inputs and return preflight outcomes. They are not controllers or entities. |

No aggregate is introduced: these objects do not coordinate persistent entity
changes or implement a transaction boundary. Controllers belong at the external
entry boundary; filesystem loading remains in infrastructure.

## Invariants

| ID | Enforced rule |
| --- | --- |
| PH-URI-01 | The entire URI matches the grammar; direct construction cannot disagree with its raw spelling. |
| PH-PARSE-01 | A present malformed gate declaration is rejected, never silently converted into an absent gate. Typed fields are not coerced from arbitrary values. |
| PH-BIND-01 / PH-SOURCE-01 | The complete ordered source-slot map matches the operation signature. Every declared source slot is present and non-null in the payload. Nullary operations remain valid. |
| PH-BIND-02 | Constructor inputs are copied and normalized; caller aliases cannot mutate an admitted binding's slot map or nested declaration sequences. |
| PH-EVIDENCE-01 | Candidate `slot_pins` and matching candidate witness fields do not establish their own trusted references. Required checks also compare against separately supplied references. Null and empty equality or boundary witnesses cannot satisfy a check. Numeric zero may be meaningful. |
| PH-RECEIPT-01 | PASS has zero outstanding checks and no refusal evidence. REFUSED has a nonempty code and message. Authority remains `None`. |
| PH-COLLECT-01 | Conflicting declarations of an operation ID produce a REFUSED report instead of escaping as an operation-registration exception. |

## Calling API and evidence provenance

`evaluate_prompt_gates` and `evaluate_operad_dof_locks` accept keyword-only
`trusted_slot_pins` and `trusted_witnesses`. The derivation-map collector accepts
`trusted_slot_pins_by_uri` and `trusted_witnesses_by_uri`. The application gate
function forwards these references. Omitting a reference required by the binding
fails closed with `DOF_TRUSTED_PINS_REQUIRED` or
`DOF_TRUSTED_WITNESS_REQUIRED`. Required pins also require an explicit integer
`free_parameter_count` equal to zero.

The caller must obtain these references independently of candidate-controlled
data. The API cannot establish provenance by naming an argument `trusted`.
Production verification must validate and bind a native receipt to the request,
inputs, and implementation before supplying its reference values.

The existing relational diagnostic workflows detach references from their
host-generated baseline before applying candidate overrides. This prevents
overrides from replacing both the candidate and its expected answer. It checks
agreement with that baseline; it does not independently verify the mathematics
or execute Rust or Lean. The existing Python diagnostic calculations and
source-text inspection are not promoted to authoritative verification by this
change. Replacing them with executed Rust receipts is separate work.

## Compatibility and limits

The gate receipt schema remains `omega.prompt_hierarchy.gate_receipt.v1`, with
the same fields and refusal payloads for existing failing conditions. Existing
import paths continue to refer to the same classes and functions. New trust
arguments and stricter constructor/parser validation are intentional Python API
changes. Invalid declarations raise `ValueError`; evaluation failures return
REFUSED diagnostic outcomes. Canonical Result migration is outside this change.

The legacy `residual_degrees_of_freedom` field counts outstanding declared
checks. Zero does not establish a mathematical dimension, complete derivation,
theorem, native execution, or permission to execute. A PASS is scoped to the
declared preflight checks and the supplied reference evidence.

## Validation record

Checks were run on a focused snapshot based on
`b6a7c7c634ac39cdaf57fab79fd5a9baa3ec9870`, with the relevant fixtures and
referenced Rust sources fetched unchanged. Repository-wide conftest/config
loading was disabled for the isolated test runs.

```sh
python -m pytest -c /dev/null --noconftest -q omega_engine_operads/tests/unit/test_prompt_hierarchy_invariants.py
# 47 passed
python -m pytest -c /dev/null --noconftest -q omega_engine_operads/tests/unit/test_pfp_operad_dof_and_qm_antibodies.py -k 'not workflow and not genesis_relational_derivation_refuses and not stage5_to_7'
# 8 passed, 7 deselected
python -m pytest -c /dev/null --noconftest -q omega_engine_operads/tests/architecture/test_clean_architecture_ast_boundaries.py -k 'domain_layer or application_layer or relative or cross_context_imports'
# 9 passed, 1 deselected; covers files present in this focused snapshot
python -m ruff check omega_engine_operads/domain/prompt_hierarchy omega_engine_operads/application/prompt_gates.py omega_engine_operads/infrastructure/prompt_hierarchy/genesis_relational_derivation.py omega_engine_operads/tests/unit/test_prompt_hierarchy_invariants.py omega_engine_operads/tests/unit/test_pfp_operad_dof_and_qm_antibodies.py
# All checks passed
python -m compileall -q omega_engine_operads/domain/prompt_hierarchy omega_engine_operads/application/prompt_gates.py omega_engine_operads/infrastructure/prompt_hierarchy/genesis_relational_derivation.py
# Exit 0
```

The complete `test_pfp_operad_dof_and_qm_antibodies.py` run produced eight
passes and seven failures: all seven fail when reading
`lean4/quantum_mechanics/CoupledRelationalProjectors.lean`. That file is absent
from the pinned main revision (confirmed through the repository directory API).
No replacement proof or bypass was added. Full workflow, repository-wide,
Rust execution, and Lean compilation validation remain outstanding.
