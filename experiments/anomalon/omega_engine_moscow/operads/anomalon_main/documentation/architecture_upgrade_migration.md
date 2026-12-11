# OEOP architecture and API migration

This change belongs to the OEOP composition bounded context. Operations owns the
shared Result algebra and package synchronization. Woland and the Epistemic
Immune System retain execution and screening ownership; their adapters translate
across those boundaries. No new aggregate framework or directory hierarchy is
introduced.

## Ownership, aggregates and executable invariants

| Owner / role | Aggregate boundary | Invariants |
| --- | --- | --- |
| `domain/operad` / domain | `ColouredOperad`, its ordered signatures and agent slices | `OEOP-ARCH-01`: each production class has one defining file; `OEOP-OPERAD-01`: refused mutations preserve the aggregate; `OEOP-OPERAD-02`: finite ordered single-consumer composition only. |
| `domain/entities` / domain | `SkillDocumentV3` owns source operands and declared operations | `OEOP-CUSTODY-01`: source declarations and ordered evidence framing retain explicit owners. |
| `domain/anti_skills` / domain | `VerifiedAntiSkillRegistryV1` and bound activation profiles | `OEOP-CUSTODY-02`: current implementation manifests cover extracted predicates, evaluators, helpers and executed package initializers; historical receipts retain their historical binding. |
| `domain/ddc_execution` / domain | one registered trace and its operation outcomes | `OEOP-TRACE-01`: issued identity never inferred from absent files; `OEOP-TRACE-02`: published decisions complete forward; `OEOP-TRACE-03`: one grant consumption, retained operation outcome; `OEOP-TRACE-04`: every append preserves ordered history. |
| `application` / use cases | orchestrates owned aggregates and outbound ports | `OEOP-ARCH-02`: no native filesystem/process operations; `OEOP-ROP-01`: expected outward failures use canonical Results and owned error payloads. |
| `infrastructure`, `frontend` / adapters and composition | construct native implementations and translate transport input | `OEOP-TRACE-05`: stable locks, bounded validated snapshots and independent destination replacements; `OEOP-PACKAGE-01`: package operations preserve runtime trace custody. |
| Operations `domain/rop` / shared pure algebra | no domain aggregate | `OEOP-ROP-02`: only `Ok`, `Err`, `Result`, `Refusal`, `sequence`, `traverse` cross the domain dependency exception; parent imports remain lazy. |

`architecture_class_inventory.json` records original modules, original source
digests, and defining files. Compatibility facades import the defining class;
they do not create subclasses or overwrite `__module__`. Historical models with
the same short name remain distinct where their domain contracts differ. Frozen
receipt/evidence trees are excluded from rewriting. Canonical skill scripts are
edited at their owner and propagated by Operations to the three host estates.

## Python APIs

Use `omega_engine_operations.domain.rop.result` for all six Result symbols.
`omega_engine_operads.domain.operad.errors`, the operad package root, and
`skill_operad.domain` no longer export local Result implementations or
`Success`/`Failure` aliases. Predicates are properties (`result.is_ok`,
`result.is_err`). Inspect `result.error`/`unwrap_err()` or propagate Err.
Canonical `Err.unwrap()` raises `ValueError`; it does not raise its payload.

The common OEOP error base is `domain/domain_error.py`. Each concrete error has
its own file. Operad error imports through the legacy skill package resolve to
the same concrete classes used by its public aggregate. Plan, workflow,
instruction, span, trace, governance and harvest errors remain owned by OEOP.

| API | Required migration |
| --- | --- |
| `OperationSignature.create`, `Colour.create`, `SpanOperand.create` | Inspect the typed Result. External span factories check exact primitive types, ranges, UTF-8 and digest custody. |
| `ColouredOperad.add_colour/add_operation/ensure_units/validate_types/slice/compose` | Inspect or propagate Result; a failed batch does not partially install units. |
| `compile_candidate_plan`, `select_candidate_plan`, `compile_typed_workflow`, `plan_workflow` | Public policies return Result with `PlanRefusal` or `WorkflowCompileRefusal`; ordered signatures, refusal codes and messages remain policy contracts. |
| `substitute`, `associativity_witness` | Return typed Results. Total `is_admissible` remains boolean. |
| Immune ports and substitution/admission guards | Return Results; adapters translate only declared foreign refusals. |
| `ActiveAntiSkillRuntimeV1.evaluate` | Returns Result of hit tuple; invalid external subject values return an owned refusal. |
| `ValidateWorkflowsHandler` | Requires an injected `WorkflowRuntimePort`; use `build_workflow_validator` at composition. |
| `OperadCompilerService`, `BudgetService`, `ValidateOperadUseCase` | Require a `SkillSourcePort`. Repository read/write and validation operations return Results. |
| `verify_signed_instruction_admission` | Requires `SignatureVerifierPort`; executable selection and process invocation belong to `SshSignatureVerifier`. |
| anti-skill implementation digest and typed audit | Require `ImplementationSourcePort`; fixture evaluation requires the explicit implementation digest being verified. |
| quality inventory | Requires path/source/process/receipt ports through its dependency record; expected execution failures are typed. |
| `ProjectScanner.create`, `discover_files`, `compute_package_name`, `scan` | Return typed Results; construction through `create` resolves external paths through `SourceRepositoryProtocol`. The strict constructor requires an absolute root. |
| `proposals_from_receipt`, `apply_proposals` | Return Results; inject the domain `TextStore` port. Partial failure receipts retain completed writes. |
| harvest source, vault, pharmacy and register APIs | Return typed Results; reads materialize snapshots and failed writes retain custody evidence. |
| `LearningService.run` and learning collaborators | Return Results; `LearningStorePort.run_serial` replaces the context-manager boundary. Known failures retain receipts; programming defects escape. |
| research workspace/evaluation ports | `retain`, `load` and `evaluate` declare Result return types; no production implementations or consumers were found in the repository inventory. |
| `RecordTraceUseCase`, diagnostic writers | Require the diagnostic storage adapter; default array filename is `diagnostic_trace.json`. |
| DDC engine and trace storage | See [trace_persistence_contract.md](trace_persistence_contract.md) for registration, caller UUIDs, immutable inputs, grants, status and explicit repair APIs. |

Strict constructors and internal canonical wire helpers still enforce invariants
by raising on programmer misuse. Transport readers and external factories are
the fallible entrypoints. No broad `except Exception` converts programmer
defects into successful output. Existing detailed policy tests explicitly unpack
Results to retain their original success and refusal-content oracles; dedicated
boundary tests assert the outward Result and error identity directly.

Repository consumers and script entrypoints were inventoried and migrated.
This does not establish compatibility for external Python consumers; the import,
constructor and return-type changes above require an external consumer audit.

## Source and package custody

`contracts/implementation_sources_v1.json` is generated by
`python -m omega_engine_operads.infrastructure.generate_implementation_source_manifest`.
`--check` compares the checked-in manifest with the owning generator. Each group
uses ordered, length-framed paths and bytes under
`oeop.implementation.sources.v1`; modifying any covered implementation changes
its digest. Reads are bounded before and after open, reject duplicate manifest
keys and linked/aliased paths, and verify opened/named file identity.

To refresh active typed packages, review a pin document containing `packages`
(every generated canonical skill name to its previous raw SHA-256) and `binding`
(previous binding SHA-256, or explicit null for absence). Run:

```text
python -m omega_engine_operads.infrastructure.regenerate_typed_packages --repo-root ROOT --previous-digests PINS.json
python -m omega_engine_operations.controllers.skill_mirror_cli --root ROOT --skills COMMA_SEPARATED_CHANGED_SKILLS
python -m omega_engine_operations.controllers.skill_mirror_cli --root ROOT --check
python -m omega_engine_operads.infrastructure.capability_catalog_compiler --repo-root ROOT --write
```

Refresh performs actual fixture evaluation, stages all pinned generated files
and the active binding before replacement, and emits
`contracts/implementation_binding_v1.json`. Host publication remains with
Operations. A late OS error can leave a partially refreshed canonical package
set; review the resulting bytes and establish new explicit pins before retry.
This maintenance command does not promise a cross-file transaction. It never
writes frozen historical receipts. The capability census uses Git's tracked
file inventory, so stage newly owned source files before regenerating it.

Package receipt schema `omega.packaging.four-host-skill-receipt.v2` uses the
`newline_canonical_lf_trace_runtime_excluded_v2` law. Its SHA-256 material starts
with `oeop.package_tree.v2\0`; each sorted UTF-8 path and newline-canonicalized
content has a separate unsigned 8-byte big-endian length. Binary delimiter
bytes cannot alias another package tree.

Package census, hashing, copy, prune, recovery and receipts exclude the mirrored
report, control, journal, stable lock and recognized trace staging names.
Recovery does not erase a runtime-only directory created after a package
snapshot. Old package-recovery journal schemas refuse explicit recovery rather
than interpreting their historical bytes under this changed exclusion law.

Array diagnostics and tape traces are separate schemas. Configurable diagnostic
writers reject reserved trace names and Windows spelling aliases. Existing
historical arrays named `evidence_trace.json` are not silently reinterpreted or
rewritten: migrate their destination explicitly to `diagnostic_trace.json`.

## Validation boundary

The implementation is validated in focused sequential batches of one to three
files. [architecture_upgrade_validation.md](architecture_upgrade_validation.md)
records revisions, commands, results and baseline limitations.
[trace_persistence_contract.md](trace_persistence_contract.md) states the
process-crash ceiling and native platform evidence. The dedicated CI matrix
runs Windows and Linux trace tests without a native build or provider calls.
Local Windows results do not establish Linux, Windows 10, power-loss, complete
rollback, network filesystem, or unlocked-reader guarantees.
