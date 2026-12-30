# OEOS Reconstruction 001 — Source Deconstruction

Source: `omega_engine/os/mergedpython.py` (25,697 lines, 969,539 bytes,
blob `64c2428be410637f76677afc6b87f527f0edd2ee`) and
`omega_engine/os/mergedmarkdown.md` (146 lines, 7,460 bytes, blob
`e5996a202776cef43439be719dab43f3532dd60f`), at main
`d3e0726a8d1c272a0f560a0513f7f22af3bb5121`. Blob SHAs recomputed locally
from fetched bytes and matched. CHECKED.

Method: the Python file parses as one AST but is a concatenation. Segments
were recovered mechanically: each `from __future__ import annotations`
(102 occurrences) begins a former module, backtracked to its module
docstring; segment 0 (L1-24) contains two package `__init__` bodies with
no `__future__` import. That yields 103 segments covering all 25,697
lines exactly once. Line ranges below are generated, not transcribed.
Every segment's docstring, top-level classes/functions, and imports were
read; the governed-task domain (segment 62), ports (48), and service (64)
were read in body detail. Evidence label for the ledger as a whole:
CHECKED (mechanical segmentation + read), not a proof about the Python.

Headline finding: this is not 25,700 lines of undifferentiated legacy.
It is a recently governed OEOS (task kernel, lease, encrypted custody,
loopback daemon) concatenated together with (a) already-retired
higher-operad fail-closed stubs, (b) Prompt Civilization / immune-system /
solver-arena semantic logic that the markdown itself says OEOS does not
own, (c) a large native Rust host seam, and (d) 9,027 lines of test segments (65-99).
The kernel distinctions worth keeping fit in one Lean file; most of the
rest is displaced, deferred, or external — not deleted knowledge
(see `ARCHIVE.md`).

## Totals by disposition

| Disposition | Segments | Lines | Share |
|---|---:|---:|---:|
| KEEP | 2 | 1,325 | 5.2% |
| COMPRESS | 10 | 1,933 | 7.5% |
| MOVE | 26 | 7,123 | 27.7% |
| FORGET | 26 | 1,776 | 6.9% |
| DEFER | 29 | 9,030 | 35.1% |
| EXTERNAL | 9 | 4,419 | 17.2% |
| UNRESOLVED | 1 | 91 | 0.4% |
| **Total** | **103** | **25,697** | 100% |

## Duplication and compatibility layers (mechanical census)

- Top-level definitions: 721 (177 classes, 544 functions; 1,307 including
  methods/nested). Duplicate top-level names: 16 names, 36 extra
  definitions — `main` ×6, `_refuse` ×5, `__getattr__`/`__dir__` ×4 each
  (lazy package re-export machinery), three retired-runtime test names
  ×4/×4/×3 (segments 78-81 are near-identical retirement test modules),
  `_is_reparse` ×3, `_needs_host` ×3, `Executor` ×3 (test fixtures),
  `envelope` ×3. These are concatenation collisions between former
  modules, not one module redefining itself — but they prove the merged
  file cannot execute as a single module, as the assignment states.
- Two content-addressed stores: `FileSystemCas` (L2629-2742) and
  `ContentAddressedStorageV1` (L2743-2819), plus a third encrypted CAS
  (L4342-4676). One custody contract should survive, as an external
  adapter; none is in the kernel.
- Repeated exact-type validation boilerplate (`_require_digest`,
  `_require_exact_int`, canonical-JSON `to_canonical`/`from_canonical`
  pairs on every record) is the single largest compressible mass:
  Lean closed inductives make most of it unrepresentable rather than
  checked.
- Compatibility layers: lazy `__getattr__` package roots (segments
  0,1,2,4,5), OEWAS adapter surface (segment 2), capability-catalog
  compatibility projections described in mergedmarkdown.md, and the
  retired-stub layer itself (segments 6,7,22,23,38,50,54,55,63,102)
  which exists only to refuse in the old shape.
- `AuthorityEffect: None` appears 91 times. The kernel keeps exactly one
  such value: the sole constructor of `AuthorityEffect`.

## Named suspects — findings

- **Retired higher-operad runtime adapters**: segments 6,7,22,23,38,50,
  54,55,63,102 (and tests 75,77-83). Already fail closed with typed
  `RUNTIME_RETIRED` refusals naming successors `src/omega_engine/operad`
  and `src/omega_engine/solver` (L436-437). FORGET the stubs; the
  successor pointers are archived. No Lean replacement is owed: a
  refusal to run retired code is not an OS capability.
- **Rust subprocess bridges**: segment 27 (L6036-7729, 1,694 lines) is
  the single process seam to the native `omega_symbol_game` host, plus
  segments 3,31,32,44,45,51,56,57,100 and tests 66,67,70,72,86-90,96,99.
  No reference to obsolete `omega_engine/crates_rs/` exists in the file
  (0 hits; that path also does not exist at main — CHECKED via
  connector). Current Rust workspace `src/omega_engine/` exists with
  `symbol_game/`, `symbol_game_runtime/`, `operad/`, `solver/`,
  `prompt_civ/`, `woland/`, `wdp/` among ~55 entries (CHECKED, listing
  only). The seam's capability is process spawn + canonical wire +
  outcome binding verification. Lean core provides none of the process
  isolation; this is EXTERNAL/DEFER, fail-closed in the kernel. The
  wire/binding contracts are archived, not recreated.
- **Historical Python import machinery**: segments 0,1,2,4,5 (lazy
  `__getattr__`/`__dir__` re-exports, `importlib` in 8 segments) and
  segment 40's `importlib.util.spec_from_file_location` skill loader.
  FORGET; Lean's module system replaces it. Segment 40's owner is
  UNRESOLVED.
- **Prompt Civilization**: segments 8,20,24,29,30,35,36,42,47 and tests
  68,84 (~2,900 lines). Mutation/population policy, lineage/taint,
  durable event log, adversarial session probe. MOVE to Prompt
  Civilization (Rust `src/omega_engine/prompt_civ/` exists). OEOS keeps
  only the machine substrate such a system would run on.
- **Antibody management**: inside segment 35 (`ArmedRepertoireManagerV1`,
  L9256ff), segment 8 (arming at L881-891), segment 26 (antibody index
  projection L2445-2541). Epistemic immune system, not OS. MOVE.
  Note the archived refusal codes `RETIRED_OR_PLACEHOLDER_ANTIBODY` and
  `PHARMACY_SELF_ADMITTED` — self-admission refusal is the same
  authority discipline the kernel enforces for verification.
- **Mathematical ranking / exact row reduction**: no row-reduction or
  RREF implementation exists in the file (0 hits for `row_reduc`/`rref`).
  `rank` hits are Pareto rank (segment 11, L2043) and ancestral rank
  solving in the Prompt Civ probe (L501). `gaussian` hits are WDP packet
  wire builders (segment 57), not elimination. Nothing to move; exact
  linear algebra already lives in `src/omega_engine/linear_algebra/`
  and fm/lean. CHECKED by census.
- **Solver admission**: segment 11 (solver arena: competitors, trials,
  scorecards, routing-policy proposals, `AdmittedPolicyV1` requiring a
  human approver) and segment 19 (domain placement eligibility). The
  markdown is explicit: "`domain/arena.py` is solver admission, not
  that arena. OEOS does not absorb the mathematics." MOVE to
  Moscow/Woland. Kernel admission is only capability/budget admission.
- **Semantic evaluation**: segment 7 (retired LicensedTerm evaluation),
  segment 43 (shadow evaluation models — types COMPRESSed, evaluation
  itself not OEOS), segment 96 tests (classifier/detector verdicts),
  segment 41 (native exact-math calls for Majorana carriers). MOVE /
  FORGET as marked. The kernel has no evaluator.
- **Experimental integrations**: segment 40 (auto-review-agents skill,
  UNRESOLVED), segment 46 (PacketSeat LLM adapter, MOVE to Woland),
  segments 33,34,37 (intelligence-bytes IC migration/custody, DEFER).
- **API and daemon infrastructure**: segment 9 (FastAPI loopback app,
  L1233-1543), 15 (CLI), 17 (daemon), 16 (composition root), tests
  73,93. Real OEOS capability, DEFERred whole: this iteration builds
  no HTTP framework and no FastAPI, per assignment. The exact route
  surface and auth contract are archived from mergedmarkdown.md.

## Ledger

Reason/destination per disposition (applies to every row; segment-specific
notes are in ARCHIVE.md):


- **KEEP** → `OS.lean`. Essential OEOS distinction set; retained in `OS.lean` (states/graph/facets/ports) with Python validation boilerplate dropped.
- **COMPRESS** → `OS.lean` / `Tests.lean`. Necessary behavior, redundant Python implementation; distilled into `OS.lean`/`Tests.lean` or a single retained contract.
- **MOVE** → Moscow / Woland / Prompt Civilization / DDC / fm (see ARCHIVE). Semantic/application logic (Prompt Civilization, immune system, solver arena, routing, WDP/theory wire, exact math); belongs to Moscow/Woland/DDC/fm, not the machine substrate.
- **FORGET** → — (ARCHIVE.md). Retired higher-operad stub, Python import/package machinery, SQLite migration framework, or Python-only test/guard code; already fail-closed or replaced by Lean modules. Knowledge preserved in `ARCHIVE.md`.
- **DEFER** → later OEOS iteration (ARCHIVE.md). Real OEOS capability (daemon/API/CLI, lease, persistence, native-host bridge, custody migration) not in this kernel iteration; contract recorded in `ARCHIVE.md`.
- **EXTERNAL** → external adapter, fail-closed now. Requires platform/external adapter (crypto custody, DPAPI, Windows DACL/isolation, native process seam); kernel fails closed via `requestExternal`.
- **UNRESOLVED** → unassigned. Owner/destination not established from source; do not migrate until Jeremy assigns it.

| # | Lines | Range | Component (docstring / top-level) | Dependencies | Disposition |
|---:|---:|---|---|---|---|
| 0 | 24 | L1-24 | Omega Engine Operating System host substrate. — (re-exports / constants) | stdlib only | FORGET |
| 1 | 77 | L25-101 | Infrastructure adapters owned by OEOS. — 2 top-level functions | definitions, importlib | FORGET |
| 2 | 105 | L102-206 | OEWAS host adapters. — 2 top-level functions | models, importlib | FORGET |
| 3 | 97 | L207-303 | OEOS adapter for the native `omega_symbol_game` host process. — (re-exports / constants) | ffi, ports | DEFER |
| 4 | 66 | L304-369 | Pure domain contracts for the OEOS governed task lifecycle. — 2 top-level functions | importlib | FORGET |
| 5 | 38 | L370-407 | Canonical OEOS CLI and loopback HTTP entrypoints. — 2 top-level functions | importlib | FORGET |
| 6 | 32 | L408-439 | Shared assertion for OEOS entry points retired with the Python higher-operad kernel. — 1 top-level functions | omega_engine_operations, pytest | FORGET |
| 7 | 51 | L440-490 | Retired: effect-free LicensedTerm evaluation for the WAS shadow host. — WasShadowHostAdapter | kernel_retirement, models, omega_engine_operations | FORGET |
| 8 | 742 | L491-1232 | Multi-turn adversarial session probe combining grammar mutations with live Prompt Civ adapters. — AdversarialTurnResultV1, AdversarialSessionProbeReceiptV1, AdversarialSessionProbeV1; 2 top-level functions | cas, omega_engine_pfp, omega_engine_prompt_civilization, omega_engine_woland, record, hashlib | MOVE |
| 9 | 311 | L1233-1543 | Loopback-only HTTP adapter for the governed OEOS task service. — GovernedHttpBoundaryMiddleware, StrictRequest, ActionLimitsRequest, EncryptedArtifactRefRequest, TaskSubmitRequest, TaskInputRequest +1 classes; 5 top-level functions | application, domain, omega_engine_governance, fastapi, hmac | DEFER |
| 10 | 90 | L1544-1633 | Repository-wide OEOS provider-construction fitness rules. AuthorityEffect: None. — ArchitectureFitnessError; 3 top-level functions | stdlib only | FORGET |
| 11 | 995 | L1634-2628 | Solver arena policy domain models for OEOS governed tasks. — CompetitorSpecV1, CorpusManifestV1, TrialReceiptV1, ScorecardV1, RoutingPolicyProposalV1, AdmittedPolicyV1 +2 classes | cas, record, task, hashlib | MOVE |
| 12 | 114 | L2629-2742 | Content-addressed byte custody for OEWAS execution artifacts. — CasError, StoredBlob, FileSystemCas; 1 top-level functions | hashlib | COMPRESS |
| 13 | 77 | L2743-2819 | Content-addressed storage (CAS) for durable source artifacts. — ContentAddressedStorageV1 | hashlib | COMPRESS |
| 14 | 415 | L2820-3234 | Fail-closed single-writer lease for an exact existing Git checkout. — _CheckoutGuard, CheckoutLeaseManager; 4 top-level functions | application, domain, hashlib, subprocess | DEFER |
| 15 | 165 | L3235-3399 | Canonical command-line adapter for the OEOS task service. — 5 top-level functions | application, domain | DEFER |
| 16 | 174 | L3400-3573 | Live local OEOS security composition root. — LiveSecurityBoundary, LiveProviderBoundary; 2 top-level functions | adapters, application, infrastructure, omega_engine_pfp, omega_engine_prompt_civilization, omega_engine_woland | EXTERNAL |
| 17 | 281 | L3574-3854 | Supervised random-loopback daemon for the canonical OEOS HTTP adapter. — OeosDaemonHandle, LocalOeosDaemon; 3 top-level functions | application, domain, infrastructure, hashlib, socket | DEFER |
| 18 | 366 | L3855-4220 | Migration definitions and value types for OEOS SQLite persistence. — MigrationDefinitionV1, MigrationReceiptV1 | domain, hashlib | FORGET |
| 19 | 42 | L4221-4262 | Domain placements and eligibility predicates. — DomainPlacementV1; 2 top-level functions | stdlib only | MOVE |
| 20 | 79 | L4263-4341 | End-to-end integration test fixtures for Prompt Civ. — StateSnapshot, MutationExecutionResult, PromptCivE2EFixtureV1 | omega_engine_prompt_civilization, hashlib | MOVE |
| 21 | 335 | L4342-4676 | Atomic encrypted content-addressed custody for raw OEOS artifacts. — EncryptedArtifactCas; 3 top-level functions | application, domain, hashlib | EXTERNAL |
| 22 | 59 | L4677-4735 | Retired: exhaustive finite equivalence replay for OEWAS operation terms. — 2 top-level functions | kernel_retirement, omega_engine_operations | FORGET |
| 23 | 37 | L4736-4772 | Retired: read-only compiler for the declarative ``.agents`` estate. — 2 top-level functions | kernel_retirement, omega_engine_operations | FORGET |
| 24 | 333 | L4773-5105 | Durable event log and event identity model for Prompt Civ. — EventIdentityConflictError, EventLogFileLockTimeout, EventLogFileLock, PromptCivEventV1, DurableEventLogV1 | hashlib | MOVE |
| 25 | 354 | L5106-5459 | Frozen executor catalog and capability-bound invocation. — ExecutorError, CandidateOutput, ExecutorBinding, ExecutionCapability, CapabilityBroker, ExecutorCatalog; 2 top-level functions | cas, hashlib, hmac, subprocess | COMPRESS |
| 26 | 576 | L5460-6035 | Redacted experience memory domain models for OEOS governed tasks. — ExperienceRecordV1, MemoryQueryV1, MemoryHitV1, MemoryIndexReceiptV1 | task | MOVE |
| 27 | 1,694 | L6036-7729 | The single process seam between Python and the native `omega_symbol_game` host. — HostLocation, _PersistentDaemonWorker, RustSymbolGameHost, SymgamHost, RustSandboxHost; 26 top-level functions | omega_engine_operations, omega_engine_prompt_civilization, hashlib, subprocess | EXTERNAL |
| 28 | 115 | L7730-7844 | Explicitly fixture-only capability and verifier adapters. — StaticFixtureCapabilities, FixedFixtureVerifier, _FixtureLeaseGuard, FixtureCheckoutLease | application, domain | COMPRESS |
| 29 | 184 | L7845-8028 | Prompt mutation and population policy engine. — MutationOperatorCandidateV1, PromptMutationEngineV1, PopulationPolicyV1, MetaOperatorProposalV1, MetaProposalRefusal, MetaProposalRegistryV1 | record | MOVE |
| 30 | 171 | L8029-8199 | Genealogy and causal lineage graph for prompt genomes. — RelationshipType, LineageEdgeV1, LineageGraphV1; 1 top-level functions | omega_engine_prompt_civilization | MOVE |
| 31 | 37 | L8200-8236 | Transport for the native admission-report profile. AuthorityEffect: None. — GenesisReportHost; 1 top-level functions | ffi, omega_engine_operations | DEFER |
| 32 | 108 | L8237-8344 | Consume source-bound native reports with a durable, precharged episode cap. — NativeReportPort, EpisodeBudgetPort, GenesisReportService; 3 top-level functions | omega_engine_operations, hashlib | DEFER |
| 33 | 517 | L8345-8861 | Recoverable copy/verify/activate of intelligence bytes under the OEOS lease. — InventoryFile, MigrationInventory, MigrationReceipt, IcMigration; 4 top-level functions | omega_engine_governance, hashlib | DEFER |
| 34 | 331 | L8862-9192 | Versioned IC storage routes; activation is a custody binding, not authority. — IcMigrationRefusal; 16 top-level functions | omega_engine_governance, hashlib, importlib | DEFER |
| 35 | 133 | L9193-9325 | Immunity propagation, armed repertoire caching, and lineage taint engine. — ImmunityPropagationEngineV1, DAGHopDistanceCalculatorV1, ArmedRepertoireManagerV1, GlobalCustodyRegistryV1, TaintPolicyV1, LineageTaintEngineV1 | stdlib only | MOVE |
| 36 | 390 | L9326-9715 | End-to-end integration runner and receipt generator for Prompt Civilization. — PromptCivIntegrationReceiptV1, PromptCivIntegrationRunnerV1; 1 top-level functions | cas, omega_engine_prompt_civilization, record, hashlib | MOVE |
| 37 | 128 | L9716-9843 | Resolve the repository root that owns ``_ic/``. — IntelligenceRootUnresolvedError; 3 top-level functions | omega_engine_operations, subprocess | DEFER |
| 38 | 30 | L9844-9873 | Typed refusal for OEOS adapters built on the retired higher-operad kernel. — 1 top-level functions | omega_engine_operations | FORGET |
| 39 | 226 | L9874-10099 | Current-user live key protection and an explicit fixture-only adapter. — FixtureOnlyAeadProtector, _DataBlob, WindowsDpapiKeyProtector; 1 top-level functions | application, ctypes, hmac | EXTERNAL |
| 40 | 91 | L10100-10190 | Isolated JSON adapter for the existing ``auto-review-agents`` skill. — 3 top-level functions | hashlib, importlib | UNRESOLVED |
| 41 | 70 | L10191-10260 | Native exact-math calls used by the Majorana paper's Python carriers. — NativeMathRefusal, NativeMathReply; 2 top-level functions | ffi, omega_engine_operations | MOVE |
| 42 | 106 | L10261-10366 | Precedent matching and reference trail evaporation. — ReferenceTrailEvaporationCalculatorV1, PrecedentMatcherV1; 1 top-level functions | stdlib only | MOVE |
| 43 | 155 | L10367-10521 | Typed models for bounded OEOS shadow evaluation and replay receipts. — HostCapability, ApplicationReceipt, ReplayReceipt; 3 top-level functions | omega_engine_pfp, hashlib | COMPRESS |
| 44 | 70 | L10522-10591 | Harness-event chain verification by the native engine. AuthorityEffect: None. — NativeEventChainVerifier | domain, ffi, omega_engine_operations | EXTERNAL |
| 45 | 95 | L10592-10686 | OEOS Host adapter for the Woland stage. — OeosHostAdapter | omega_engine_operating_system, omega_engine_operations, omega_engine_prompt_civilization, omega_engine_woland, hashlib | DEFER |
| 46 | 161 | L10687-10847 | PacketSeatAdapter for OEOS: governed LLM interaction via Symbol Game packets. — RetryAuthorizedV1, CasRecord, ProviderCallSpy, PacketSeatAdapterV1 | stdlib only | MOVE |
| 47 | 33 | L10848-10880 | Persistence and projection crash recovery for Prompt Civ (Operating System Adapter). — (re-exports / constants) | omega_engine_prompt_civilization | MOVE |
| 48 | 322 | L10881-11202 | Driven ports and immutable application results for the OEOS kernel. — TaskStoreError, SecurityPortError, CheckoutLeaseRefusal, CheckoutLeaseModeV1, CheckoutLeaseEvidenceV1, CheckoutLeaseGuardPort +12 classes; 1 top-level functions | domain, omega_engine_prompt_civilization | KEEP |
| 49 | 218 | L11203-11420 | Sealed harness run receipt domain model for OEOS governed tasks. — HarnessRunReceiptV1 | omega_engine_prompt_civilization, task | MOVE |
| 50 | 30 | L11421-11450 | Retired: durable canonical run storage and independent deterministic replay. — 1 top-level functions | kernel_retirement, omega_engine_operations | FORGET |
| 51 | 323 | L11451-11773 | Pinned native process adapter for Woland's finite report operation. — NativeReportOperation, RootlessContainerRunner, WindowsResearchRunner | omega_engine_operating_system, hashlib, subprocess | EXTERNAL |
| 52 | 447 | L11774-12220 | Route planning and skill-use evidence models for OEOS governed tasks. — RoutePlanV1, SkillUsePhaseV1, SkillUseEventV1; 1 top-level functions | task | MOVE |
| 53 | 194 | L12221-12414 | Migration runner for OEOS SQLite persistence. — 5 top-level functions | application, definitions, domain, sqlite3 | FORGET |
| 54 | 33 | L12415-12447 | Retired: typed workflow execution over OEOS-owned CAS and executor ports. — 1 top-level functions | kernel_retirement, omega_engine_operations | FORGET |
| 55 | 76 | L12448-12523 | Retired: OEOS execution/replay adapter for the finite solver-plan frontier. — 4 top-level functions | kernel_retirement, omega_engine_operations | FORGET |
| 56 | 32 | L12524-12555 | Named live host for source-bound finite WDP packets. AuthorityEffect: None. — SourcePacketHost | ffi, omega_engine_operations | MOVE |
| 57 | 280 | L12556-12835 | Wire builders and source custody for the two finite WDP operations. — 10 top-level functions | ffi, omega_engine_operations, hashlib | MOVE |
| 58 | 370 | L12836-13205 | Durable SQLite store for OEOS route plans, skill events, experience, and arena trials. — SqliteAgenticStore | application, domain, sqlite3 | MOVE |
| 59 | 72 | L13206-13277 | Crash-conservative reservation of a fixed finite episode allowance. — SQLiteEpisodeBudget; 1 top-level functions | omega_engine_operations, sqlite3 | DEFER |
| 60 | 118 | L13278-13395 | Durable report-operation custody, with precharged attempts and atomic CAS. — SQLiteReportEpisodes; 1 top-level functions | sqlite3 | DEFER |
| 61 | 514 | L13396-13909 | SQLite-WAL task, event, and outbox transaction for OEOS v1. — SqliteTaskStore; 1 top-level functions | application, domain, sqlite3 | DEFER |
| 62 | 1,003 | L13910-14912 | Closed domain model for the governed OEOS task lifecycle. — TaskInvariantError, _ExactTypeValue, TaskStateV1, ActionLimitsV1, EncryptedArtifactRefV1, TaskEnvelopeV1 +6 classes; 10 top-level functions | hashlib | KEEP |
| 63 | 66 | L14913-14978 | Retired: fixture-only OEWAS execution-DAG adapter for the OEOS task kernel. — FixtureOeopTaskExecutor | application, domain, kernel_retirement | FORGET |
| 64 | 667 | L14979-15645 | Application orchestration for the governed OEOS task lifecycle. — TaskServiceError, BoundedTaskQueue, _StoreCancellationProbe, TaskService | domain, ports | COMPRESS |
| 65 | 505 | L15646-16150 | Targeted tests for OEOS Governed Agentic Program records. — 16 top-level functions | omega_engine_operating_system, pytest | MOVE |
| 66 | 728 | L16151-16878 | Adversarial Protocol & Stream Integrity Stress Test Suite. — _BoundedStdout, _BlockingStdin, _FakeProcess; 12 top-level functions | omega_engine_operating_system, omega_engine_operations, hashlib, pytest, subprocess | DEFER |
| 67 | 447 | L16879-17325 | Empirical adversarial challenger tests for process lifecycle, failure recovery, — 15 top-level functions | omega_engine_operating_system, omega_engine_operations, ctypes, pytest, subprocess | DEFER |
| 68 | 298 | L17326-17623 | Multi-process concurrent event logging stress test against DurableEventLogV1. — 3 top-level functions | omega_engine_operating_system, hashlib, pytest | MOVE |
| 69 | 49 | L17624-17672 | EXECUTION_STARTED evidence names the operator-input binding the task runs with. — 3 top-level functions | omega_engine_operating_system | COMPRESS |
| 70 | 616 | L17673-18288 | Real native carrier/fact/repair episodes against preserved Genesis source. — 33 top-level functions | omega_engine_operating_system, omega_engine_operations, hashlib, importlib, pytest, sqlite3 | DEFER |
| 71 | 303 | L18289-18591 | Real finite file-boundary controls for canonical IC readers and writers. — _StopAtHarnessBoundary; 13 top-level functions | omega_engine_operating_system, omega_engine_operations, hashlib, importlib, pytest | DEFER |
| 72 | 249 | L18592-18840 | Rust ``oeos_verify_event_chain`` agrees with the Python lifecycle, case for case. — 11 top-level functions | omega_engine_operating_system, hashlib, pytest | DEFER |
| 73 | 491 | L18841-19331 | Canonical CLI/API behavior and Operations control-plane removal. — Executor; 13 top-level functions | omega_engine_operating_system, fastapi, pytest | DEFER |
| 74 | 31 | L19332-19362 | A parsed OEOS host request is not admission. AuthorityEffect: None. — 2 top-level functions | omega_engine_operating_system | COMPRESS |
| 75 | 52 | L19363-19414 | The OEOS fixture OEWAS executor refuses every task as RUNTIME_RETIRED. — 4 top-level functions | omega_engine_operating_system, pytest | FORGET |
| 76 | 129 | L19415-19543 | CasTests, ExecutorTests | omega_engine_operating_system, hashlib | COMPRESS |
| 77 | 41 | L19544-19584 | Finite equivalence replay and admission are retired with the Python kernel. — 2 top-level functions | omega_engine_operating_system | FORGET |
| 78 | 28 | L19585-19612 | The live OEWAS skill path is retired with the Python higher-operad kernel. — 2 top-level functions | omega_engine_operating_system | FORGET |
| 79 | 40 | L19613-19652 | Native/Python c6 evidence through the retired OEWAS CALLABLE_TEST path. — 3 top-level functions | omega_engine_operating_system | FORGET |
| 80 | 40 | L19653-19692 | Python c6 verdict custody through the retired OEWAS fixture path. — 3 top-level functions | omega_engine_operating_system | FORGET |
| 81 | 40 | L19693-19732 | Python reversal observations through the retired OEWAS custody path. — 3 top-level functions | omega_engine_operating_system | FORGET |
| 82 | 47 | L19733-19779 | The OEWAS solver-plan frontier adapter fails closed. — 4 top-level functions | omega_engine_operating_system | FORGET |
| 83 | 83 | L19780-19862 | The OEWAS estate, workflow and replay runtime is retired and imports no kernel. — 5 top-level functions | omega_engine_operating_system | FORGET |
| 84 | 71 | L19863-19933 | Integration tests verifying end-to-end receipt generation for Prompt Civ adapters under OEOS. — 2 top-level functions | omega_engine_operating_system | MOVE |
| 85 | 91 | L19934-20024 | OEOS provider composition and bypass prevention. AuthorityEffect: None. — 3 top-level functions | omega_engine_operating_system, omega_engine_woland, pytest | DEFER |
| 86 | 67 | L20025-20091 | The Python seam agrees with the runtime contract the binary publishes. AuthorityEffect: None. — 4 top-level functions | omega_engine_operating_system, omega_engine_operations, pytest, subprocess | DEFER |
| 87 | 221 | L20092-20312 | Tests for persistent Rust daemon worker and universal cryptographic bindings. — 9 top-level functions | omega_engine_operating_system, omega_engine_operations, hashlib, pytest | DEFER |
| 88 | 439 | L20313-20751 | Runtime transport fault injection, not native semantic or licensing evidence. — 23 top-level functions | omega_engine_operating_system, omega_engine_operations, pytest, subprocess | DEFER |
| 89 | 115 | L20752-20866 | The v2 runtime envelope carries a typed native refusal. AuthorityEffect: None. — 7 top-level functions | omega_engine_operating_system, omega_engine_operations, pytest, subprocess | DEFER |
| 90 | 352 | L20867-21218 | Contract tests for the OEOS <-> native Symbol Game host process seam. — 27 top-level functions | omega_engine_operating_system, omega_engine_operations, pytest | DEFER |
| 91 | 186 | L21219-21404 | Mutation-sensitive tests for protectors and encrypted artifact custody. — 7 top-level functions | omega_engine_operating_system, hashlib, pytest | EXTERNAL |
| 92 | 687 | L21405-22091 | Real-repository tests for the one-writer checkout lease. — 25 top-level functions | omega_engine_operating_system, pytest, subprocess | DEFER |
| 93 | 340 | L22092-22431 | Live-loopback, owner-only-state, and composition-root security tests. — Executor; 10 top-level functions | omega_engine_operating_system, hashlib, pytest, subprocess | DEFER |
| 94 | 161 | L22432-22592 | Source custody and the canonical live packet adapter; no Python mathematics. — 4 top-level functions | omega_engine_operating_system, omega_engine_operations, hashlib, pytest | MOVE |
| 95 | 408 | L22593-23000 | Targeted tests for OEOS SQLite agentic store and schema migrations. — 12 top-level functions | omega_engine_operating_system, pytest, sqlite3 | MOVE |
| 96 | 220 | L23001-23220 | Contract tests for the classifier/detector host across the process seam. — 17 top-level functions | omega_engine_operating_system, omega_engine_operations, pytest | MOVE |
| 97 | 242 | L23221-23462 | Mutation-sensitive tests for the pure OEOS task aggregate. — 14 top-level functions | omega_engine_operating_system, pytest | COMPRESS |
| 98 | 695 | L23463-24157 | SQLite transaction, queue, cancellation, and verifier integration tests. — Clock, Executor, _RefusingChainVerifier, _WrongStateChainVerifier; 31 top-level functions | omega_engine_operating_system, pytest, sqlite3 | DEFER |
| 99 | 515 | L24158-24672 | Exact-wire builders and input binding for the theory runtime actions. — _ScriptedHost; 36 top-level functions | omega_engine_operating_system, omega_engine_operations, pytest, subprocess | EXTERNAL |
| 100 | 98 | L24673-24770 | Exact-wire payload builders for the theory runtime actions. — 5 top-level functions | omega_engine_operations | MOVE |
| 101 | 896 | L24771-25666 | Windows owner-only DACL application and replay for OEOS state files. — OwnerOnlyAclEvidence, SecurityAttributes, SecurityCapabilities, SidAndAttributes, StartupInfo, StartupInfoEx +7 classes; 13 top-level functions | application, ctypes, hashlib, socket, subprocess | EXTERNAL |
| 102 | 31 | L25667-25697 | Retired: workflow v2 DAG compiler for the finite OEWAS estate. — 1 top-level functions | kernel_retirement, omega_engine_operations | FORGET |

## What the kernel retained

From segments 48+62 (KEEP) and 64/25/43/28 (COMPRESS): the 11-state
lifecycle and its exact allowed-transition graph; terminal set
{completed, refused, failed, cancelled}; executor disposition set
(plus `obstructed`, made explicit so budget exhaustion and mathematical
obstruction cannot merge); five independent capability facets with
availability = all observed-true; bounded FIFO with no eviction;
cancellation distinct from failure and monotonic once requested;
status-unknown distinct from failure and recoverable; executor success
entering `verifying` only; completion only via a verifier numerically
distinct from the executor, naming the exact execution attempt
(modeled seat separation, not established independence or content
binding); receipts that carry `AuthorityEffect.none` and pass an
internal-consistency check only when bound to the modeled task record
(not independent verification). Repair pass R01–R04 added the
`Task.WellFormed` invariant with preservation proofs, attempt
identity, snapshot-consistency refusal, and duplicate-refusing queue
well-formedness; see STATUS.md. Everything else above was displaced,
deferred, externalized, or forgotten — with its knowledge in
`ARCHIVE.md`, and the original merged files untouched.

