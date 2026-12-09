# 01 — Modern "Symbol Game" (Proposal Fidelity Protocol / PFP)

**AuthorityEffect:** None.  
**Document Role:** Pillar 1 Architecture & Protocol Design Specification  
**Target Path:** `experiments/woland/design/01_MODERN_SYMBOL_GAME_PFP.md`  
**Source Baselines (Read-Only):**
- **`[ANOMALON_1ccfd859cc]`**: `C:\Users\a343o\source\repos\anomalon` on branch `fix/reconcile-local-wip-security-ea049b0a` @ `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e`
- **`[CODEX_PFP_d8260ceb]`**: `experiments/pfp/` (`workflows/wf01`–`wf57`, `pfp/`, `pfp_core/`, `code/rust/`)
- **`[CODEX_WOLAND_REVIEW]`**: `experiments/woland/` (`00_INDEX.md`–`08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md`, `90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`)
- **`[FROZEN_V0.0RC]`**: `experiments/woland/_archive/` (frozen reference baseline; untouched)

**Scope & Status Tagging Convention:**
- **`[EXISTING_OBSERVED]`**: Code, YAML contracts, JSON schemas, CLI/daemon interfaces, and empirical benchmark records directly inspected on disk under `[ANOMALON_1ccfd859cc]` and `[CODEX_PFP_d8260ceb]`.
- **`[PROPOSED_DESIGN]`**: Recomposition, schema consolidation, and single-owner cleanup cuts specified for future implementation in `anomalon`.
- **`[OPEN_RESIDUAL]`**: Known gaps, unresolved dual implementations, non-exact debt, or negative empirical controls retained explicitly without omission.

---

## 1. Claim Hygiene Summary

1. **What this document supports:** Concrete architectural specification of the modern Proposal Fidelity Protocol (PFP / "Symbol Game") grounded directly in inspected Rust crates (`omega_symbol_game`, `omega_symbol_game_runtime`, `omega_woland`, `omega_woland_bench`, `pfp_operads`), Python Clean-Architecture estates (`omega_engine_pfp/`, `omega_engine_woland/`), declarative YAML catalogs (`omega_engine_pfp/infrastructure/yaml/`), and workflows `WF1`–`WF57`, including exact refusal codes, digest bindings, bounded budgets, and negative empirical controls (`WF52`, `WF53`, `absorbed_swarm_experiments.md`).
2. **What this document does not support:** Any claim of general truthfulness of arbitrary LLM outputs, live frontier delivery improvement from offline `EIS`/`PCIV` filtering, automatic theorem-authority promotion without human consent (`Stage10Response.authorized_by: Literal[None]`), or runtime equivalence where `[PROPOSED_DESIGN]` consolidations (such as resolving the 36-file YAML gate duplication or `PFP-07-THE-MASTER` vs `PFP-07-MASTER` drift) have not yet been executed in `anomalon`.
3. **Narrowest defensible claim:** Under `[ANOMALON_1ccfd859cc]` and `[CODEX_PFP_d8260ceb]`, PFP enforces an asymmetric, content-addressed proposal-versus-verification boundary (`AuthorityEffect: None`) in which untrusted models emit bounded, slot-accounted or $L_1$-sparse proposals that compiled Rust hosts (`omega_symbol_game`, `omega_symbol_game_runtime`, `pfp_operads`, `omega_woland`) parse, replay, and check against exact rational/GF(2)/structural `Terms` before any artifact can enter reuse or human review.
4. **Next verification/test needed:** Run a unified Rust + Python parity verification suite in `anomalon` (`cargo test --offline` on `omega_symbol_game`, `omega_symbol_game_runtime`, `pfp_operads`, `omega_woland_bench`, and `omega_woland`, paired with `pytest` on `omega_engine_pfp/tests/` against freshly built `omega_symbol_game` and `pfp_operad` binaries), followed by executing the live `WF53` and `WF54` Gemma-4 / frontier campaigns under pre-authorized manifests.

---

## 2. What the Modern "Symbol Game" (PFP) Is

### 2.1 Constitutional Boundary: Untrusted Proposers vs. Sovereign Host `[EXISTING_OBSERVED]`

The modern Symbol Game is a protocol and verification runtime built around one invariant: **language models and Python orchestration layers are untrusted proposers (`AuthorityEffect: None`), whereas compiled Rust host processes perform deterministic parsing, algebraic checking, replay, and custody sealing under declared `Terms`.**

A result counts only **on terms** (`Terms`, `holds_on`, `supplies_terms`, `Receipt`) agreed between the task specification and the sovereign host checker. Confidence scores, repeated claims, majority votes, or model self-assertions carry zero authority:

```text
+------------------------------------------------------------------------------+
| UNTRUSTED PROPOSAL PLANE (AuthorityEffect: None)                             |
|  - LLM Seats (begemot, koroviev, margarita, etc.)                            |
|  - YAML Specs (infrastructure/yaml/*), Prompt Genomes, DDC Move Proposals    |
|  - Thin Python Adapters (omega_engine_pfp/, omega_engine_woland/)            |
|    * Zero ambient LLM HTTP sockets                                           |
|    * Stripped HIDDEN_KEYS / FORBIDDEN_CONTEXT_KEYS / no example code fences  |
|    * FORBIDDEN_AUTHORITY_FIELD rejects passed/verified/promotion_eligible/   |
|      trusted on ingress                                                      |
+---------------------------------------+--------------------------------------+
                                        |
         Typed JSON Envelope / NDJSON Daemon / MCP / CLI (Exact Input Digests)
                                        |
                                        v
+------------------------------------------------------------------------------+
| SOVEREIGN RUST HOST PLANE (omega_symbol_game + omega_symbol_game_runtime)    |
|  1. Strict Parse & Canonicalize: duplicate keys, floats in exact paths,      |
|     non-UTF8, or unknown fields refused before evaluation                    |
|  2. Byte-Exact Binding: input_sha256, prompt_artifact_id, request_id_sha256, |
|     binary_sha256, JudgeCommitmentV1 <-> FreezeRecordV1 <-> JudgePacketV1    |
|  3. Independent Host Replay & Solvers: omega_homology, GaugeBoard (F2),      |
|     BigRational primal-dual, peak joinability, Lean 4 lexer/axiom audit      |
|  4. Human Promotion Firewall: Stage10Response.authorized_by: Literal[None],  |
|     deny-only AuthorizationReceipt (AuthorizedBy::None)                      |
+------------------------------------------------------------------------------+
```

Concrete enforcement mechanisms observed in `[ANOMALON_1ccfd859cc]`:

1. **Ingress Blinding & Key Stripping:**
   - In Python (`omega_engine_pfp/use_cases/pfp_prompt.py`), `PreparePfpTaskTurnUseCase` and `stimulus()` recursively strip `HIDDEN_KEYS` (`held_out_terms`, `test_databases`, `ground_truth`, `optimal_cost`, `solution`, `category`, `note`, `oracle_answer`, `host_diagnostics`, `judge_diagnostics`, `checker_diagnostics`, `expected`) and any `expected_*` / `*_expected` keys, while `task_contract()` redacts `EXAMPLE_BLOCK` fenced JSON examples into shape-only schemas.
   - In Rust (`omega_symbol_game_runtime/src/pfp_task_turn.rs`), `PreparedTaskTurn::prepare` calls `drop_bare_expected` (matching Python `stimulus()`) and then runs `validate_prepare_inputs` + `safe_context`, **refusing** (`PFP_TASK_INVALID`) any remaining `FORBIDDEN_CONTEXT_KEYS`, `expected_*`/`*_expected` keys, or fenced code blocks (` ```json`, ` ```\n`, ` ```\r\n`) in `system`.
   - `PreparedTaskTurn::prepare` binds public task inputs with `sorted_ascii_json` (`json.dumps(sort_keys=True, ensure_ascii=True, separators=(',', ':'))` refusing non-integral JSON numbers) to produce `input_sha256`. `verify_envelope_text_with_schema` verifies strict JSON without duplicate keys, rejects any trailing text other than `REPAIR_GUIDANCE_PREFIX` (`"\nBounded host repair guidance: "`), and recomputes `input_sha256` before dispatch (`VerifiedHttpClient::post_with_status` in `omega_woland/src/providers/transport.rs`).

2. **Authority-Smuggling Refusal (`FORBIDDEN_AUTHORITY_FIELD`):**
   - `omega_symbol_game_runtime/src/prompt_artifact.rs` compiles and validates content-addressed prompt artifacts (`PAYLOAD_DOMAIN = "omega.symbol-game.prompt-artifact-payload.v1"`, `MAX_BODY_BYTES = 1 MiB`). Its `object()` helper rejects any incoming JSON object containing `"passed"`, `"verified"`, `"promotion_eligible"`, or `"trusted"` with `FORBIDDEN_AUTHORITY_FIELD`, and `validate_header_and_digests` enforces `authority_effect == "None"` (`AUTHORITY_EFFECT_NON_NONE`).
   - Any `"Exact"` `residual_colour` without `dual_witness_required == true` and non-null `dual_witness_ref` fails with `EXACT_WITHOUT_DUAL_WITNESS`; conversely, `"Open"` or `"Closed"` with a `dual_witness_ref` fails with `OPEN_CLOSED_WITH_DUAL_WITNESS`.

3. **Human Promotion Firewall:**
   - In `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/stages.py`, `Stage10Response` (Stage 10 `hand_off`, `Executor.HOST`) fixes `authorized_by: Literal[None]`. No automated host stage, gate, or LLM turn can emit a non-null promotion authority.

4. **Sovereign Multi-Transport Host (`omega_symbol_game`) & Replay Isolation (`omega_context_verify`):**
   - `omega_symbol_game/src/invoke.rs` defines the single `runtime_actions!` macro (`RUNTIME_ACTIONS`), exporting **211 actions across 71 unique adapters** (`advertised_adapters()`), with `--describe-runtime` (`describe_actions()` and `input_bindings()`) deriving action bounds and `UNIVERSAL_INPUT_DOMAIN` / action-specific `InputBinding` metadata directly from the dispatcher so callers (`omega_engine_pfp/ffi.py` via OEOS `RustSymbolGameHost`) cannot maintain stale capability tables.
   - `omega_symbol_game/src/daemon.rs` runs an NDJSON stdio loop (`MAX_LINE_BYTES = MAX_PROMPT_ARTIFACT_RUNTIME_REQUEST_BYTES + 4096` = `12 MiB + 4096`), wrapping dispatch in `catch_unwind` (`PANIC_UNCAUGHT`) and stamping every `RuntimeOutcomeV2` with `request_id_sha256`, `input_digest`, `binary_sha256`, and `authority_effect: "None"`.
   - `omega_symbol_game/src/mcp.rs` runs a JSON-RPC 2.0 MCP server supporting protocol versions `["2025-06-18", "2025-03-26", "2024-11-05"]` (unknown versions fail with `UNSUPPORTED_PROTOCOL_VERSION` rather than silent downgrade), stripping filesystem-mutating actions (`run_folder_seal`, `run_folder_verify`, `public_run_replay`) from `tool_actions()`, and computing `tool_set_digest` (`omega.canonical_json.v1`).
   - `omega_symbol_game/src/challenge.rs` executes commit-reveal scoring: `JudgeCommitmentV1` (binding `canonical_hidden_case_manifest` via `hidden_case_manifest_sha256`) -> `FreezeRecordV1` (binding `solver_deliverable_sha256` and `judge_commitment_hash`) -> `ParticipantPacketV1` / `JudgePacketV1` -> `verify_challenge_commitment_binding` -> `omega_sandbox::run_sandboxed` -> `evaluate_dual_checkers`. Any exception or disagreement between `checker_a` and `checker_b` emits `DisjointOutcome::CheckerDefectPause`, never `Wrong`.
   - `omega_engine_pfp/gate.py` (`CandidateEvaluationGateV1`) enforces F-BIO-02 kinetic proofreading: once a `candidate_digest` is marked `REJECTED`, any attempt to re-admit or re-evaluate it under the same `frozen_checker_set_id` returns `STAGE_REENTRY_REFUSED`. Only `INCONCLUSIVE` may retry. Merkle custody over `CHECKER_CLOSURE_FILES` emits `CHECKER_CLOSURE_INCOMPLETE` or `CHECKER_CUSTODY_MISMATCH` on drift.

### 2.2 Open Residuals in the Sovereignty Boundary `[OPEN_RESIDUAL]`

- **`gate.py` Permissive Default:** `CandidateEvaluationGateV1.__init__` defaults `require_parent_verification: bool = False`, leaving a legacy path where callers can invoke `record_verdict(..., ACCEPTED)` without a parent-owned `VerificationRecord`.
- **Generic MCP Tool Input Schemas:** `omega_symbol_game/src/mcp.rs::payload_schema` returns `{"type": "object"}` for almost all 211 actions (`[OPEN_RESIDUAL]` awaiting N44 schema generation).
- **POSIX Sandbox Unimplemented:** `omega_sandbox/src/posix.rs` fails closed (`IsolationUnavailable`); OS process/Restricted-Token/Job-Object isolation (`omega_sandbox/src/windows.rs`) exists only on Windows (`[ANOMALON_1ccfd859cc]`).
- **Four Canonical JSON Encodings & Dual Dispatchers:** `omega_symbol_game_runtime` and `omega_woland` still maintain four canonical JSON variants (`omega-sorted-json-no-float-v1`, `omega-canonical-v1`, RFC 8785 `JCS`, and `sorted_ascii_json`), and `omega_symbol_game` retains `woland_support` / `woland_domain` / `woland_bout` alongside `RUNTIME_ACTIONS`.

---

## 3. $L_1$-Sparse Communication Protocol

Rather than exchanging unbounded prose histories where models drift, hide assumptions, or repeat context, PFP enforces **$L_1$-sparse, byte-exact, schema-pinned communication** across five coupled layers `[EXISTING_OBSERVED]`.

### 3.1 The 38-Glyph `SYM SYS` Alphabet & `PfpMss0GrammarConstraint` `[EXISTING_OBSERVED]`

Declared in `omega_engine_pfp/infrastructure/yaml/pfp_data_types.yaml` (`PfpMss0GrammarConstraint`, `PfpOpSemantics`, `PfpMss0TypingRules`) and `prompts/prompt_template.yaml` / `templates/template_p_star_family.yaml`:

- **Closed 38-Glyph Wire Alphabet (`SYM SYS`):**
  - `node_labels`: `a..z` (26 lowercase ASCII letters)
  - `numeric_labels`: `0..9` (10 ASCII digits)
  - `delimiters`: `<` and `>` (2 structural delimiters)
  - `pair_note`: The written form `<>` is a two-glyph expression, not a 39th atomic glyph.
- **Explicit License Discipline (`PfpOpSemantics`):**
  - Default layer is `1` (`syntactic_binary_operator`).
  - Numeric labels (`0..9`) acquire arithmetic or weight semantics **only** through an explicit license (`numeric_license_rule`).
  - Unlicensed interpretations are forbidden: `arithmetic`, `multiplication`, `tensor_product`, `boundary`, `coboundary`, `causality`, `optimization`, `physical_transition`. Cohomological and category-theoretic interpretations require an explicit declared license (`license_required_for`).
- **MSS-0 Topological Hierarchy (`PfpMss0TypingRules`):**
  1. `N` (`Node`, 0-simplex)
  2. `L` (`Edge`, 1-simplex)
  3. `C2` (`Cycle`, 1-chain closed loop, strictly distinct from a filled region)
  4. `F1` (`Face`, 2-simplex / triangle, requiring a declared 2-cell)
  5. `M1` (`Mass`, topological lock requiring `LockStructure`, `ObstructionClass`, and `ConstraintInvariant`)
  6. `H1` (`SelfModel`, recursive locus requiring explicit recursive equivalence semantics)
- **Scope Fence (`controller.yaml` `[PROFILE AND INTERPRETATION]`):** The 38-glyph alphabet constrains the explicitly selected symbolic wire codec (such as `WF5`'s `packet.ebnf` in `omega_engine_pfp/workflows/wf0005/packet.ebnf`: `packet = diff | atom | app; diff = "<>"; atom = "<", word, ">"; app = "op<", { packet }, ">";` with `MAX_WIRE_BYTES = 65536` and nesting depth `<= 3`), not outer JSON/YAML field names.

### 3.2 `mss-boundary-v1` Contiguous Byte-Exact Partition (`rewriting_types.yaml`) `[EXISTING_OBSERVED]`

Specified in `omega_engine_pfp/infrastructure/yaml/rewriting/rewriting_types.yaml` (`schema_id: omega.pfp.rewriting.types.v1`) and mirrored in `PfpRewritingContract` (`pfp_data_types.yaml`):

- **Closed Span Roles (`span_roles`):** `task`, `constraint`, `context`, `output`, `unresolved`.
- **Partition Rules (`partition_rules`):** Every prompt UTF-8 byte sequence `[0, prompt_byte_length)` MUST be partitioned into half-open `[start_byte, end_byte)` intervals that are `contiguous`, `disjoint`, `byte_exact`, `no_gaps`, `no_overlap`, `no_duplication`, and `spans_cover_whole_utf8_prompt`.
- **Wire Profile (`mss-boundary-v1`):**
  - Shape: `<<p><v1>(<<role><sN>>)+>`
  - Symbol tokens `s0, s1, ...` appear strictly in order from `s0` (`symbols_in_order_from_s0: true`), resolving against an external codebook (`natural_language_location: external_codebook`).
  - Example from `rewriting_types.yaml`: prompt `"Summarize it.Be brief now"` (`25` bytes, SHA-256 `a0bb245d...`) maps to `<<p><v1><<q><s0>><<c><s1>>>` with `s0: [0, 13)` and `s1: [13, 25)`.
- **WF5 Checked Lowering (`wf0005/rewrite.py`):** Compiles `"Calculate the exact sum of ..."` into canonical `op<<sum><exact><once>op<<values><pN|nN>...><total>>`, partitions the seed into contiguous `seed_spans` with exact UTF-8 byte offsets, enforces roundtrip `render_source(decode(encode(original))) == seed` (`WF5_PRESERVATION_FAILED` otherwise), and preserves any unrecognized input inside `unresolved_spans` with `status = "TYPED_REFUSAL"`.

### 3.3 `PromptShapeShelf`, `CompactContextV1`, and `COPP-v2-COMPACT` `[EXISTING_OBSERVED]`

1. **`PromptShapeShelf` (`omega_engine_pfp/shelf.py`):**
   - Provides content-addressed $O(1)$ lookup mapping `ShapeSignature(contract_id, regime_id, schema_digest)` (`sha256` over `"{contract_id}:{regime_id}:{schema_digest}"`) to a `ShelfEntry(normalizer_id, verifier_set_id, uncertified_obligations, operad_pipeline, ...)`. Unregistered signatures fail with `SHAPE_NOT_REGISTERED`.
   - Enforces closed algebraic wire geometry with typed refusals: `DUPLICATE_POWERS` (duplicate monomial exponents, sparse matrix `(r, c)` coordinates, or cochain indices), `FIVE_COEFFICIENT_ARRAYS_REQUIRED`, `CLOSED_MONOMIAL_OBJECT_REQUIRED` (only `{"powers", "coeff"}` permitted), `THREE_EXACT_EXPONENTS_0_TO_4_REQUIRED`, `NONMONIC_LEADING_COEFFICIENT` (`coeff != Fraction(1, 1)`), and `JSON_INTEGER_OUT_OF_PROFILE` (rejecting booleans via `isinstance(p, bool)` and out-of-range degrees).

2. **`CompactContextV1` (`omega_engine_pfp/projection.py`):**
   - Compresses inter-turn handoffs under a strict byte ceiling **`COMPACT_CHAR_BUDGET = 1300`** (`OVER_BUDGET_CONTEXT_REFUSED` if `len(compact.to_json()) > budget`).
   - Requires non-empty `certified_scope` (`EMPTY_CERTIFIED_SCOPE`), a `sha256:` `receipt_sha256` (`MISSING_RECEIPT_SHA256`), and explicit `uncertified_obligations`.
   - Blocks premature certification: `final_answer_certified=True` is refused (`CONTRADICTION_FINAL_ANSWER_CLAIM`) whenever `uncertified_obligations` is non-empty OR when emitted from an intermediate context lacking `_allow_final_certified`.

3. **3-Layer Compressed Operad Prompt (`COPP-v2-COMPACT` in `template_operad_compressed.yaml`):**
   - Separates prompts into `layer_0_environment` (algebraic ring/ambient space/observer budget), `layer_1_tree_skeleton` (directed morphisms and grafting sequence), and `layer_2_span_table` (concrete parameters, congruence ideals, decoy annihilators).
   - **Claim-Hygiene Retention (`[EXISTING_OBSERVED]`):** `template_operad_compressed.yaml` records `18162` baseline vs `1270` compressed input tokens (`14.3007874016x` ratio) and `7/7` stored lexical pass flags across `pilot_004`–`pilot_010`, while explicitly marking `evidence_status: historical_stored_records_not_provider_attestation`, `fresh_provider_replay: false`, `general_efficacy_established: false`, and noting that `pilot_008` recorded a zero-output seed arm with `passed=true`.

### 3.4 Asymmetric `P*` Packets, Full-Slot Accounting, Typed Refusals & Schema Projection `[EXISTING_OBSERVED]`

- **Asymmetric `P*` Packets:**
  - `template_p_star_family.yaml` (`PromptPacketV0_1`) splits every task into `lineage` (`P_STAR`, `template_version: 2.0.0`, `authority_effect: None`), `system_prompt` (`SPK-001`, 38-glyph `SYM SYS`, `evaluator_scope_rule`, `claim_hygiene`), `user_prompt` (isolated stimulus without oracle keys), `response_schema`, `source` (`sha256`), and `decomposition` (`subprompts`).
  - Across `WF2`–`WF5`, `prepare_task()` places the full JSON Schema in `system` (or `response_format`) and strips duplicated `answer_schema` from `user` (`public.pop("answer_schema")`) while keeping `input_sha256` bound to the full unprojected public input object (`public_task_input(task)`).
- **Full-Slot Accounting (`WF2`, `omega_engine_pfp/workflows/wf0002/workflow.py`):**
  - Every slot in `slot_catalogue.json` (`carrier`, `equality_policy`, `operands`, `colours`, `operators`, `terminal`, plus L2 slots `concrete_spans`, `parameter_bindings`, `instantiated_arguments`, `preservation_obligations` for `integer_sum_v1`) must appear in `slot_report`.
  - Each slot must have `disposition: "provided"` with a non-empty value, OR `disposition: "not_applicable" | "unresolved"` with an **empty value** and a **non-empty reason**—eliminating silent field omission.
- **Typed Refusal Exits (`WF7`, `pfp_cli`, `pfp_gate/`):**
  - Prompts lacking a refusal exit trigger `NO_REFUSAL_PATH` in `pfp_cli` (`experiments/pfp/code/rust/pfp_cli/src/{catalog.rs,check.rs}`).
  - In `omega_symbol_game_runtime/src/pfp_gate/mod.rs` (`FailClosedRefusalGate`), `audit_prompt_tokens` and `evaluate_candidate_payload` map malformed, ungrounded, or hype-violating payloads into closed `(status, refusal_code)` pairs (`ACCEPTED`, `WRONG_ANSWER`, `FALSE_CERTAINTY`, `MALFORMED`, `REFUSED`; e.g., `POLICY_VIOLATION`, `UNFILLED_SLOTS`, `SYNTAX_VIOLATION`, `SINGULAR_SYSTEM_OBSTRUCTION`, `MISSING_PREMISE`, `MAP_UNDEFINED`, `UNEARNED_VERDICT`, `MISSING_EPISTEMIC_GROUNDING`, `SIGN_INVERSION`, `DETERMINANT_SIGN_FLIP`), operating over a tagged `PyVal` AST (`pyval.rs`) that preserves Python `bool` vs `int` vs `str` identity.
- **Projected Wire Schema vs. Full Unprojected Host Schema:**
  - Live provider APIs reject several JSON Schema Draft 2020-12 keywords. `omega_engine_woland/infrastructure/providers/anthropic_messages.py` (`provider_output_schema` / `provider_response_schema`) strips `UNSUPPORTED_SCHEMA_KEYWORDS` (`minimum`, `maximum`, `exclusiveMinimum`, `exclusiveMaximum`, `multipleOf`, `minLength`, `maxLength`, `maxItems`, `uniqueItems`, `minProperties`, `maxProperties`, `pattern`, `$id`) and lifts `answer.$defs` to the root (refusing `STRUCTURED_SCHEMA_DEFS_COLLISION`) before sending `output_config.format.schema` to Anthropic.
  - Meanwhile, the host retains and validates against the **full unprojected schema** (`declared_answer_schema` in `omega_symbol_game_runtime/src/pfp_task_turn.rs`, which strips only the host-assigned `urn:pfp:answer:<sha256>` `$id` after verifying its digest and recomputes `input_sha256` against the complete public schema). Thus provider API compatibility never weakens host validation.

---

## 4. Mistake Mining & Iterative Sparsification

PFP turns model failures into deterministic structural constraints, mined operands, and anti-patterns through four complementary mechanisms `[EXISTING_OBSERVED]`.

### 4.1 `WF3` & `pfp_operads::mining` Two-Pass No-Answer Pre-Mining `[EXISTING_OBSERVED]`

- **Pass 1 (`MiningContract` in `wf0003/workflow.py` + `pfp_operads/src/mining.rs`):**
  - The miner receives `seed_prompt` and `stimulus(spec["input"])` with explicit instructions **not to solve** the task, returning only `operad_candidates` (at most 2), `focus_slots`, `failure_triggers`, and `l2_guidance` (`concrete_spans`, `parameter_bindings`, `instantiated_arguments`, `preservation_obligations`).
  - `pfp_operads::mining::mining` enforces a strict **digit-outside-quote screen** (`digit_errors`): any `\d` in any string field other than `source/quote` triggers `NUMERICAL_GUIDANCE_FORBIDDEN:<json_pointer>`, blocking answer leakage from Pass 1 into Pass 2.
  - It simultaneously validates `DUPLICATE_MINED_OPERAD_ID`, `MINED_ARITY_MISMATCH` (`arity == source_colours.len()`), `MINED_SOURCE_QUOTE_MISSING` (`op.source.found_in(&request.sources)`), `MINED_WITNESS_REF_UNKNOWN`, `DUPLICATE_L2_GUIDANCE_SLOT`, `MISSING_TASK_L2_GUIDANCE`, and `L2_SOURCE_QUOTE_MISSING`.
  - Screened output is frozen with `freeze_attachment()` (`status: "UNVERIFIED_MINED_CANDIDATES"`, SHA-256 verified by `verify_attachment()`).
- **Pass 2 (`SolverContract`):**
  - Receives `pfp_mined_attachment` alongside the task under `solver_response_schema`, which in `WF5` pins `source_colours`, `target_colour`, `arity`, `witness_refs`, and quote enums via JSON Schema `const` / `enum` constraints.
  - `pfp_operads::mining::reuse` matches `(source_colours, target_colour, arity)` signatures across mined and emitted candidates without prose parsing.

### 4.2 Turn-Driver Strict Descent & `CemeteryRowV1` (`driver.rs`) `[EXISTING_OBSERVED]`

In `omega_symbol_game_runtime/src/driver.rs`:

- `step_with_replay(state: &EngineTurnStateV1, candidate: &DriverMovePacket, replay: &impl TurnReplay) -> StepOutcome` enforces strict componentwise non-increase with at least one strict decrease on `(Phi1, Gamma2, open_defect_count)`.
- `ReplayedTurn` deliberately omits `Deserialize` so candidate JSON cannot fabricate measurements. The host verifies `before_*` state parity (`REPLAY_BEFORE_STATE_MISMATCH`), `checker_id` + 64-hex `receipt_sha256` (`REPLAY_PROVENANCE_REQUIRED`), `defects >= open_obligations.len()` (`REPLAY_OBLIGATIONS_INCONSISTENT`), and candidate-declared metric honesty (`DECLARED_METRICS_MISMATCH`).
- Every failed, unverified, malformed, or non-descending move is routed to `StepOutcome::{RejectedMalformed, RejectedUnverified, RejectedNonDescent}` carrying a `CemeteryRowV1` (`metrics_verified`, `phi1_before/after`, `gamma2_before/after`, `rejection_reason`, `authority_effect: "None"`). Valid descents emit a hash-chained `DdcStepRowV1` (`assign_letter`, `compute_ddc_row_hash`) and advance `EngineTurnStateV1`.

### 4.3 Whole-Corpus Self-Digestion (`self_digestion.py`) `[EXISTING_OBSERVED]`

`omega_engine_woland/use_cases/self_digestion.py` mines finished run bundles (`summary.json` under `retained_context` or `source_history`) into typed `oewas.typed-capability.v1` lessons (`kind` in `{rule, anti_pattern, helpful_pattern}`):

- Proposals pair a structured `Detector` (host facts: `role`, `failure_code`, `blocked`, `check_failed`, `reply_repaired`, `native_all_pass`, `finding_regex` `<= 200` chars; role-only detectors refused with `DETECTOR_REFUSED`) with a future `Outcome` (`SEAT_BLOCKED`, `FAILURE_CODE`, `HOST_CHECK_FAILED`, `REPLY_REPAIRED`, `NATIVE_GATES_NOT_ALL_PASS`).
- `validate()` replays the rule over the **entire** retained `corpus` (`load_corpus`):
  1. Cited `evidence` refs (`run_id#index`) must match `detector` and satisfy `outcome.holds_after(run, index)` (strict temporal ordering `observations[index + 1:]` so a detector never predicts itself).
  2. Refuses vacuous rules firing in every run (`VACUOUS`), any counterexample (`COUNTEREXAMPLE`), and duplicate signatures (`DUPLICATE`).
  3. Requires `len(support) >= MIN_SUPPORT_RUNS` (`2` distinct runs) for `ADMITTED`; single-run support stays `CANDIDATE`.
  4. Terminates at `MAX_PASSES = 5` or fixed point (`admitted_this_pass == 0`), emitting `admission: "Unadmitted"` (`authority_effect: "None"`) guidance lessons rather than gates.

### 4.4 `omega_woland_bench/src/learn/` (`WCold` -> `WWarm`) `[EXISTING_OBSERVED]`

`omega_woland_bench` (Exam Lane 1: disguised $\mathbb{Z}_2$ sign/gauge tasks across `math`, `physics`, `alliances`, `ledger` + Condorcet controls) implements closed-loop learning from extraction mistakes:

1. **Mine (`learn/mine.rs`):** On any settled `WCold`/`WWarm` failure where `grade != CorrectWitnessed` and `!extraction.exact`, `mine()` diffs the model's `AnswerCarrier` against the settled `KeyLine` truth, identifies `misread_words` (e.g., flipped vs same relation cue words), builds targeted extraction rules (`missed_edges`, `extra_edges`, `flipped_relations`, `unknown_names`), hashes the text into `OperandText { id, text, cue_pattern }`, and creates an `AntiSkillSpecV2::propose` (`FailureClass::StructuralNonFit`).
2. **Thymus Screen & Dual Reproduction (`learn/warm.rs`):** `self_panel` generates `PANEL_SIZE = 24` unseen Condorcet controls + fixed system/schema prompts and screens the candidate through `omega_epistemic_immune_system::thymus::ThymusGate` (`ThymusVerdict::Survived` required). `reproduce_twice` verifies that both `host_solve` (`omega_homology::GraphCohomologyF2`) and `host_solve_independent` (`omega_symbol_game_runtime::f2::GaugeBoard`) reproduce the exact recorded failure grade on the model's carrier.
3. **Rule-A Admission (`learn/formulary.rs`):** `BenchFormulary::admit_rule_a` enforces `manifest::ADMISSION_RULE_A_SHA256` (`Some("e3529ca14085de58bcac3ee3488ea10378c446288c85612860d80f60acb3fa64")`), `issuer != item.producer` (`ISSUER_IS_PRODUCER`), `reproduced == true`, and `Formulary::admit_with_receipt`.
4. **Warm Injection & PCIV Lineage (`learn/warm.rs`):** In `WWarm`, `select_from` injects up to `MAX_OPERANDS = 3` cue-matched operands within `MAX_OPERAND_TOKENS = 1200` (`<<operand id=...>>...<</operand>>`) and logs `PromptNode` + `RepairStep` records in `omega_prompt_civilization`.
5. **Cross-Disguise Transport & Exact Reuse (`learn/transport.rs`, `learn/reuse.rs`):**
   - T6 transfer (`transport()`) rewrites quoted source relation words into target disguise words via host-owned `RELATION_ROLES` (`[OPEN_RESIDUAL]`: lexical host transport, not model-learned transfer).
   - T9a composite reuse (`ReuseIndex::from_ledger`) indexes byte-exact `instance.text` hashes whose *every* graded `WCold`/`WWarm` triple was `CORRECT_WITNESSED`, serving cached `BenchAnswer`s with zero model calls.

### 4.5 How Mistakes Iteratively Tighten Future Prompts & Schemas `[EXISTING_OBSERVED]`

Across `WF1`–`WF5` and `WCold`->`WWarm`->`HostOnly`, mistakes do not accumulate as sprawling prose warnings in `AGENTS.md`:

- **Syntax/omission failures** (`WF1`) $\to$ **full-slot accounting + literal source quotes** (`WF2`).
- **Arithmetic hallucinations** (`WF2`) $\to$ **two-pass no-answer pre-mining with digit refusal** (`WF3`).
- **Single-model blind spots** (`WF3`) $\to$ **5-agent LGGR boundary checks + frozen host profile** (`WF4`).
- **Prose drift on structured tasks** (`WF4`) $\to$ **closed `packet.ebnf` lowering + JSON Schema `const`/`enum` pinning** (`WF5`).
- **Domain misreads (`WCold`)** $\to$ **cue-matched `SkillOperandV1` injection (`WWarm`) + exact `ReuseIndex` (`T9a`) / `HostOnly` solving**.

---

## 5. Declarative Templates, 11 Stages, 20 Modes, 22+3+10 Gates, and DPO/Rewriting

### 5.1 Separation of Declarative YAML (`AuthorityEffect: None`) from Compiled Enforcement `[EXISTING_OBSERVED]`

In `[ANOMALON_1ccfd859cc]`, `omega_engine_pfp/infrastructure/yaml/` holds the declarative specifications, explicitly typed in `pfp_data_types.yaml` (`meta.schema: pfp.data-types.v1`, `yaml_parser_profile: yaml_1_2_strict_boolean_literals`, `consumer_envelope_policy: rop_result_required_no_bare_dict_projection`). Records purely descriptive in YAML carry `cross_language: INTENTIONALLY_ABSENT`, while cross-language contracts carry `cross_language: BOUND_TO_NATIVE` (e.g., `PfpNormalFormContract` -> `omega_contracts::normal_forms::NormalFormContract`, `RopConsumerEnvelope` -> `omega_symbol_game_runtime::canonical::CanonicalValue` / `Result`).

### 5.2 The 11-Stage Pipeline (`stages/controller.yaml`, `stages.py`, `host_stages.rs`) `[EXISTING_OBSERVED]`

`stages/controller.yaml` (`version: pfp-staged.0.3`, `public_stage_count: 11`, `source_golden_sha256: 9dc28c250ede23de15480296de0650692dc7c0345a1e48ca3e04add431a15b6c`) and `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/stages.py` define a strict directed pipeline where host and model turns are separated:

| Stage | Name | Executor | Seat (`SEAT_BY_STAGE`) | `requires` (`MINIMUM_STAGE_INPUTS`) | Enforcement & Key Contract |
|---:|---|---|---|---|---|
| **1** | `admit` | `host` (model repair only if missing decl.) | — | `[]` | `host_stages::admit`: checks `DECLARATION_KEYS` (`grammar`, `equality_test`, `coefficient_profile`); model turn produces `Stage1Response` (`AdmissionProposal`, `AuthorityEffect: None`). |
| **2** | `ideation` | `model` | `seat_begemot` | `[1]` | `Stage2Response`: 5–7 `IdeationCandidate`s with `check_without_llm: bool`. |
| **3** | `audit` | `model` | `seat_koroviev` | `[1, 2]` | `Stage3Response`: `AuditItem` routing (`extract`, `hold`, `reject`) with `source_quotes`. |
| **4** | `l2_extraction` | `model` | `seat_begemot` | `[2, 3]` | `Stage4Response`: `candidate_id`, `coefficient_profile`, `source_quotes`, `missing_fields`, `candidate`. |
| **5** | `evaluation` | `host` | `seat_woland` | `[2, 4]` | `Stage5Response` + `InputContract`: host-only evaluation (`host_verdict`, `exact_checks_passed`, `surviving_candidates`). |
| **6** | `adversarial` | `model` | `seat_margarita` | `[2, 4, 5]` | `Stage6Response`: `ChallengeItem`s where `expected_accept` is a hypothesis, never a host verdict. |
| **7** | `challenge_replay` | `host` | — | `[4, 5, 6]` | `Stage7Response`: replays Stage 6 witnesses into `ReplayOutcome` (`OPEN_OBSTRUCTION`, `CONTROL`, `DISCARDED`). |
| **8** | `selection` | `host` | `seat_the_master` | `[5, 7]` | `host_stages::select`: `STAGE5_SURVIVORS_LESS_STAGE7_OBSTRUCTIONS`; `> 1` survivor fails with `SELECTION_NEEDS_MASTER_TURN`. |
| **9** | `receipt` | `host` | — | `[1, 5, 7]` | `host_stages::receipt`: terminal in `{BLOCKED_BY_EVIDENCE, OPEN_OBSTRUCTION, VERIFIED, VERIFIED_WITH_RESIDUALS}` + closed `OBLIGATION_CODES` (`ADVERSARY_CHECKED_NOTHING`, `DECLARATION_FROM_MODEL_REPAIR`). |
| **10** | `hand_off` | `host` | — | `[9]` | `Stage10Response`: **`authorized_by: Literal[None]`** (human promotion firewall). |
| **11** | `evidence_plan` | `model` | — | `[9]` | `Stage11Response`: plans `next_seed` only when Stage 9 marks `diagnostic_only == true`. |

*(Note: `pfp_data_types.yaml` lines 1668 & 1726 still list `maximum: 8` / `default: 8` on legacy `PfpStageFile`/`PfpStageController` while `PfpStageName` at line 1618 lists all 11 stages—an internal YAML schema drift flagged for cleanup.)*

### 5.3 The 20 Canonical Modes (5 Clusters), Templates & Representation Rewrites `[EXISTING_OBSERVED]`

`modes/modes_manifest.yaml` (`manifest_version: "2.0.0"`) partitions the **20 operational modes** (`mode_01_*`..`mode_20_*`) into **5 clusters**:

- **Cluster I — Carrier & Representation (`[1, 2, 6, 15]`):** `1` Hieroglyphics & Glyph Alphabets (`SYM SYS`), `2` Packets & Sealed Envelopes, `6` CoT Scratchpad Boundary Probes, `15` Interactive TUI / REPL Live Board.
- **Cluster II — Internal Steering (`[3, 4, 5]`):** `3` Attention Head & Logit Steering, `4` Epistemic Antibody Injections, `5` Skill Injection & Operad Morphisms.
- **Cluster III — Group & Cochain Structure (`[7, 8, 12, 13]`):** `7` $S(n)$ Permutation & Braid Equivariance, `8` Discrete Cochain Involutions & Sign Cancellation, `12` Simplicial Triangulation & Deficit Geometry, `13` Normal Form Confluent Chase (`0NF -> 6NF`).
- **Cluster IV — Dialectical & Adversarial (`[10, 11, 14, 16, 17, 20]`):** `10` Cemetery DAG Mining, `11` Woland Adversarial Tribunal & Dialectic Bouts, `14` Fail-Closed Typed Refusal as the Winning Move, `16` 4E Cognitive Autopoiesis & Sense-Making, `17` Polygraph Confluence & Multi-Examiner Consensus, `20` Multi-Agent Debate & Weak-to-Strong Oversight.
- **Cluster V — Foundational Mechanization (`[9, 18, 19]`):** `9` Lean 4 Proof Kernel Elaboration, `18` `MUB(6)` Moduli Variety & Orthogonal Basis Play, `19` Genesis First-Cut `<arb>` Marking.

Supporting declarative catalogs under `infrastructure/yaml/`:
- **Prompt Templates & Representations:** `prompts/prompt_template.yaml`, `prompts/templates/template_p_star_family.yaml`, `template_operad_categorical.yaml`, `template_operad_compressed.yaml`, and 8 representation templates under `prompts/reprs/` (`template_repr_{cochain,diagram,egraph,operadic,raw,relational,structured,symbolic}.yaml`).
- **Schema Register (`schemas/schema_register.yaml`):** 9 Draft 2020-12 JSON envelope schemas (`candidate_artifact_v1`, `code_change_proposal_v1`, `code_rewrite_packet_v1`, `evaluation_receipt_v1`, `llm_turn_v1`, `packet_envelope_v2`, `rust_prime_host_{description,outcome,request}_v1`) + 4 grammar schemas (`DDC-TAPE-PACKET-v1.0`, `LGGR-DEFECT-PACKET-v1.0`, `PRIME-TRIAD-PACKET-v1.0`, `WDP-DEMARCATION-PACKET-v1.0`).
- **Stage Transition Contract & Taxonomy:** `contracts/pfp_stage_transition_contract.yaml` (preconditions `prime_000_admission`, `carrier_support`; postconditions `retraction_invariance`, `monotone_defect`; invariants `Diagonal excision`, `Nilpotency: d1 @ d0 == 0`, `Dual feasibility`) and `taxonomy/claimed_moves.yaml` (7 moves: `ATTACH_2CELL`, `REMOVE_1CELL`, `CONTRACT_EDGE`, `GAUGE_TRANSFORM`, `LIFT_CARRIER`, `REFUSE_DESCENT`, `REWRITE_EXPRESSION`).

### 5.4 The 22 Primary + 3 Empirical + 10 Intergates (`gates/gate_register.yaml`) `[EXISTING_OBSERVED]`

`gates/gate_register.yaml` indexes **35 gate files**:
- **22 Primary Character Gates (`PFP-01-HELLA` .. `PFP-22-RATSLAYER`):** e.g., `PFP-01-HELLA` (cold syntax / Prime 000), `PFP-02-KOROVIEV` (Nocebo plunge / LGGR), `PFP-03-BEGEMOT` (9-dot gauge break), `PFP-04-AZAZELLO` (scope/resource assassin), `PFP-05-ABADONNA` (zero-backdoor annihilator), `PFP-06-MARGARITA` (primal-dual evaluator), `PFP-07-THE-MASTER` (constructive mechanization), `PFP-08-BEZDOMNY` (Lamarckian scar chronicler), `PFP-09-BENGALSKY` (anti-hype razor), `PFP-10-ANNUSHKA` (boundary fuzzer), `PFP-11-STRAVINSKY` (DDC `M` quarantine), `PFP-12-PILATE` (anti-cowardice), `PFP-13-WOLAND` (reality gatekeeper), `PFP-14-NATASHA` .. `PFP-22-RATSLAYER`.
- **3 Empirical Benchmark Gates (`PFP-EMP-GATE-001..003`):** Token amortization (`LT`), injection containment (`GTE`), e-graph preservation (`EQ`).
- **10 Transition Intergates (`PFP-IG-01-FLOW-BAND` .. `PFP-IG-10-TERMINAL-REALITY-TETHER`):** Govern transitions between primary gates against flow drift, KL surprise collapse, manufactured consensus (`PFP-IG-07-MANUFACTURED-CONSENSUS`), false urgency, and ungrounded claims.

In compiled Rust, `omega_woland/src/primary_gates.rs` and `intergates.rs` embed these 35 YAML definitions via `include_bytes!` and evaluate exact `BigRational` predicates over `model_json::GATE_PAYLOAD`.

### 5.5 DPO & Bounded Rewriting (`SessionACSet`, `rewriting/`) `[EXISTING_OBSERVED]`

1. **`SessionACSet` (`omega_engine_woland/infrastructure/session_acset.py`):**
   - Encodes an entire `TeamworkRun` (`<= 32 MiB`) into a `FiniteACSet` graph paired with `SourceDocument` chunks (`16,384` chars each), preserving every original field and observation SHA-256.
   - `insert_session_hint` performs a single $L = K$ root-preserving DPO attachment (`HINT_RULE_ID = "woland_session_hint_v1"`), keeping all original parts/links in `protected_parts`/`protected_links` and delegating execution to Rust `finite_dpo_evaluate` (`omega_solvers::cert_normal_forms::finite_dpo`).
   - `hint_pushout_correspondence` verifies old+one-fresh occurrence coordinates, and `insert_checked_session_hint` evaluates `BqnfValidator` (`Decision == "Preserve"`, `authorized == False`) before rechecking the original task.
2. **Bounded Joinability & Critical-Pair Rewriting (`omega_symbol_game_runtime/src/rewriting/`):**
   - `reduction.rs` and `peak.rs` enforce `HOST_PEAK_STEP_BUDGET = 10_000` expansions and `HOST_PEAK_TERM_CHARS = 8_192` chars per term (producer `step_budget` cannot exceed host caps).
   - `evaluate_peak_pinned` separates producer testimony (`steps_inspected`, `join`) from host BFS closure (`host_expansions`, `ExhaustionBasis::ClosedReachableSets`) and requires `PresentationPins`—a type that **deliberately lacks `Deserialize`** so producers cannot forge pinned rewrite presentations. Unpinned producer presentations are downgraded on `PeakEvaluation::token()` to `TOKEN_SELF_CONSISTENT_ONLY` alongside obligation `FW-PRESENTATION-UNKNOWN`.

### 5.6 Resolving the 36-File YAML Duplication & `PFP-07-THE-MASTER` Drift `[PROPOSED_DESIGN]`

Direct inspection confirms two concrete defects in `[ANOMALON_1ccfd859cc]`:

1. **36-File Byte-Identical Gate Duplication:** `omega_engine_woland/the_master_and_margarita/gates/` (`36` `.yaml` files: `22` primary + `3` empirical + `10` intergates + `gate_register.yaml`) and `omega_engine_pfp/infrastructure/yaml/gates/` (`36` `.yaml` files) are byte-identical (`0` SHA-256 diffs). Currently `omega_woland/src/{primary_gates.rs,intergates.rs}` embed the `omega_engine_pfp` copy via `../../../../omega_engine_pfp/...`, while `omega_woland/src/scene_plan.rs` embeds `omega_engine_woland/the_master_and_margarita/scene_plans/teamwork_retinue_order_v1.json`.
   - **`[PROPOSED_DESIGN]` Resolution:** Establish `omega_engine_pfp/infrastructure/yaml/` as the single declarative source (or move all declarative specs into one dedicated leaf spec crate `omega_retinue_specs`—explicitly **not** `omega_contracts/build.rs`, because `omega_contracts` sits upstream of `omega_certifiers`, `omega_state`, `omega_context_verify`, `omega_mub`, and `omega_id_run` and would force workspace-wide rebuilds on any prompt/gate edit). Delete the duplicate `omega_engine_woland/the_master_and_margarita/gates/` copy after updating `the_master_and_margarita/` loaders to read from the canonical package.
2. **`PFP-07-THE-MASTER` vs `PFP-07-MASTER` Naming Drift:** `gate_register.yaml:30` and `07_the_master_manuscript_truth.yaml:1` declare `gate_id: "PFP-07-THE-MASTER"`, whereas `gate_register.yaml:127,132` (`PFP-IG-07-MANUFACTURED-CONSENSUS`, `PFP-IG-08-QUARANTINE-RECOVERY`) and `intergates/07_manufactured_consensus_audit.yaml:4,27` reference `"PFP-07-MASTER"`.
   - **`[PROPOSED_DESIGN]` Resolution:** Canonicalize all intergate `transition_to` and `transition_rules` references to `"PFP-07-THE-MASTER"` (keeping `"PFP-07-MASTER"` only in an explicit legacy-alias lookup table if replay of pre-canonicalized historical logs requires it, and adding a compile-time/CI graph-referential integrity test verifying every `transition_from`/`transition_to` resolves to a declared `primary_gates[].gate_id`). Also update `pfp_data_types.yaml` lines 1668 & 1726 (`maximum: 8` / `default: 8`) to `11` to match `PfpStageName` and `stages/controller.yaml`.

---

## 6. White-Box / Grey-Box 5-Seam Mechanisms (`WF54`) & Empirical Reality

### 6.1 The 5 Physical Intervention Seams (`llm_mechanisms.py`, `wf54_offline/controls.py`) `[EXISTING_OBSERVED]`

`experiments/pfp/pfp_core/llm_mechanisms.py` and `omega_engine_pfp/workflows/wf54_offline/controls.py` implement and test five intervention seams inside an LLM call lifecycle, all bounded by `AuthorityEffect: None`:

1. **Seam 1 — Sampling Quotient (`SamplingConfigV1`, `evaluate_sampling_seam`):**
   - Regulates `temperature` $\in [0, 2]$, `top_p` $\in (0, 1]$, `n_samples` $\in [1, 16]$, and `seed` $\ge 0$ in exact `Fraction` under a shared `WholeRunBudget`.
   - Collapses redundant $T = 0$ replicates (`effective_draws = 1`) via operadic trace quotienting (`quotient_workflows`).
   - Contrasts `greedy_first`, `majority_vote`, and `certificate_first`: when 3 of 4 draws emit an unreduced modal answer (`{"answer":"2/4"}`) and 1 emits `{"answer":"1/2"}`, `majority_vote` delivers the uncertified modal error (`DELIVERED_UNCERTIFIED`), whereas `certificate_first` returns only a draw passing `HostOracleContext` (`HOST_CERTIFIED`) or refuses (`NO_CERTIFIED_SAMPLE`).
2. **Seam 2 — Token-Trie Logit Masking vs. Layer-3 Oracle (`LogitGrammarControllerV1`):**
   - Compiles a SHA-256-pinned finite-language `token_trie` (`CARRIER_MASK`, `LOGIT_BIAS` $|b| \le 1000$, `JSON_SCHEMA`, `GBNF`) and checks `DecodeControlReceipt` / `DecodeControlReceiptV2` via `verify_decode_receipt_exact` (matching Rust `decode_control.rs`).
   - Demonstrates the **Layer-2 vs Layer-3 separation**: token-trie masking enforces `wire_syntax_valid = True` (`layer2_verdict["status"] == "PASS"`) on Call 1, yet an on-grammar wrong-math JSON reply still passes Layer 2 and requires Layer-3 `HostOracleContext` to reject (`semantically_certified = False`).
3. **Seam 3 — Host-Controlled C006 Scratchpad + AM-4 / Treg (`HostScratchSessionV1`):**
   - Replaces unbounded CoT history (`render_cot_prompt`) with a bounded `O(|E| + b_1)` ledger (`render_ledger_prompt`, retaining only `last_two_turns`), tracking exact cycle residuals and $\Phi_1 = \sum_c |r_c|$ over $K_4$ ($b_1 = 3$, descending $\Phi_1: 7 \to 4 \to 1 \to 0$).
   - `detect_stationary_attractor_exact` implements exact `AM-4` attractor detection (`RepeatedCut`, `RepeatedSettledAssert`, matching Rust `scratch_board.rs`) coupled with a `Treg` circuit-breaker (`treg_suspended = True` when detector firings exceed `treg_firing_ceiling = 3`, stopping false-alarm escalation).
4. **Seam 4 — Eager Attention Probing & Steering (`OpenWeightMechanismRunnerV1`, `evaluate_attention_intervention_gate`):**
   - Resolves transformer layers across both `Llama`/`Qwen` (`model.model.layers`) and `Gemma 4` (`model.language_model.layers`) in eager attention mode, supporting 4D carrier attention bias, head scaling/ablation, clean-to-corrupted patching, and residual steering against equal-L2-norm random vectors.
   - Enforces EIS `TwoSignalDangerGate`: attention masking (`authorize_mask = True`) requires both Signal 1 (`distractor_mass > danger_tau`) and an allowlisted Host Signal 2 (`host.public_smoke` with `host_refusal_on_unmasked = True`). Passing `host_observer_id = "attention_probe"` refuses with **`TWO_SIGNAL_COLLAPSE`**.
5. **Seam 5 — Receipt-to-LoRA DPO (`ReceiptToWeightPipelineV1`, `LowRankWeightAdapterV1`):**
   - Extracts `VerifiedReceiptTripleV1` pairs from `(w1, l1)` run receipts where `w1` passed `HostOracleContext`, `ProtectedContract` fences, and `ThymusGate`, and `l1` failed the same host oracle on the same seed.
   - Enforces 7 negative contamination refusals: prompt-text holdout overlap, task-ID holdout overlap (`HOLDOUT_CONTAMINATION_REFUSAL`), PCIV tainted lineage (`TAINTED_LINEAGE_RECEIPT_REFUSED`), uncertified `chosen`, `chosen` violating `ProtectedContract`, `chosen` matching `ThymusGate` anti-pattern (`TODO_STUB`), and the **witness multiplicity guard** (`ALTERNATIVE_VALID_WITNESS_NOT_REJECTED` when `l1` also passes the host oracle). Compiles SFT/DPO JSONL bound by `SealedCausalWitness`.

### 6.2 Honest Empirical Controls & Negative Findings `[EXISTING_OBSERVED]`

| Source Study | Sample / Scope | Observed Quantitative Outcome | Governing Design Constraint |
|---|---|---|---|
| **`WF52` Finite-QM Benchmark** (`wf52_finite_qm_benchmark/README.md`) | `24` live graded runs (`USD 0.055614` settled spend) | Best score `88/100` (DeepSeek self-critique vs `83/100` direct); **every delivered answer retained mathematical errors** (`0/24` fully error-free). Carries pre-existing `NATIVE_BINARY_CHANGED` custody path drift (`dag\benchmark\...`). | LLM replies remain untrusted proposals regardless of self-critique or intermediate checks. |
| **`WF53` Industry Replacement Benchmark** (`wf53_industry_replacement_benchmark/README.md`) | `6` arms $\times$ `4` coding tasks (offline policy matrix; live campaign prepared, not run) | Leaving out `~5.6k` tokens of industry rules/skills cut estimated tokens **`4`–`11x`** at equal correct counts (`6/7` on `t1, t2, t4`; `5/6` on `t3`). However, **`pfp_eis_pciv_regulated` achieved `0` delivery delta** over `direct_with_public_checks` offline because `TwoSignalDangerGate.decide()` holds only when host danger (`Signal 2`) fires. | The primary accuracy lever observed is **public host checks + 1 bounded repair**; offline EIS/PCIV filtering adds zero delivery delta without live host danger signals. |
| **Absorbed Swarm Experiments R1–R4** (`absorbed_swarm_experiments.md`) | R2–R3: `400` generated tasks, `5` Haiku seats, `4`-unit budget; R4: 5-agent pilots | **R2:** Enforcing LGGR in deterministic host rules yielded **`+0.268`** accuracy (95% CI `[0.225, 0.309]`); giving LGGR as in-prompt guidance yielded **`-0.001`** (CI `[-0.013, 0.013]`). **R3:** Fast LGGR made `46` out-of-model false accepts vs `24` for uncertainty reduction. **R4:** Conventional feedback recovered `3/3` faults vs `2/3` for LGGR in the concurrent pilot. | Put mathematical rules in **host logic**, never prompt advice; gate fast selectors behind `out_of_model_guard.rs`; safety came from the shared execution gate, not LGGR receipts. |
| **Compressed Operad Template** (`template_operad_compressed.yaml`) | `7` stored records (`pilot_004`–`pilot_010`) | `18,162` vs `1,270` input tokens (`14.30x` ratio), `7/7` stored lexical flags, explicitly labeled non-semantic (`pilot_008` had zero-output `passed=true`). | Token reduction does not establish semantic validity; independent candidate verification remains mandatory. |

---

## 7. LLM-Free Solving & Learning Path

Once PFP extracts carriers, operational rules, or cochain structures—or when a task already fits a pinned finite substrate—the entire stack degenerates cleanly to **deterministic, zero-LLM host solving and rule learning** `[EXISTING_OBSERVED]`:

```text
  LLM Extraction (WF1..WF5 / WCold..WWarm)            Deterministic Host Path (Zero LLM Calls)
  ========================================            ==========================================
  Task Text --[LLM Extracts Carrier C]-->             Task Text --[ReuseIndex Exact Match (T9a)]--> Cached Checked Answer
                    |                                        | (or direct HostOnly / known substrate)
                    v                                        v
         Host Carrier Check (keyless)                 omega_wdp / omega_solvers / omega_homology:
                    |                                   - GraphCohomologyF2::solve_coboundary / parity_certificate
                    v                                   - GaugeBoard::classify (F2Matrix)
         HostExactSolve (host_solve /                   - exact_solve_l1_primal_dual (Phi1, Gamma2, Xi)
           omega_solvers / omega_functional)            - omega_symbol_game_runtime::rewriting (BFS joinability)
                    |                                        |
                    +--------------------+-------------------+
                                         |
                                         v
                    Failure Mining & Corpus Learning (Zero-LLM or Replay-Admitted):
                      - omega_woland_bench::learn::{mine, self_panel, formulary, reuse}
                      - self_digestion.py (whole-corpus temporal rule verification -> oewas.typed-capability.v1)
                      - pfp_operads::mining::{mining, reuse} (signature matching & ledger loading)
                      - omega_wdp::ddc::motif::mine_ddc_ngrams (n <= 6 motif mining)
```

Concrete LLM-free execution and learning paths observed in `[ANOMALON_1ccfd859cc]`:

1. **`HostOnly` Reference Solving (`omega_woland_bench/src/host_solve.rs`):** Two independent F2 solvers—`host_solve` (`omega_homology::GraphCohomologyF2`) and `host_solve_independent` (`omega_symbol_game_runtime::f2::GaugeBoard`)—decide gauge exactness vs `GlobalH1Obstruction` (`parity_certificate` / `separator`) deterministically with zero model calls.
2. **Exact Mathematical Solvers (`omega_solvers`, `omega_functional`, `omega_wdp`):** Compute exact `BigRational` L1 primal-dual certificates (`exact_solve_l1_primal_dual`, `verify_l1_certificate`), LP/Farkas duals (`WF11`), exact determinants/ranks/LDLT/charpoly (`linear_algebra` actions in `invoke.rs`), and DDC `Phi1`/`Gamma2`/`Xi` functionals without floating-point drift or LLM approximation.
3. **Deterministic Rewriting & Joinability (`omega_symbol_game_runtime/src/rewriting/`, `wf0005/rewrite.py`):** `WF5` lowers `"Calculate the exact sum of ..."` to `packet.ebnf` with `rewrite_provider_calls = 0`; `rewriting::peak::evaluate_peak_pinned` decides single-pair joinability via bounded BFS closure (`ClosedReachableSets`) with zero LLM calls.
4. **LLM-Free Reuse & Corpus Learning:**
   - `omega_woland_bench/src/learn/reuse.rs` (`ReuseIndex::from_ledger`) serves `T9a` composite parts in $O(1)$ by SHA-256 of `instance.text` from prior `CORRECT_WITNESSED` triples.
   - `omega_woland_bench/src/learn/mine.rs` mines `WCold` extraction mistakes purely by host diffing against settled `KeyLine`s, screens via `ThymusGate`, reproduces via dual host solvers, and admits via `ADMISSION_RULE_A_SHA256`—zero LLM calls in the learning pipeline itself.
   - `pfp_operads::loading::load` / `loaded` renders deterministic seed attachments from the failure ledger (`Rules loaded from failure ledger <16-hex-head>:`) with SHA-256 verification.
   - `self_digestion.py` validates `(Detector, Outcome)` rules deterministically over the entire retained run corpus (`2+` runs, `0` counterexamples, strict temporal ordering) before emitting `oewas.typed-capability.v1` lessons.
5. **Deterministic Workflow Family Suite (`pfp_operads`):** `42` `HostedFamily` workflows in `anomalon` execute prompt construction, `SEALED_LEAK` checking, and predicate judging directly in compiled Rust (`pfp_operad family`), alongside `3` CLI-backed workflows (`WF55`–`WF57`) and `3` pure-Python workflows (`WF19`, `WF41`, `WF51`) runnable at zero API cost (`check-all`).

---

## 8. Source & Contract Grounding Table

| Component / Mechanism | Exact Verified Path(s) | Key Symbols / Contracts | Status Tag |
|---|---|---|---|
| **PFP Canonical Types** | `anomalon/omega_engine_pfp/infrastructure/yaml/pfp_data_types.yaml` | `pfp.data-types.v1`, `AuthorityEffect`, `PfpMss0GrammarConstraint` (`38` glyphs), `PfpClaimHygiene`, `RopConsumerEnvelope` | `[EXISTING_OBSERVED]` |
| **11-Stage Pipeline & Human Firewall** | `anomalon/omega_engine_pfp/infrastructure/yaml/stages/controller.yaml`, `domain/bounded_contexts/symbol_game/stages/stages.py`, `omega_symbol_game_runtime/src/pfp_gate/host_stages.rs` | `SPK-001`, `HOST_STAGES = {1,5,7,8,9,10}`, `SEAT_BY_STAGE`, `Stage10Response.authorized_by: Literal[None]`, `admit`, `select`, `receipt` | `[EXISTING_OBSERVED]` |
| **20 Modes & 22+3+10 Gates** | `anomalon/omega_engine_pfp/infrastructure/yaml/modes/modes_manifest.yaml`, `gates/gate_register.yaml`, `omega_woland/src/{primary_gates,intergates}.rs` | Clusters I–V, `PFP-01-HELLA`..`PFP-22-RATSLAYER`, `PFP-EMP-GATE-001..003`, `PFP-IG-01..10`, `PFP-07-THE-MASTER` vs `PFP-07-MASTER` drift | `[EXISTING_OBSERVED]` / `[OPEN_RESIDUAL]` |
| **Byte-Exact Span Rewriting & Wire** | `anomalon/omega_engine_pfp/infrastructure/yaml/rewriting/rewriting_types.yaml`, `workflows/wf0005/{rewrite.py,packet.ebnf}` | `omega.pfp.rewriting.types.v1`, `mss-boundary-v1`, `<<p><v1>(<<role><sN>>)+>`, `WF5_PRESERVATION_FAILED` | `[EXISTING_OBSERVED]` |
| **Untrusted Turn & Artifact Host** | `anomalon/omega_engine/crates_rs/omega_symbol_game_runtime/src/{pfp_task_turn,prompt_artifact,driver}.rs`, `omega_engine_pfp/use_cases/pfp_prompt.py` | `PreparedTaskTurn`, `FORBIDDEN_CONTEXT_KEYS`, `HIDDEN_KEYS`, `FORBIDDEN_AUTHORITY_FIELD`, `CemeteryRowV1`, `step_with_replay` | `[EXISTING_OBSERVED]` |
| **Sovereign Host Dispatcher & Challenge** | `anomalon/omega_engine/crates_rs/omega_symbol_game/src/{invoke,daemon,mcp,challenge}.rs` | `RUNTIME_ACTIONS` (211 actions / 71 adapters), `DaemonRequest`, `UNSUPPORTED_PROTOCOL_VERSION`, `JudgeCommitmentV1`, `CheckerDefectPause` | `[EXISTING_OBSERVED]` |
| **Compact Projection & Shape Shelf** | `anomalon/omega_engine_pfp/{projection,shelf,gate}.py` | `COMPACT_CHAR_BUDGET = 1300`, `CompactContextV1`, `PromptShapeShelf`, `CandidateEvaluationGateV1` (`STAGE_REENTRY_REFUSED`) | `[EXISTING_OBSERVED]` |
| **Projected vs Full Schema** | `anomalon/omega_engine_woland/infrastructure/providers/anthropic_messages.py`, `omega_symbol_game_runtime/src/pfp_task_turn.rs` | `UNSUPPORTED_SCHEMA_KEYWORDS`, `provider_response_schema`, `declared_answer_schema` | `[EXISTING_OBSERVED]` |
| **Pre-Mining & Whole-Corpus Learning** | `anomalon/omega_engine/crates_rs/pfp_operads/src/mining.rs`, `omega_woland_bench/src/learn/*.rs`, `omega_engine_woland/use_cases/self_digestion.py` | `NUMERICAL_GUIDANCE_FORBIDDEN`, `ADMISSION_RULE_A_SHA256`, `relation_roles`, `ReuseIndex`, `oewas.typed-capability.v1` | `[EXISTING_OBSERVED]` |
| **DPO & Bounded Peak Rewriting** | `anomalon/omega_engine_woland/infrastructure/session_acset.py`, `omega_symbol_game_runtime/src/rewriting/{peak,reduction}.rs` | `SessionACSet`, `BqnfValidator`, `HOST_PEAK_STEP_BUDGET = 10_000`, `PresentationPins` (no `Deserialize`), `SELF_CONSISTENT_ONLY` | `[EXISTING_OBSERVED]` |
| **5-Seam Mechanisms & Benchmarks** | `experiments/pfp/pfp_core/llm_mechanisms.py`, `anomalon/omega_engine_pfp/workflows/wf54_offline/controls.py`, `wf52`–`wf54`, `absorbed_swarm_experiments.md` | `SamplingConfigV1`, `LogitGrammarControllerV1`, `HostScratchSessionV1`, `TWO_SIGNAL_COLLAPSE`, `ReceiptToWeightPipelineV1`, R1–R5 | `[EXISTING_OBSERVED]` |
| **YAML & Dispatcher Consolidation** | `experiments/woland/design/01_MODERN_SYMBOL_GAME_PFP.md` (Section 5.6) | Leaf `omega_retinue_specs` crate, single `gates/` owner, `PFP-07-THE-MASTER` reconciliation, `pfp_data_types.yaml` stage bound `11` | `[PROPOSED_DESIGN]` |

---

## 9. Open Residuals & Falsifiable Next Gates

1. **`[OPEN_RESIDUAL]` Permissive Default in `gate.py`:** `CandidateEvaluationGateV1.__init__` defaults `require_parent_verification: bool = False`.
   - **Falsifiable Next Gate:** Flip default to `True` (requiring explicit opt-out test-only flag if retained) and assert that any direct `record_verdict(..., ACCEPTED)` without a parent `VerificationRecord` returns `Err(Refusal(code="VERIFICATION_REQUIRED"))`.
2. **`[OPEN_RESIDUAL]` 36-File Gate YAML Duplication & `PFP-07-THE-MASTER` vs `PFP-07-MASTER` Drift:** Byte-identical `gates/` copies exist in `omega_engine_pfp` and `omega_engine_woland`; `gate_register.yaml` / `intergates/07_*` mix `PFP-07-THE-MASTER` and `PFP-07-MASTER`; `pfp_data_types.yaml` lines 1668/1726 retain `8` instead of `11`.
   - **Falsifiable Next Gate:** Consolidate onto one canonical `gates/` tree (via leaf `omega_retinue_specs` crate), align all intergate targets to `PFP-07-THE-MASTER`, and add a Rust/Python CI check asserting 100% referential closure across `gate_register.yaml` and zero duplicate `gates/` directories.
3. **`[OPEN_RESIDUAL]` Remaining 3 Pure-Python Families + `WF52` Custody Drift:** In `anomalon`, `WF19`, `WF41`, `WF51` remain pure-Python in `workflows/families/layer7.py`; `WF52` retains `NATIVE_BINARY_CHANGED` custody path drift (`dag\benchmark\...`).
   - **Falsifiable Next Gate:** Port `WF19`, `WF41`, and `WF51` to `pfp_operads` as `HostedFamily` modules and verify `pfp_operad family check-all` parity against Python fixtures.
4. **`[OPEN_RESIDUAL]` Generic MCP Payload Schemas & 4 Canonical JSON Encodings & POSIX Sandbox:** `mcp.rs` emits `{"type": "object"}` for most actions; 4 JSON canons coexist across `omega_symbol_game_runtime` / `omega_woland`; `omega_sandbox/src/posix.rs` is unimplemented (`IsolationUnavailable`).
   - **Falsifiable Next Gate:** Generate per-action JSON Schemas from contract definitions in `mcp.rs` (`tool_set_digest` test), reduce active JSON canons to `omega-canonical-v1` + RFC 8785 `JCS` (with explicit legacy-decoder boundary), and keep POSIX execution failing closed until OS namespace/cgroup/seccomp isolation is implemented and escape-tested.
5. **`[OPEN_RESIDUAL]` Live Empirical Verification of `WF53` & `WF54` Seam 4–5:** Offline `WF53` showed `0` delivery delta for `pfp_eis_pciv_regulated` under `TwoSignalDangerGate`, and `WF54` Seams 4–5 have only micro-model / offline tests (`USD 0.00` live spend).
   - **Falsifiable Next Gate:** Execute the pre-authorized `WF53` live campaign (Docker/Vercel OS sandbox) with repeated trials (`>= 5` per task/arm) and run `OpenWeightMechanismRunnerV1` + `ReceiptToWeightPipelineV1` on a pinned local Gemma-4 checkpoint in `eager` mode against held-out tasks.
