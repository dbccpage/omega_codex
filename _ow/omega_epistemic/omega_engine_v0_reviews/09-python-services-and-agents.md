# Python services and agents

Marks: **keep** means a later step can use the function as written, because it computes a check a caller can fail. **adapt** means the shape is usable after the trusted boolean, mock, or lore name is removed. **leave** means it does not check a claim on terms between parties.

This review did not import the tree and did not run it. Nearly every module imports `anomalon_kernel.*`. Nothing here is evidence that the package loads on a current interpreter.

## What this layer is

`application/agents` is an MCP stdio server (`Server("agents-mcp")`) that indexes markdown agent files, serves skill packages, and enqueues workflow commands. `application/services` is a pile of `Engine` subclasses and one-off pipelines: news-claim scoring, blog publishing, code hardening, education content production, a small numpy quantum sketch, and retinue orchestration.

A result has force only on terms between the parties. A receipt records what was checked against those terms. In this tree, many objects named receipt, gate, audit, or verdict store a boolean the caller or an LLM already decided. That is not a check.

`service_lib` is infrastructure, not a claim engine. Its `__init__.py` re-exports `Engine`, `RetryPolicy`, `Status`, `StatusMachine`, `exponential_backoff`, and `MultiEngineAgent`, and warns that `ClaimsEngine` and `EmbeddingEngine` moved. `service_lib/witness.py` is a deprecated star-import of `Witness` from `anomalon_kernel.infrastructure.service_components.witness`. The rest of `service_lib` (gates, fuel gauge, VRAM governor, legacy catkit) was not read line by line.

`marketing/`, `news/`, `scrapers/`, and `job_hunt.py` are out of the current mathematical direction. Marketing is a Semiotic Arbitrage Scanner: `TrendScannerEngine`, `ArbitrageTriggerEngine`, `MarketingLoopEngine`, `KillSwitchEngine`, `SASOrchestrator`, plus WordPress and X posting. News ingestion parses RSS and deduplicates by content hash. Scrapers strip HTML (`t0_scraper.py`: `strip_dross`, `extract_scalars`, `crystallize_to_db`). `JobHuntEngine.audit_posting` regex-counts vibe words against a skill-word list (`_analyze_forensic`), hardcodes `metabolic_score = 1.0`, and `_analyze_ghost` always returns `False`. No claim-check is hiding there.

## Agent runtime

**leave** the MCP product. **adapt** only the pieces named below.

`agents/README.md` describes an SDLC agent catalog (`find_expert`, `get_agent_prompt`, BLOB1/BLOB2 Brier logging, optional Graphiti). The live dispatch table is `server.py` `TOOL_HANDLERS` (line 128) plus `tool_definitions.get_all_tools` (line 23). `tool_definitions.py` declares 72 tools. Families, by handler module:

- Agents: `handle_find_expert`, `handle_get_agent_prompt`, `handle_list_agents`, `handle_record_agent_result`, `handle_get_agent_skills`, `handle_refresh_agent_index`, `handle_health_check`.
- Commitment and outcome (BLOB aliases): `handle_submit_evaluation_start`, `handle_submit_evaluation_end`. Preferred names `submit_commitment` and `submit_outcome` call the same handlers.
- Skills and assignments: `handle_skills_list`, `handle_skills_get`, `handle_skills_render`, `handle_skills_scaffold`, `handle_assign_skill_to_agent`, `handle_bulk_assign_skills`, `handle_update_skill_proficiency`, `handle_record_skill_invocation`.
- Workflow: `handle_start_workflow`, `handle_get_workflow_status`, `handle_enqueue_workflow_command`, `handle_get_pending_workflow_commands`, `handle_get_workflow_events`, `handle_submit_workflow_eval`, `handle_create_daily_sprint`, `handle_find_matching_agent`.
- Content factory: `handle_create_content_item`, `handle_submit_bias_check`, `handle_validate_latex`, `handle_publish_content`, `handle_get_content_status`.
- Ontology layers, memory notes, Graphiti search, education content, hooks, spawn lineage, sentinel alerts, blob congruence, crystallizer scan and lift, autoskill compliance.

`_check_auth` (server.py line 232) returns immediately when `MCP_AUTH_REQUIRED` is false. Auth is a config flag, not a check of the call.

`agent_registry.py`: `validate_agent_frontmatter` requires `name` and `description`. `parse_agent_file` reads YAML frontmatter. `build_index` / `build_merged_index` / `search_agents` are keyword overlap. **leave**. That is a prompt catalog, not terms.

`skills.py`: `validate_skill_slug` and `validate_prefix_filter` reject empty, overlong, URL-encoded, null-byte, and path-traversal slugs against `SAFE_SLUG_PATTERN`. `validate_write_path` and `DENIED_WRITE_PATTERNS` constrain scaffold writes. `verify_rule_009_dual_header` checks two frontmatter blocks. **adapt** the slug and write-path checks if a filesystem skill store remains. They are an operational specification for names, not a mathematical witness. **leave** scaffolding and the dual-header rule.

`result.py` does not define `Ok` / `Err`. It re-exports them from `anomalon_kernel.domain.primitives.result` (line 27). `errors.py` defines `ErrorCode`, `MCPError`, `not_found_error`, `error_response`. **adapt** only as an error envelope. It does not judge a claim.

`event_spine.py`: `SpineEvent` is a frozen record (`event_type`, `subject_type`, `subject_id`, `details`, `blob_hash`). `EventSpine` appends JSONL, rotates at 10 MB, and exposes SQL for `sentinel.observations` via `get_db_insert_sql`. Public writers: `emit`, `emit_result`, `emit_fire_and_forget`, `emit_with_blob`, `emit_with_blob_async`. `query_events` reads the log back. **adapt** as a log seam. A stored event is not a receipt until a later step checks it against stated terms. The sentinel verification worker does not do that (see below).

`worker.py`: `CommandWorker.start` polls `PostgresCommandRepository.get_pending`, deserializes with `deserialize_command`, and runs `CommandDispatcher`. Signal handlers are skipped on Windows (`NotImplementedError`). **leave** the SDLC worker. **adapt** the queue shape only if a future witness runner needs a command log.

`skill_wrapper.py`: `wrap_skill_invocation` submits a prediction (`_submit_blob1`) before a callable and an outcome (`_submit_blob2`) after it. The wrapper comment says `p_success=0.7` when predictions are omitted. The outcome comes from `outcome_extractor` or the call. **leave**. The wrapper records a self-report. It does not compare the skill result to an independent term.

`workflow/` layout:

- `commands/definitions.py`: frozen `Command` with `idempotency_key`. Subclasses: `InitializeWorkflowCommand`, `TransitionStateCommand`, `FinalizeWorkflowCommand`, `SpawnOrchestratorCommand`, `SpawnManagerCommand`, `SpawnSubagentCommand`, `CreateUOWCommand`, `AssignWorkCommand`, `ExecuteWorkItemCommand`, `CollectActivationEvalCommand`, `CollectDeactivationEvalCommand`, `ValidateEvalCommand`, `WriteEvalCommand`.
- `commands/dispatcher.py` routes them.
- `dispatch/`: `governor.py`, `deterministic.py`, `anthropic_executor.py`, `execute_handler.py`, `retry.py`. The README describes three tiers (local Python, local Claude, cloud API). Tier choice is routing, not a check.
- `domain/`: `WorkflowInstance`, events, primitives, value objects (`WorkflowState`, `CommandStatus`, `EvalPhase`).
- `handlers/`: `lifecycle.py`, `spawn.py`, `uow.py`, `evaluation.py`, `primitives.py`, `registry.get_default_handlers`.
- `infrastructure/postgres.py`: command, event, and workflow repositories.
- `learning/`: `pipeline.py`, `metrics.py`, `generator.py`, `registry.py`, `learning_config.yaml`. Not read past the file names.
- `parsers/plan_parser.py`, `backpressure.py`, `workflow_type_steps.py`.

`handlers/brier_calculator.py`: `brier_binary(p, actual)` returns `(p - actual) ** 2`. `compute_brier_scores_v62` averages that over caller-supplied predictions and outcomes. **adapt** the formula. **leave** the protocol. The 0/1 outcome is whatever the caller puts in BLOB2. A score of a self-reported bit is not a witness.

Agent crystallizer (`agents/crystallizer.py`): `Crystallizer.hash_resolution` SHA-256s normalized text. `detect_patterns` counts identical resolution strings in a batch. `upsert_patterns_sql` and `crystallize_sql` write `sentinel.crystallizer_memory` and set `crystallized_at` when `occurrence_count >= 5`. **adapt** the hash-and-count if a later step must notice repeated text. Repeating text five times is not a failed trace and not a proof.

`crystallizer_scanner.py`: `scan_for_crystallized_patterns` builds SQL and then `return Ok([])` (line 208). The caller is told to use `execute_scan(rows)` itself. `generate_hardened_lambda` emits a stub that returns the pattern description as a constant. `submit_for_jester_review` sets `review_status = "pending"` and invents `LAMBDA_CRYSTAL_<hex>`. **leave**. The scan does not read the table, and the stub is not consulted as a failed trace.

## Claim, crystal, and gate path

Two different crystallizers exist. Neither stores a failed trace that a later mathematical step reads.

Service `crystallizer.py` `CrystallizerEngine`:

- `detect_convergence` counts rows that already carry `topic_hash` and `outcome_hash`. Rule of 5 is `count >= 5` on those caller hashes (line 238). It does not re-derive the hash from the resolution.
- `compress_to_lambda` strips comment lines, dedents, and `compile(..., "exec")`. **adapt** the syntax `compile`. That can fail. Stripping comments is not compression of behavior.
- `noether_audit` parses both strings and fails if a `FunctionDef` name or an import name disappears. **adapt** as a structural diff (names in, names out). It is not an invariant of behavior. Comment-stripping cannot drop a function, so the audit mostly restates the previous step.
- `latch_to_disk` writes `crystal_<hash>.py` and checks `target_path.exists()`. **adapt** the exists-after-write check. The file contents are still the caller string.
- `crystallize` chains compress, audit, latch, `UniversalMetaIndex.register`, and a best-effort `MEMORY_BRIDGE.commit_lambda`.
- `SovereignInterceptor.intercept` hashes the user string and, if UMI confidence is at least 0.99, `exec`s the file (`_execute_hardened`, line 533). Path must sit under the parent of `services/` and end in `.py`. **leave** the exec path. A repeated hash is not terms, and executing the stored string does not check it.

`lambda_curator.py` (adjacent; compost language lives here, not in the crystallizer): `evaluate` scores a file with `compute_sbe` (parse, function count, import count, length, docstrings, bare `except`), `code_comment_ratio`, `count_morphisms`, and `compute_duplication`. Failures go to `.compost/` via `_compost` with a `.compost.json` sidecar. A search under `application` shows only `lambda_curator.py` mentions `.compost`. Nothing later reads that directory. **leave**. Archive without a consult is not a receipt.

`content_gates.py` `ContentGateOrchestrator.run_gates` stops on the first failure, in order: `LaTeXValidationGate.check`, `LinkCheckGate.check`, `SBETruthGate.check`, `JesterEngagementGate.check`.

- `LaTeXValidationGate.check` flags empty `$$`, unmatched `$`, and mismatched braces inside matched blocks. **adapt** only as a delimiter balance if math is published. It does not parse TeX.
- `LinkCheckGate.check` records dead links only when `http_client` is set. With the default `None`, every URL passes (line 157). **leave**.
- `SBETruthGate` defaults to `MockEmbedder` and Euclidean distance between outline and paragraph vectors. `GateMode.CALIBRATE` always returns `passed=True` (line 276). ENFORCE compares `max_gap` to `threshold=2.0`. **leave**. Distance in a mock embedding is not truth on terms.
- `JesterEngagementGate.check` asks a model to score the first paragraph 1-5. Missing client, unparsed JSON, and exceptions all return `passed=True` (lines 339, 375, 407). **leave**.

`diamond_press.py` `DiamondPressEngine.process` loops EXPAND, PRUNE, COMPRESS, AUDIT up to `max_iterations`. Expand, prune, and compress are prompts to monkey, jester, and sentinel through `ModelRouter`. `_run_audit` adds 0.5 if `ast.parse` works, then adds points for character length, `import ` count, and the substring `def ` or `class `. It subtracts for the strings `"critical"` and `"major"` in the jester text, for `LimitingCaseChecker.check`, and for `DeterministicTrapDetectors`. **adapt** the `ast.parse` branch only. **leave** the length-and-import score. Longer code is not a better claim.

`diamond_audit.py` `DiamondAuditor.audit` reads `quality_score` and `invariants[].conserved` from `invoker.invoke_phase`. `conserved` defaults to `False` only when the key is missing; a caller boolean `True` is trusted. `_determine_recommendation` returns `"commit"` at `iteration >= max_iterations` even when the score is still below `quality_threshold` (line 70). **leave**.

`god_pipeline.py` `GodPipelineEngine` stages: GENERATE, EXTRACT, HARDEN, RENDER, VERIFY, GATE, PUBLISH. `_stage_generate` calls `education_executor.run_pipeline()` if one was injected, otherwise writes a stub lesson whose body is `This section introduces {topic}` (line 157). VERIFY and GATE are the content gates above, including a default `SBETruthGate(embedder=MockEmbedder())`. PUBLISH is WordPress. **leave**.

`green_synthesis.py` `GreenSynthesisEngine.process` runs four phases and returns `Failure` on the first receipt with `passed=False` (lines 2282-2304):

1. `EnergyAuditor.audit`: AST walk. A function is a parasite if it has no valued return, no `assert` or `raise`, and no call whose name is in `SIDE_EFFECT_NAMES`. Pass requires `utility_ratio >= 0.5` and `parasite_ratio <= 0.3`. **leave** the thermodynamic names. **adapt** only if a later linter wants "function body is `pass`."
2. Constructive proof calls `demiurge.verify_sheaf_condition`, not `SheafValidator`. `SheafValidator` is defined at line 538 (`validate`, `_verify_gluing`, `_verify_existential_proofs`) and is not constructed anywhere in this file. `_verify_gluing` flags a dependency name that is not defined in some other function or class and is not in a small builtin set. That is unresolved-name lint, not a sheaf condition. Type annotations are counted and called existential proofs. **leave**.
3. `EmbodimentChecker.check`: keyword and AST heuristics for hardware limits, `ConfigService`, a documented ritual, and infrastructure-only side effects. **leave**.
4. `DiamondHardener.harden`: `ast.parse`, `_detect_bare_except`, `_detect_type_holes` (raw `Any`), `_detect_non_sovereign_imports` on paths matching `domain[/\\]`, regex counts of `Result[T, E]`, `Ok(`, `Err(`. Non-strict pass is `compliance_score >= 0.8`. **adapt** `_detect_bare_except` and the syntax failure. **leave** the score and the sovereign-import list as a style gate.

After all four pass, `process` still returns `Success` around `demiurge.synthesize` without requiring `verdict.sheaf_valid`. The bus event can say `REJECTED` while the `Result` is `Success` (lines 2324-2344). `DemiurgeOrchestrator.orchestrate` then sets `OrchestrationReceipt.synthesis_passed=True` on that Success path (demiurge_orchestrator.py line 195). **leave** the orchestrator boolean. It does not re-check the verdict.

`adjunction.py`: `mock_translate_en_to_ru` prefixes `"[RU] "`. `CrossLingualAdjunction.measure_fidelity` returns `Score(1.0)` on exact round trip and `Score(0.8)` otherwise. `detect_narrative_split` is `fidelity.value < 0.9`. **leave**. The unit and counit are comments on mock string prefixing.

## Detectors, education, and verification

`cognitive_warfare/`: models `DetectionSignal`, `Bias`, `Exploit`, `SignalComponentMapping` on schema `cognitive_exploits`. `CognitiveWarfareService.detect_signals_in_text` lowercases the text and tests `detection_keywords` by substring (line 313). `get_exploits_for_signal` ignores `signal_code` and returns the top five complete exploits (the parameter is documented unused, line 145). `signal_mappings.yaml` maps codes such as `URGENCY_PAYMENT` and `CELEBRITY_CLAIM` onto dimensions `vagueness`, `authority_appeal`, `emotional_manipulation`, `jargon_overload`, `unfalsifiable`. There is no negative-control field and no control text that must not fire. **leave**. An indicator without a negative control is a keyword list.

`deterministic_trap_detectors.py`:

- `check_textbook_regression`: 4-gram Jaccard above 0.6 against `textbook_corpus_texts`. Empty corpus returns `False`. **leave** until a corpus and a negative control exist.
- `check_conceptual_attractor_loop`: same Jaccard between round N and round N-2. **adapt** as a named repetition indicator. The threshold 0.6 is a constant, not a control set.
- `check_elegant_nonsense`: no digit and one of `beautiful`, `elegant`, `profound`, `unified`, `transcendent`, `harmony`, `symmetrical`, `unification`. **leave**.

`claims_judge.py` `ClaimsJudge.run_once` locks `news.text_blobs`, extracts claims, scores six weights (`falsifiability` 0.25, `specificity` 0.20, `source_attribution` 0.20, `hedging_honesty` 0.15, `emotional_loading` 0.10, `internal_consistency` 0.10) via `_weighted_bullshit_score`, and writes `news.claims`, `news.claim_scores`, `news.subclaims`. With no Anthropic client, `_mock_one_score` stores 0.5 on every dimension (line 263). Parse failure also falls back to that mock. `process` returns `success=True` whenever `run_once` returns (line 497), including after a job was marked failed inside the `except`. **leave**. The number is a model or a constant. It is not a check against terms. `ClaimsEngine` in `claims.py` is a separate stub: split on periods, keep sentences longer than 20 characters, score `min(1.0, len(claim) / 200)`. **leave**.

`education/`: outer `lesson_compiler.py` (`LessonCompiler`), `lesson_factory.py` (`LessonFactory`), `lesson_pipeline.validate_lesson_structure`. Inner package `education/education/`: `parser.SectionParser`, `importer.LessonImporter`, `pipeline.EducationPipelineExecutor`, phases `outline`, `expand`, `compress`, `validate`, `verify`. DB models `Course`, `Unit`, `Lesson`, `Section`. `evolution.py` `EducationEngine` is the same pipeline plus Manim scene names and tasks `generate_atoms`, `render_animation`, `score_content`, `publish_atom`. Atoms A-G are platform clips (tiktok, reel, youtube), not exercises.

`SectionParser` stores `Exercise(number, question, answer, hints)`. No function compares a learner answer to `answer`. `validate_lesson_structure` fails if `title`, `atom_id`, or `atom_type` is missing or `atom_type` is not a `PedagogicalMode`. That is a schema check on a dict, not a lesson a learner can fail. Phase `validate.check_pass` requires agent-supplied dimension scores: overall at least 3.0 and each dimension at least 2.0. Phase `verify.check_pass` is `congruence_score >= 0.8`, and `compute_congruence` is `1 - abs(log_claims - physical_evidence) / max(log_claims, 1)` on two integers the Cartographer agent reports. `parse_output` trusts `congruence_score` from that agent. **leave**. Content production scored by the producer is not a check the learner can fail.

`quantum/`: numpy sketches, not proofs.

- **keep** `synthesis_wizard.verify_density_matrix`: trace near 1, Hermitian Frobenius residual, minimum eigenvalue, and `Tr(rho^2) <= 1`. `all_passed` is the conjunction. A bad matrix fails.
- **keep** `verify_channel_properties` for trace preservation and a purity comparison on the two matrices passed in. The tolerance (`1e-10`) is numerical, not a theorem.
- **adapt** `fidelity`, `trace_distance`, `von_neumann_entropy`, `purity`, `partial_trace`, and the copies in `coherent_error_sim.py` and `surface_code.py`, as numerical helpers next to `verify_density_matrix`.
- **adapt** `surface_code.syndrome_extraction` and `apply_correction` as a 5-qubit stabilizer sketch (`S1 = Z0 Z1`, `S2 = Z1 Z2`). `verify_fault_tolerance` was not read past its signature. Do not treat the file as a fault-tolerance proof.
- **leave** `detect_asi_signal`. It ANDs three caller floats against `MAGIC_GAP_THRESHOLD = 0.1`, `ENTROPY_THRESHOLD = 0.5`, `FIDELITY_THRESHOLD = 0.9`. It does not inspect a state.
- `circuit.py`, `jester_noise.py`, `coherent_error_sim.py`, `wizard_runner.py`, `_fmt.py`, `cartographer_measure.py` are builders and runners around the same matrices. **adapt** only by calling `verify_density_matrix` on their outputs. The runners themselves were not executed.

`verification/lambda_entropy_audit.py`: `LambdaEntropyAuditor.audit` calls `meta6_client.inspect_lambda_universe` if that attribute exists, otherwise `_stub_meta6_inspect_universe`, which sets every redundancy score to 0.0 and returns no clusters. **leave**. `sprint_131_verification.run_sprint_131_verification` chains that auditor to `SymmetryBreakingEngine.analyze_symmetry` from `anomalon_kernel.omega_py.sbe_audit`. The symmetry engine is outside this folder. **leave** the wiring until that engine is a check on stated terms.

`sentinel_service/heartbeat.py`: `SentinelEngine.calculate_compression_ratio` is `len(zlib.compress(utf-8)) / len(utf-8)`, classified as `DEGENERATE`, `HIGHLY_REPETITIVE`, `STRUCTURED`, `INFORMATION_DENSE`, or `NEAR_RANDOM`. **adapt** as a density statistic. It does not say whether a claim holds. `verification_worker.handle_job` sets `events.event_spine.verification_status = 'verified'` for an id and does not read the payload (line 55). **leave**. Stamping verified is not a witness.

`koroviev.py`: `TranslationMode` (`SCAFFOLD`, `FAITHFUL`, `IDIOMATIC`), `TypeMapper`, `FunctionTranslator`, `StructTranslator`, `BindingGenerator`, `KorovievEngine`. The header is a retinue character. The body is a Python-AST to Rust-scaffold translator. **leave** as lore. **adapt** `TypeMapper` only if a later diff checks the Rust against the Python. This file does not check equivalence. The translator bodies were sampled at the type definitions, not line by line.

`retinue/`: `RetinueOrchestrator.run_audit`, `CharacterInvoker`, `ModelRouter`, `Distillery`, `lambda_synthesizer.synthesize_lambdas` (calls the curator compost path), `target_selector.from_paths`, `saga_compiler.compile_saga`, `scenarios.get_scenario`, `scene_converter`. **leave** the characters. **adapt** `target_selector.from_paths` and `ModelRouter` only as seams that pick a file and a model. They do not judge the file. `run_audit` was not read past its signature.

`orchestration/`: `meta_director.meta_director_run`; nested `orchestration/workflow_executor.py` (`WorkflowExecutor`, `StepStatus`, `WorkflowStatus`); `EscalationChain` with numeric thresholds (`step_retries` 3, `story_failures` 2, `quality_gate_failures` 1). **leave**. Escalation counts retries. It does not define the term that failed.

`sdlc/development/gates.py`: `check_planning_gates` returns `[]` always. `check_review_gates` requires `kickoff.md`, `quality_gates.md`, and `sprint_*_plan.md` to exist. `check_execution_gates` requires `review.md` to contain the substring `APPROVED`. `check_retrospective_gates` requires `completion.md`. `enforce_gate` raises `GateViolation` on a non-empty list. DEVOPS_REVIEW and COMPLETE have no checker. **leave** for mathematics. **adapt** only as a file-presence latch for a document workflow. The word APPROVED in a markdown file is a caller boolean in prose.

`external_knowledge_parser.py`: `strip_html`, `parse_pdf`, `read_text_file`, `chunk_content` (4000 characters), `classify_domain` (path keywords such as `qm`, `math`, `sql`), `parse_file`, `make_jsonl_entry`, `run_parser`. **leave** as a corpus ingester. Domain tags are filename tests, not a classification check.

`demiurge_orchestrator.py`: subscribes to `PressCompleted` and calls `GreenSynthesisEngine.process`. See the Success-versus-REJECTED split above. **leave**.

## What may still be useful

- **keep** `quantum/synthesis_wizard.py` `verify_density_matrix` and `verify_channel_properties`. They compute trace, hermiticity, positivity, purity, and channel trace on the arrays given to them, and they can fail. They witness numerical properties of a matrix. They do not witness a theorem, a physical claim, or a learner answer. Pair them with `fidelity`, `trace_distance`, `von_neumann_entropy`, `purity`, and `partial_trace` (**adapt**, same file and the copies under `surface_code.py` and `coherent_error_sim.py`).
- **adapt** `surface_code.syndrome_extraction` and `apply_correction` as a small stabilizer calculation, separate from `detect_asi_signal`.
- **adapt** `green_synthesis.DiamondHardener._detect_bare_except` and the `ast.parse` failure in `harden`, `compress_to_lambda` `compile`, and `noether_audit` name-set diff. Use them as syntax and name-preservation checks. Drop diamond, Noether, and sovereign wording. Do not treat a compliance score of 0.8 as a receipt.
- **adapt** `agents/handlers/brier_calculator.brier_binary` as the formula `(p - actual)^2` only when `actual` is fixed by a term the predictor does not write. As wired, the caller supplies `actual`.
- **adapt** `agents/skills.validate_skill_slug` and `validate_write_path` if skill files remain on disk. They reject path traversal. They do not judge skill content.
- **adapt** `agents/event_spine.EventSpine.emit_result` plus `query_events` as a log. A later step still has to read a failure and compare it to terms. Today the verification worker marks the row verified without reading it.
- **adapt** `deterministic_trap_detectors.check_conceptual_attractor_loop` as a repetition indicator (4-gram Jaccard, threshold 0.6). Add an explicit negative control before calling it a detector. `check_elegant_nonsense` does not qualify.
- **adapt** `content_gates.LaTeXValidationGate.check` only for published math, and only as delimiter balance.

Crystal, diamond, coal, and compost language does not meet the storage test. Convergence counts and UMI hits store repeated successes and then `exec` them. Compost writes a sidecar and nothing in `application` reads it back. Diamond press keeps `phase_history` inside one run. Green synthesis receipts die with the `Result` unless the bus event is stored, and that event can say REJECTED while the `Result` says Success.

## Leave behind

- The MCP server, agent catalog, skill scaffold, workflow command worker, SDLC sprint gates, retinue characters, and Koroviev-as-interpreter.
- `ClaimsJudge`, `ClaimsEngine`, cognitive-warfare keyword scan, job-hunt regex, marketing, news, scrapers, god pipeline, content publishing.
- `CrystallizerScanner.scan_for_crystallized_patterns` (returns an empty list), hardened-lambda stubs, and `SovereignInterceptor._execute_hardened`.
- `DiamondPressEngine._run_audit` length score, `DiamondAuditor.audit` trusted `quality_score` and `conserved`, Jester engagement fail-open, link check with no HTTP client, SBE mock embedder, calibrate-mode always-pass.
- `SheafValidator` (defined, not called), embodiment checks, energy-auditor parasite metaphor, adjunction mock translation.
- Education pipeline and `EducationEngine`. Lessons are generated and then scored by the same agent chain. `Exercise.answer` is stored and never graded.
- `LambdaEntropyAuditor` stub, sprint 131 wiring, sentinel zlib verdict as a truth test, and `handle_job` setting `verified`.
- `detect_asi_signal` thresholds on caller floats.
- `lambda_curator.evaluate` survival by import count, comment ratio, and morphism count, and the unread `.compost` archive.

## Source index

Paths are under `application/`. Line numbers are the definitions or the behavior cited above.

| Path | Mark | Named functions |
| --- | --- | --- |
| `agents/README.md` | leave | MCP catalog, BLOB1/BLOB2 |
| `agents/server.py:128` | leave | `TOOL_HANDLERS`, `call_tool`, `_check_auth` |
| `agents/tool_definitions.py:23` | leave | `get_all_tools` (72 names) |
| `agents/agent_registry.py:85` | leave | `validate_agent_frontmatter`, `parse_agent_file`, `search_agents` |
| `agents/skills.py:56` | adapt | `validate_skill_slug`, `validate_write_path`; leave `scaffold_skill_files` |
| `agents/errors.py:42` | adapt | `MCPError`, `ErrorCode`, `error_response` |
| `agents/result.py:27` | leave | re-export of `Ok`, `Err`, `Result` |
| `agents/event_spine.py:95` | adapt | `EventSpine.emit_result`, `query_events`, `get_db_insert_sql` |
| `agents/worker.py:66` | leave | `CommandWorker` |
| `agents/skill_wrapper.py:216` | leave | `wrap_skill_invocation` |
| `agents/crystallizer.py:42` | adapt | `hash_resolution`, `detect_patterns`; leave SQL latch as a proof |
| `agents/crystallizer_scanner.py:179` | leave | `scan_for_crystallized_patterns`, `generate_hardened_lambda` |
| `agents/handlers/brier_calculator.py:25` | adapt | `brier_binary`, `compute_brier_scores_v62` |
| `agents/workflow/` | leave | `Command` and subclasses, `CommandWorker` handlers, `get_default_handlers` |
| `services/claims_judge.py:65` | leave | `ClaimsJudge.run_once`, `_weighted_bullshit_score`, `_mock_one_score` |
| `services/claims.py:30` | leave | `ClaimsEngine._extract_claims_simulated`, `_score_claim_simulated` |
| `services/crystallizer.py:160` | adapt | `compress_to_lambda`, `noether_audit`; leave `detect_convergence`, `intercept`, `_execute_hardened` |
| `services/content_gates.py:70` | adapt | `LaTeXValidationGate.check`; leave `LinkCheckGate`, `SBETruthGate`, `JesterEngagementGate`, `ContentGateOrchestrator` |
| `services/diamond_press.py:306` | adapt | `ast.parse` inside `_run_audit` only; leave the length and import score and `process` |
| `services/diamond_audit.py:37` | leave | `DiamondAuditor.audit`, `_determine_recommendation` |
| `services/god_pipeline.py:94` | leave | `GodPipelineEngine`, `GodPipelineStage` |
| `services/green_synthesis.py:1557` | adapt | `DiamondHardener.harden`, `_detect_bare_except`; leave `EnergyAuditor`, `SheafValidator`, `EmbodimentChecker`, `GreenSynthesisEngine.process` |
| `services/demiurge_orchestrator.py:79` | leave | `DemiurgeOrchestrator.orchestrate` |
| `services/cognitive_warfare/service.py:293` | leave | `detect_signals_in_text`, `get_exploits_for_signal` |
| `services/cognitive_warfare/signal_mappings.yaml` | leave | signal-to-dimension weights, no negative control |
| `services/deterministic_trap_detectors.py:38` | adapt | `check_conceptual_attractor_loop`; leave `check_elegant_nonsense`, `check_textbook_regression` |
| `services/education/lesson_pipeline.py:22` | leave | `validate_lesson_structure` |
| `services/education/education/phases/validate.py:95` | leave | `check_pass` |
| `services/education/education/phases/verify.py:72` | leave | `check_pass`, `compute_congruence` |
| `services/education/education/parser.py:86` | leave | `Exercise`, `SectionParser` |
| `services/evolution.py:74` | leave | `EducationEngine` |
| `services/quantum/synthesis_wizard.py:396` | keep | `verify_density_matrix`, `verify_channel_properties` |
| `services/quantum/synthesis_wizard.py:794` | leave | `detect_asi_signal` |
| `services/quantum/surface_code.py:460` | adapt | `syndrome_extraction`, `apply_correction` |
| `services/quantum/coherent_error_sim.py` | adapt | `fidelity`, `trace_distance`, `von_neumann_entropy` as helpers only |
| `services/verification/lambda_entropy_audit.py:66` | leave | `LambdaEntropyAuditor.audit`, `_stub_meta6_inspect_universe` |
| `services/verification/sprint_131_verification.py:34` | leave | `run_sprint_131_verification` |
| `services/sentinel_service/heartbeat.py:70` | adapt | `calculate_compression_ratio` as a statistic only |
| `services/sentinel_service/verification_worker.py:48` | leave | `handle_job` |
| `services/adjunction.py:87` | leave | `CrossLingualAdjunction.measure_fidelity`, `mock_translate_en_to_ru` |
| `services/koroviev.py:118` | leave | `TypeMapper`, `FunctionTranslator`, `KorovievEngine` |
| `services/external_knowledge_parser.py:202` | leave | `classify_domain`, `chunk_content`, `run_parser` |
| `services/lambda_curator.py:402` | leave | `evaluate`, `_compost` |
| `services/retinue/` | leave | `RetinueOrchestrator.run_audit`, `CharacterInvoker`, `ModelRouter` |
| `services/orchestration/` | leave | `meta_director_run`, `EscalationChain`, `WorkflowExecutor` |
| `services/sdlc/development/gates.py:54` | leave | `check_planning_gates`, `check_execution_gates`, `enforce_gate` |
| `services/service_lib/__init__.py` | leave | re-exports; not a claim surface |
| `services/marketing/`, `services/news/`, `services/scrapers/`, `services/job_hunt.py` | leave | publishing and regex job audit |

Not read line by line: `workflow/learning/`, retinue saga and scene converters past their function list, `KorovievEngine` method bodies, `EmbodimentChecker` branch bodies, `SheafValidator.validate` past `_verify_gluing`, `surface_code.verify_fault_tolerance`, and `service_lib` other than `__init__.py` and the `witness.py` re-export. Handler modules were identified from `server.py` imports and `handlers/__init__.py`, not by reading every handler body.
