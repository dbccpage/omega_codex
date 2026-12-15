# omega_py

## What this package is

`omega_py` is a detached copy of `anomalon_kernel/omega_py`. The package root re-exports `scan` and `publish_event`. Most modules import `anomalon_kernel` or `anomalon_core`. Neither package is in this tree, so the package does not import as a unit from this folder.

Local bodies fall into four kinds:

- An AST visitor that records rule hits (`bindings.py`).
- String routers and string stores: prompt templates, a phrase lexicon, a categorical name table, a JSON prompt cache, a JSON genealogy log.
- Two YAML-header readers (`self_audit.py`, `omega_engine/formal_claim_extraction.py`) and one in-memory consecutive-hit counter (`reactor_habit.py`).
- Call-throughs to missing Rust (`sbe.py`, `reactor_bridge.py`, parts of `prompt_geometry.py` and `sovereign_bridge.py`).

`omega_engine/` under this package is mostly a second import path. `retinue/` and `omega_engine/python/retinue/` are star-imports of `anomalon_kernel.application.services.retinue`, which is not here. `_archive/` holds the older classical symmetry-breaking code that live `sbe.py` says was removed.

Nothing here is a theorem. Modules name coboundaries, Kan extensions, sheaves, cohomology, and volumes. The local code either counts strings, fills a template, or calls a symbol this tree does not define.

A result in this package has force only where the code states an operation and a comparison. A stored sentence, a named construction, or an enum string is not that.

## Module map

### `__init__.py`

Purpose: package marker. Body is `from .bindings import publish_event, scan` and `__all__`. No computation. `publish_event` does not publish.

### `bindings.py`

Purpose: scan Python files with `ast` and record rule hits. Optional add-on calls to `anomalon_core` are skipped on import failure.

Public types: `Violation`, `CoboundaryResult`, `ScanResult` (TypedDicts), `_ScanResultHolder`. Public functions: `scan`, `scan_legacy`, `scan_rust`, `publish_event`. Classes with bodies: `OmegaChecker`, `ImportGraphExtractor`.

`OmegaChecker` computes. Each `visit_*` appends a dict when a pattern matches. That dict (rule id, path, line, message, severity, suggested fix, `auto_fixable`) is the receipt of the match. The rules are private constants in this file, not terms supplied by a caller.

- Ω000: `SyntaxError` while parsing. Severity ERROR.
- Ω001: import of `random`. ERROR.
- Ω002: subscript whose slice is the name `Any`. WARNING.
- Ω003: calls to `open`, `exec`, `eval`, `input`, `compile`, names bound to a fixed IO-module set, effectful methods on those names, `global`, plus transitive effects if an outside bounty module imports. WARNING.
- Ω004: public function, async function, or class with no docstring. WARNING.
- Ω005: module docstring has no `--- yaml` header. INFO.
- Ω006: numeric literal whose `str` is not in `ALLOWED_NUMBERS` (`0`, `1`, `-1`, `0.0`, `1.0`, `-1.0`, `0j`, `1j`). INFO.
- Ω007: bare `except`. WARNING, `auto_fixable` True.
- Ω008: `import *`. WARNING.
- Ω009: file path contains `domain`, `application`, or `infrastructure`, and an import name contains a layer with a higher index. ERROR.
- Ω010: public function annotation does not contain the name `Result`. INFO.
- Ω011: list, dict, or set default. WARNING.
- Ω012: call to `print`. INFO, `auto_fixable` True.

`_scan_directory` (`bindings.py:626`) walks `*.py`, skips `.venv`, `venv`, `.git`, `__pycache__`, `node_modules`, `.tox`, `external`, and stops at 500 files. Verdict (`bindings.py:678`): any ERROR yields `"Coal"`, else any WARNING yields `"Goo"`, else `"Diamond"`. That is a count of severities. It is not a check against terms. `ImportGraphExtractor` records `(stem, root_module)` edges. A coboundary number is requested only from `anomalon_core.py_compute_coboundary_norm`. There is no Python coboundary.

`scan` (`bindings.py:776`) logs `trace_id` and then calls `_stub_scan`. A dict uses only `files[0]`. Any other value is `str(...)` and treated as one path. The return log writes `step=8`, not the `step` argument (`bindings.py:805`). `scan_legacy` is the real one-path or one-directory scan. `scan_rust` calls `py_scan_file` and, on failure, `_scan_legacy`. The comment at `bindings.py:827` says the Rust scanner checks magic numbers only, and Rust hits are stored with line 0.

`publish_event` (`bindings.py:877`): empty input returns. Otherwise the body is the comment that dispatch would go here. Stub.

### `categorical_router.py`

Purpose: names for ops and domains, a four-entry module table, and a classifier that delegates.

Public: `CategoricalDomain`, `CategoricalOp`, `Tier`, `OmegaGeometry`, `CategoricalSignature`, `Result`, `KernelRouter`, `CategoricalClassifier`, `KERNEL_LAMBDA_REGISTRY`, `OP_DOMAIN_MAP`.

`OmegaGeometry.is_well_posed` is `decidability > 0.7 and intent_clarity > 0.8`. `is_high_quality` is `coherence > 0.8 and entropy < 0.4` (`categorical_router.py:61`). Those compare fields the caller already filled. This module does not compute the fields.

`KernelRouter.get_kernel_anchors` (`categorical_router.py:138`) copies `module` and `lambda_id` for ops that are in the registry. `primitives` and `functions` stay empty lists. The registry has `LIMIT`, `YONEDA`, `COLIMIT`, `SHEAF` only. `KAN_EXTENSION`, `DECOHERENCE`, `ADJUNCTION`, and `PRESHEAF` have no row. `OP_DOMAIN_MAP` maps those same four ops to `LOGIC_CATEGORICAL`.

`CategoricalClassifier.classify` (`categorical_router.py:168`) imports `anomalon_kernel.infrastructure.router.categorical_router.get_router`, calls `route(problem)`, then picks ops by whether `theoretic_equivalent` contains `"Morphism"`, `"Commutative"`, `"Minimize"`, or `"Cohomology"`. Otherwise it uses `SHEAF`. A missing signature returns `SHEAF` at confidence `0.1`. Any exception becomes `Result(err=...)`. This routes a prompt by substring. It does not compute a category. The file labels the block above `Result` as a router stub (`categorical_router.py:120`).

### `prompt_bridge.py`

Purpose: a compatibility stub. `is_rust_prompt_available` returns `True` and does not import Rust (`prompt_bridge.py:24`). `EpistemicTraceBridge.persist` is `pass` (`prompt_bridge.py:32`).

`prompt_genealogy.py` imports `PromptForgeBridge`, `PromptGenealogyBridge`, and `PromptMorphismBridge` from this module (`prompt_genealogy.py:47`). Those names are not defined, so that import fails and the genealogy Rust path stays off.

### `prompt_genealogy.py`

Purpose: store prompt text, outcome rows, and a parent-pointer graph.

Public types: `GeneratedPrompt`, `MorphismNode`, `MorphismGenealogy`, `LLMOutcome`, `PromptEffectiveness`, `PromptGenealogy`, `PromptGenealogiesStore`. Public functions: `record_prompt_generation`, `record_llm_outcome`.

`MorphismGenealogy.register_seed` and `register_child` append one JSON object per call to `morphism_dag.jsonl` and update a dict. `ancestor_of`, `descendants_of`, `lineage_to_root`, `generation_depth`, `seeds`, `alive`, and `stats` walk that dict. `update_verdict` and `freeze` change the dict and do not write the file (`prompt_genealogy.py:310`). `register_child` updates the parent's `children` list in memory and appends only the child, so the parent row on disk stays stale.

`PromptGenealogiesStore.load_genealogy`, `save_genealogy`, `list_genealogies`, and `query_by_effectiveness` are JSON reads and writes. The query averages `PromptEffectiveness.success_rate` (`successful_uses / total_uses`).

`record_prompt_generation` appends a `GeneratedPrompt` and saves. `record_llm_outcome` (`prompt_genealogy.py:637`) updates a running mean of a quality map (`high` 1.0, `medium` 0.5, `low` 0.2, `failed` 0.0) and of `time_seconds` for the tier of the last generated prompt. The first `except Exception` returns `Ok(gen)` (`prompt_genealogy.py:728`), so a failure is reported as success when `gen` exists, and raises `NameError` when it does not. The second `except` is unreachable. `_get_forge` and `_get_genealogy_bridge` return `None` because the bridge import failed.

This stores strings and tallies. It does not check a prompt against terms.

### `prompt_geometry.py`

Purpose: score a prompt string, or delegate to `anomalon_core.perceive` when that import works.

Public: `perceive`, `rs_out_prompt`, `is_rust_available`. It re-exports `MorphismType`, `PromptClass`, and `PromptGeometry` from `anomalon_kernel.domain.types.geometry`, which is not in this tree.

`_perceive_python` (`prompt_geometry.py:137`) is the only local scoring body:

- Empty text returns zeros, `PromptClass.NOISE`, `MorphismType.JUDGE`, and the sha256 of empty bytes cut to 16 hex chars.
- Fingerprint: sha256 of the stripped text, 16 hex chars.
- Entropy: character Shannon entropy, divided by 6.6, clipped to 1 (`prompt_geometry.py:171`). This is an operation and a comparison.
- Coherence starts at 0.5 and adds 0.1 for punctuation, 0.2 if parentheses and brackets are balanced, 0.1 if mean word length is in `(3, 10)`, 0.1 if word count is in `(3, 100)`.
- Hostility adds 0.3 per hit in `HOSTILE_PATTERNS`, clipped to 1.
- Class is the first hit among `QUESTION_PATTERNS`, `COMMAND_PATTERNS`, `DEFINITION_PATTERNS`, else `ASSERTION`. Hostility above 0.5 forces `HOSTILE`. Entropy above 0.8 and coherence below 0.3 forces `NOISE`.
- Morphism is the first hit among `COMPUTE_PATTERNS`, `GENERATE_PATTERNS`, `VERIFY_PATTERNS`, `SEARCH_PATTERNS`, else `JUDGE`. A question that is still `JUDGE` becomes `EXPLAIN`.
- `intent_clarity`, `decidability`, `cost`, and `novelty` are fixed additives by class. Novelty starts at 0.7 and drops 0.2 for a few common phrases.
- `source_type` and `target_type` are a string pair looked up from the morphism name.

`_rs_out_prompt_python` prepends one `<OMEGA m=... c=... e=... d=... L/>` line and the original prompt (`prompt_geometry.py:363`). That is a string. `perceive` calls Rust when the import worked, else `_perceive_python`.

Only the entropy line states an operation. The other six numbers are weights on regex hits. Naming them geometry does not make a geometry. `categorical_router.OmegaGeometry` is a different type (a dataclass of caller-supplied floats). This file does not build that dataclass.

### `prompt_templates.py`

Purpose: fill prompt strings from a `CategoricalSignature` and an `OmegaGeometry`.

Public: `TemplateStrategy`, `GeometryClass`, `classify_geometry`, `select_templates`, `generate_meta_prompt`. Private renderers: `_render_tier_0`, `_render_tier_1_coherence`, `_render_tier_1_instantiation`, `_render_tier_2_kan`, `_render_tier_2_diagnostic`, `_render_tier_3_cross_domain`, `_render_tier_3_physics`. The bodies format `PROMPT_TEMPLATES`.

`classify_geometry` (`prompt_templates.py:71`) routes on thresholds: hostility above 0.5 or entropy above 0.85 is `NOISY`; not well-posed and coherence above 0.6 is `ILL_POSED_STRUCTURED`; other not-well-posed cases are `EXPLORATORY`; well-posed and novelty above 0.6 is `WELL_POSED_NOVEL`; else `WELL_POSED_WELL_STRUCTURED`.

`select_templates` (`prompt_templates.py:402`) always emits tier 0. It emits tier 1 unless the class is `NOISY`. It emits tier 2 if `is_high_quality` or the class is `WELL_POSED_NOVEL`. Tier 3 cross-domain runs only if `sig.is_cross_domain`. Tier 3 physics runs only if a physics domain is on the signature. `CategoricalClassifier.classify` never sets `is_cross_domain` and always sets `LOGIC_CATEGORICAL` or `SOFTWARE_ENGINEERING`, so those tier-3 branches do not run on its output.

The tier-2 strings name left and right Kan extensions and a sheaf gluing isomorphism, and they tell a reader to call `KanExtensionPair.left_kan_extension`, `KanExtensionPair.confidence_width`, `SheafCondition.extract_local_sections`, and `SheafCondition.verify_gluing`. Those names are not defined in this package. No call is made. `_render_tier_1_instantiation` prints `anchors["primitives"]` and `anchors["functions"]`, which `get_kernel_anchors` never fills, so the prompt falls back to `PrimitiveBase` and `verify()` (`prompt_templates.py:567`). `generate_meta_prompt` takes `effectiveness_history` and does not read it (`prompt_templates.py:734`). `_PHYSICS_CONSTRAINTS` and `_KNOWN_RESULTS` are citation sentences, not checks.

This routes which string to emit. It does not compute a Kan extension, a sheaf, or a comparison of prompts beyond the thresholds above.

### `prompt_theoretic_translator.py`

Purpose: replace a few English phrases and wrap the text in a fixed template. Writes the output file.

Public: `translate_prompt_file_to_theoretic`. Helpers: `_apply_lexicon`, `_build_omega_intervention`. `PLAIN_TO_THEORETIC` is 14 regex pairs (`prompt_theoretic_translator.py:29`), for example "Optimize this code" to "Minimize the Action (S)", and "Check for bugs" to a cohomology sentence. Default domain, Hamiltonian, symmetry, boundary, and obstruction strings are example sentences in the template (`prompt_theoretic_translator.py:75`), not values read from the input. If `wrap_in_template` is false, only the lexicon output is written.

Stores and rewrites strings. Stdlib only, so this file can run without `anomalon_kernel`. It does not state an operation on the prompt beyond substitution.

### `reactor_bridge.py`

Purpose: call a Rust reactor when `anomalon_core` exports `FermionHamiltonian`, `Reactor`, `ReactorConfig`, and `ReactorResult`. Otherwise those names are `None` and `is_reactor_available` is false.

Public: `is_reactor_available`, `h1_z2_classify`, `reactor_run_sync`, `reactor_run`, `reactor_kleisli`, plus re-exports of the habit types.

`h1_z2_classify` (`reactor_bridge.py:104`): if the Rust type is missing, or `ham` is not that type, return `class_id` 255, `is_solvable` false, and null witnesses. Otherwise return `ham.h1_z2_class()`. The cohomology is not computed in this file.

`reactor_run_sync` (`reactor_bridge.py:143`) raises `RuntimeError` if Rust is absent. If `habit.is_hardened(topology)`, it returns `verdict_str` `"Diamond"`, `best_is_stoquastic` true, `best_sign_score` 0.0, `total_iterations` 0, and `short_circuited` true, and it does not run the reactor (`reactor_bridge.py:175`). That writes a receipt for a check that did not happen. Otherwise it calls `reactor.run_py`. On `verdict_str == "Diamond"` it calls `habit.observe`, and on `READY_TO_HARDEN` it calls `mark_hardened`.

`reactor_run` is an asyncio thread wrapper. `reactor_kleisli` wraps that in `AsyncKleisli` from `anomalon_kernel.domain.invariants.catkit.core`, which is not here.

Routes a call. Does not classify a lattice.

### `reactor_habit.py`

Purpose: count repeated `(topology string, transform string)` pairs in memory.

Public: `topology_from_hamiltonian_label`, `ReactorCrystallizationEvent`, `ReactorHardenedLambda`, `ReactorHabit`.

`topology_from_hamiltonian_label` (`reactor_habit.py:38`) returns `"unknown"` for an empty label, otherwise the first underscore-separated token, lowercased. The docstring says `hubbard_1d_4_t1_U2` becomes `hubbard_1d`. The body returns `hubbard`. This is a split, not a topology.

`ReactorHabit.observe` (`reactor_habit.py:127`): already hardened returns `ALREADY_HARDENED`. The same transform increments hits and cost. Hits at or above `convergence_threshold` (default 5) and cost at or above `min_cost_to_harden` (default 0) returns `READY_TO_HARDEN`. Otherwise `CONVERGING`. A different transform resets the count to 1 and returns `DIVERGED`. The first sighting returns `FIRST_SEEN`.

`mark_hardened` requires a tracked pattern whose hits meet the threshold, then stores a `ReactorHardenedLambda` with `confidence` 1.0 (`reactor_habit.py:202`). `is_hardened`, `get_hardened_transform`, `get_hardened`, and `list_hardened` read that dict. Nothing is written to disk. Confidence is assigned, not measured. The comparison that is specified is string equality of the transform plus an integer count.

### `sbe.py`

Purpose: an `Engine` subclass that forwards text to Rust.

Module import binds `anomalon_core.sbe_process` and `Engine`, `EngineInput`, `EngineOutput` from `anomalon_kernel.application.services.service_base` (`sbe.py:24`). If either is missing, the module does not load. There is no Python fallback.

`SymmetryBreakingEngine.process` (`sbe.py:36`): content must be a dict with non-empty `text`. If `quantum_circuit` is present, it calls `anomalon_core.fermionic_magic_gap` and, if the float is greater than `0.01`, returns success with `routed_engine` `"ZW-Calculus"` and the gap (`sbe.py:50`). A failure of that call is logged and ignored. Then `_rs_sbe_process(text, agent_id, expected_dim)` runs, and the result copies `coherence`, `entropy`, `symmetry_group`, `coherence_ok`, `entropy_ok`, `gravitational_anomaly`, `hilbert_dim`, `purity`, `von_neumann_entropy_nats`, and sets `in_distribution` to `True` (`sbe.py:92`). Any exception returns `EngineOutput.failure`.

No local numeric body. The gap and the copied fields are computed elsewhere. `in_distribution` is a constant. The `0.01` test is a route on an external float, not a check stated in this file.

### `self_audit.py`

Purpose: read YAML headers into claim records, pair those records, and sum a keyword defect. Also lists modules and groups scan hits into repair targets.

Public types: `SovereignHeader`, `Claim`, `CoboundaryEdge`, `SelfAuditResult`, `ModuleEntry`, `RepairTarget`.

`SovereignHeader.parse` reads a Python docstring block `--- yaml` ... `---` (`self_audit.py:60`). `parse_rust` reads `//!` lines between `--- yaml` and `---`. `parse_any` picks by suffix.

`extract_claims_from_header` (`self_audit.py:165`) always emits a status claim and a tier claim, emits a logic-system claim when that field is non-empty, and copies each `omega_assertions` item (statement, tier, domain, confidence, dependencies). Confidence on the status claim is 1.0 if status is `Diamond`, `Crystallized`, or `Mature`, else 0.7. The statement text is not compared to anything. `extract_claims_from_python`, `extract_claims_from_rust`, and `extract_claims_from_markdown` call that parser. A markdown file with no such header yields no claims. `_infer_tier_from_content` and `_infer_domain` (`self_audit.py:398`, `self_audit.py:421`) are never called.

`build_unified_registry` walks `anomalon_kernel/omega_py`, `application/engines`, `domain`, and `omega_core/src` under a root that is not this tree. `registry_summary` counts status, tier, and substrate strings.

`compute_coboundary` (`self_audit.py:575`) labels a pair vertical, horizontal, or cross-domain from tier and domain inequality. It adds 1.0 if one text contains a negation token and the other contains the paired token. Pairs include `("is not", "is")`, `("Coal", "Diamond")`, and `("Goo", "Diamond")` (`self_audit.py:598`). Because `"is"` is a substring of `"is not"`, two texts that both contain `"is not"` can score a defect. More than two shared keywords (tokens of length at least 3, minus a short stop list) plus opposite sentiment words adds 0.7. This is a string search. It is not a coboundary, and it is not a receipt that two claims disagree on stated terms.

`compute_delta_norm` (`self_audit.py:672`) pairs every cross-tier claim, every same-tier same-domain pair, and same-tier cross-domain pairs with more than two shared keywords, then sums defects. The coherent-region loop indexes claims by `int(claim_id.split("-")[1], 16) % len(claims)` (`self_audit.py:737`). Ids from this same file look like `hdr-status-<8 hex>`, so part 1 is `status`, and `int("status", 16)` raises. A run that finds a defect can throw while labeling regions. The source marks that lookup as hacky.

`audit_directory`, `audit_omega_outputs`, `audit_sprint`, `audit_agents`, and `audit_full` walk paths under `anomalon_kernel` and call `compute_delta_norm`. `generate_report` formats the result as markdown.

`generate_repair_targets` groups `omega_self_violation_details` by file. It does not edit files. `filter_preserving_rewrites` (`self_audit.py:1076`) marks a file mechanical only when every violation is `auto_fixable` or its rule id is in `_MECHANICAL_RULES` (Ω001 through Ω010, and the ASCII `OMEGA00x` aliases) and it has a suggested fix. Mixed files go to the forge list. The split does not apply a rewrite. Ω011 is not in the set and is not marked `auto_fixable`, so it is forge. Ω012 is `auto_fixable`, so it counts as preserving even though it is absent from the set.

`omega_of_omega` (`self_audit.py:1117`) builds `OmegaEngine` on `root/anomalon_kernel/omega_py`, calls `classify`, then `audit_omega_outputs`. `_compute_autopoiesis_gap` uses verdict penalties Diamond or Sovereign 0, Goo 0.5, Coal 1, plus `min(1, delta_norm/100)`, weights 0.6 and 0.4. `_assess_bootstrap_status` returns one of three sentences. Those weights are not a distance with a stated comparison class.

The module imports `Result` from `anomalon_kernel` at load time (`self_audit.py:32`), so it does not import from this tree alone.

### `sovereign_bridge.py`

Purpose: one object that calls Rust `perceive`, `judge`, and `crystallize` when `anomalon_core` imported, otherwise Python fallbacks, plus a JSON cache.

Public: class `SovereignBridge`; functions `perceive`, `judge`, `crystallize`, `measure_volume`, `system_injection`, `cache_prompt`, `lookup_cached_prompt`, `is_rust_available`.

`SovereignBridge.perceive` calls Rust or `prompt_geometry.perceive`. `judge` (`sovereign_bridge.py:128`): with Rust, it maps the engine verdict name to `OmegaVerdict.DIAMOND`, `COAL`, or `GOO`, else `GOO`. Without Rust it calls `perceive`, returns `COAL` if the object has `is_noise`, `DIAMOND` if it has `is_crystal`, else `GOO`. Those attributes are not set in this package. The external `PromptGeometry` type was not read; if it lacks both attributes, the Python path always returns `GOO`.

`crystallize` (`sovereign_bridge.py:201`): perceive, then Rust `crystallize` if present. Otherwise entropy above 0.8 raises `ValueError`. Otherwise the last segment of the morphism name is looked up in a latch table (`compute` to `L1_Math_Calculus`, `generate` to `L2_Generator`, and the same pattern for verify, search, explain, judge, transform) and a dict is returned. String store.

`measure_volume` (`sovereign_bridge.py:266`): if the Rust engine class has `measure_volume`, the branch is `pass` and does not call it. The function then returns `coherence * decidability`, or 0.5. A product of two heuristic scores. Not a volume.

`system_injection` returns the Rust prefix string or the Python prefix.

`cache_prompt` and `lookup_cached_prompt` (`sovereign_bridge.py:326`, `sovereign_bridge.py:425`) use sha256 of the text, 16 hex chars, as a key in `hardened_prompt_cache.json`. The value stores intent, morphism, latch, efficiency floor, constraints, and hit count. `lookup_cached_prompt` hashes `prompt.strip()`; `cache_prompt` hashes `intent` as stored. A crystallize-then-lookup pair can miss when whitespace differs. This is a cache. It does not record a check.

Imports at `sovereign_bridge.py:80` decorate the functions with ids and `LawRef` names from `anomalon_kernel.domain.rules.meta10_axioms`. Those names are labels on the functions. They are not terms between parties.

### `omega_engine/_core.py`

Purpose: tally a scan and call the self-audit split.

Public: `InvariantSeverity`, `OmegaVerdict` (`DIAMOND`, `COAL`, `GOO`, `SOVEREIGN`), `SovereignResult`, `compute_prompt_geometry`, `OmegaEngine`.

`compute_prompt_geometry` calls `prompt_geometry.perceive`. `SovereignResult.to_dict` copies fields.

`OmegaEngine.classify` (`_core.py:93`) calls `scan_legacy` on the root path. `file_filter` and `max_files` are logged and not passed through. It counts severities equal to `"ERROR"`, maps the verdict string onto `OmegaVerdict`, and uses `COAL` when the string is unknown. It appends one `classification_complete` JSON line under `.intelligence/.knowledge/events.jsonl`. That line is a log of the tally.

`sweep_prompts` (`_core.py:185`) counts `*.md` under `anomalon_kernel/.prompts` or `.prompts` and marks each `valid`. The comment says the scan is not done. `fixed` stays 0. Stub.

`see_manifold` (`_core.py:219`) returns `dimension` 10, `topology` `"compact"`, and a note that the viewer is not implemented. Stub. The strings are not a computation.

`work_to_zero` calls `classify` and `sweep_prompts`, sets `manifold_updated` false, and notes that it is not implemented.

`self_observe_and_repair` (`_core.py:254`) calls `omega_of_omega`, `generate_repair_targets`, and `filter_preserving_rewrites`. For mechanical targets, `_log_rewrites_via_rust` sends `anomalon_core.py_apply_rewrites` a rule name, `target_level` 0, and `preserves_classification` true. It does not send a patch. `_persist_mechanical_rewrites` appends JSON lines of those intentions. If `auto_forge` is true, it imports `anomalon_kernel.scripts.rewrite_loop_pulse.run_loop`, which is not in this tree. The return value is counts. It does not witness that a file changed.

### `omega_engine/complexity.py`

`scan_complexity` returns `{"complexity": 0.0, "status": "stub"}` (`complexity.py:18`). Stub.

### `omega_engine/engine171.py`

`Engine171.__init__` is `pass`. `process` raises `NotImplementedError` (`engine171.py:24`). Stub.

### `omega_engine/formal_claim_extraction.py`

`FormalClaim` and `extract_formal_claims` (`formal_claim_extraction.py:46`). Same YAML-block regex as `self_audit`. From each block it emits a status claim, a logic-system claim when present, and each `omega_assertions` item. It does not emit the separate tier claim that `extract_claims_from_header` emits. The `__main__` demo shows that bold text and HTML comments are not read. Needs PyYAML. Does not import `anomalon_kernel`. A parser of text the file already declared. Duplicate of the header reader. The copied `confidence` is not a check.

### `omega_engine` shims

`omega_engine/__init__.py` re-exports `_core` symbols. `python/omega_engine.py` re-exports the same symbols. `python/sovereign_bridge.py` re-exports `SovereignBridge`, `perceive`, `judge`, `crystallize`, `cache_prompt`, `measure_volume`, `system_injection`, `is_rust_available`. It does not re-export `lookup_cached_prompt`. `python/prompt_geometry.py` star-imports `prompt_geometry`.

No code after the docstring: `codegen/__init__.py`, `education/__init__.py`, `gateway/__init__.py`, `python/__init__.py`, `python/education/__init__.py`, `python/quantum/__init__.py`.

Star-import only, no local function: `codegen/ast_templates.py`, `education/lesson_compiler.py`, `gateway/woland_gateway.py`, `python/autoskill.py`, `python/azazello.py`, `python/behemoth.py`, `python/hella.py`, `python/koroviev.py`, `python/education/lesson_factory.py`, `python/quantum/_fmt.py`, `python/quantum/circuit.py`, `python/quantum/surface_code.py`, and every file under `python/retinue/`. Targets are `anomalon_kernel.application.services` or `anomalon_kernel.application.meta_agents.autoskill`. Not in this tree. No body that computes, routes, or stores.

### `retinue/`

`__init__.py`, `character_invoker.py`, `model_router.py`, `orchestrator.py`, `scenarios.py`, `scene_converter.py`, `target_selector.py`, and `types.py` are the same star-imports of `anomalon_kernel.application.services.retinue`. `scene_converter.py` exists only here, not under `python/retinue`. No character behavior, no prompt text, no state. These names are orchestration entry points aimed at a package this tree does not contain. The lore modules beside them (`azazello`, `behemoth`, `hella`, `koroviev`) are the same kind of shim. Lore does not belong in a generic runtime, and here it is not even a wrapper: it is an import of a missing module.

### `_archive/`

Live `sbe.py` says the classical vector code was dismantled and archived, and that a missing Rust core must fail the import.

`sbe_embedder.py`: `text_to_hilbert` unit-normalizes a sentence-transformer encoding, or a length-384 normal vector seeded by sha256. `compute_entropy` is Shannon entropy of the squared amplitudes. `compute_coherence` is `min(1, abs(v dot v))`, which is 1 for every unit vector, so it does not tell two texts apart. `HilbertMapper.embed` lazy-loads `sentence_transformers`. `MockHilbertMapper` forces `model_name=None`. This computes vectors. It does not state a comparison between two parties.

`sbe_detector.py`: `detect_divergence` embeds the new claim, computes coherence and entropy, and `_mahalanobis_distance` (Euclidean when no inverse covariance is passed). `_classify_break` returns `entropy_spike`, `coherence_collapse`, `orthogonal_jump`, or `adversarial_drift` from thresholds on `SBEConfig`. `BreakDetector.detect` and `detect_batch` wrap that. The distance is a real operation. The file imports `CognitiveState` and `SBEConfig` from `anomalon_kernel.omega_py.sbe`, and the mapper from `anomalon_kernel.omega_py.sbe_embedder` (`sbe_detector.py:30`). Live `sbe.py` defines neither `CognitiveState` nor `SBEConfig`, and the embedder now lives only under `_archive`. As stored, the detector does not import.

`sbe_audit.py`: `run_sbe_audit` loads a JSON adjacency graph if the path exists, lists `StablePointClusters`, and adds an issue if the snippet is longer than 10000 characters. The comment at `sbe_audit.py:133` says there is no coherence check yet. `passed` is true when the issue list is empty, so a short snippet plus a loaded graph passes without reading the snippet. `SymmetryBreakingEngine.analyze_symmetry` uses token count and lexical diversity (`unique/total`, clipped to 1). Without a client, `_stub_meta6_verify_fields` returns 0.5 for coherence, alignment, and entropy (`sbe_audit.py:161`). Symmetry is `0.8 * field_coherence + 0.2 * (1 - diversity)`. Entropy score is `0.5 * field_entropy + 0.5 * diversity`. A magic-gap string is added when field coherence is below 0.6 or field entropy is above 0.6. Stable requires symmetry at least 0.8, entropy score at most 0.3, and no gaps. With the stub, field coherence is 0.5, so a gap is always added and symmetry is at most 0.6. The stub path never reports stable. `_extract_local_features` is marked as a placeholder (`sbe_audit.py:249`).

## Mechanisms that are actually specified

Specified means an operation and a comparison, or a store with a stated key. A name is not a specification.

1. `OmegaChecker` rule table in `bindings.py`. Operation: walk the AST. Comparison: the node matches the pattern for that rule. Receipt: the `Violation` dict. The `Coal` / `Goo` / `Diamond` string is a separate tally and is not part of the check. Ω009 does not run unless the path contains one of three layer names.

2. Character Shannon entropy in `_perceive_python`, divided by 6.6 and clipped to 1. The other six scores are additives on regex hits. They are a sketch of a router, not a second specified measure.

3. `ReactorHabit.observe`. Comparison: transform strings equal, and hit count against `convergence_threshold`. Receipt: the event enum and its payload. `confidence: 1.0` is a constant. `topology_from_hamiltonian_label` is not the map the docstring states.

4. `SovereignHeader.parse` and `extract_formal_claims`. Operation: regex, then `yaml.safe_load`, then copy fields into records. There is no comparison of the statement to a term. A copied sentence is not a result that holds.

5. `cache_prompt`. Key: sha256 of the stored intent, 16 hex chars. Comparison: key equality. Receipt: the JSON object and `hit_count`. A cache, not a judgment.

6. `MorphismGenealogy` parent walk and `PromptEffectiveness` running average. Specified as in-memory structures. `update_verdict` and `freeze` are not specified as durable. The failure path of `record_llm_outcome` reports `Ok`.

7. Archived `_mahalanobis_distance` and `compute_entropy`. Specified numeric operations. Live `sbe.py` says this path was removed. `compute_coherence` on one unit vector is the constant 1.

Not specified in this tree, despite the names: Kan extension, sheaf gluing, adjunction, cohomology class, fermionic magic gap, von Neumann entropy, coboundary norm, conformal volume. Local code fills a sentence or calls a missing function. The self-audit defect sum is substring membership, and its region index is not a defined lookup.

Kept separate:

- Formal distinction: `categorical_router.OmegaGeometry` is a dataclass of floats the caller supplies. `prompt_geometry` fills an external `PromptGeometry`. Nothing in this tree converts one into the other.
- Structural obstruction: not computed. The translator obstruction slot is a default sentence (`prompt_theoretic_translator.py:82`).
- Operational specification: the AST rules, the habit counter, the YAML field copy, and the cache key. Each can be followed without the missing kernel.
- Performed witnessing: `classify` appends an event line. `cache_prompt` and the genealogy recorders write JSON. `_persist_mechanical_rewrites` writes intentions. None of these is a second party checking stated terms. The violation list is the closest receipt, and it records a match to a private rule list.

## Stubs and prompt stores

Stubs, empty returns, and unwired entry points:

- `publish_event`: no dispatch (`bindings.py:884`).
- `EpistemicTraceBridge.persist`: `pass` (`prompt_bridge.py:33`).
- `is_rust_prompt_available`: constant `True` (`prompt_bridge.py:26`).
- `Engine171.process`: `NotImplementedError` (`engine171.py:24`).
- `scan_complexity`: `{"complexity": 0.0, "status": "stub"}` (`complexity.py:20`).
- `OmegaEngine.sweep_prompts`: counts markdown files and marks them valid (`_core.py:207`).
- `OmegaEngine.see_manifold`: fixed dict, `dimension` 10, `topology` `"compact"` (`_core.py:227`).
- `OmegaEngine.work_to_zero`: `manifold_updated` false (`_core.py:247`).
- `measure_volume`: Rust branch is `pass`; product fallback (`sovereign_bridge.py:279`).
- `h1_z2_classify` without Rust: `class_id` 255 (`reactor_bridge.py:121`).
- `reactor_run_sync` short-circuit: fabricated `Diamond` (`reactor_bridge.py:178`).
- `_stub_meta6_verify_fields`: three constants 0.5 (`_archive/sbe_audit.py:167`).
- `run_sbe_audit`: no coherence check (`_archive/sbe_audit.py:133`).
- `_infer_tier_from_content`, `_infer_domain`: unused (`self_audit.py:398`).
- `generate_meta_prompt`: `effectiveness_history` unused (`prompt_templates.py:737`).
- Prompt-forge symbols imported by `prompt_genealogy.py` are not defined on `prompt_bridge.py`.

Prompt stores (strings in, strings out, no check):

- `PROMPT_TEMPLATES` and `select_templates`.
- `PLAIN_TO_THEORETIC` and `_build_omega_intervention`.
- `crystallize` latch table (`sovereign_bridge.py:236`).
- `KERNEL_LAMBDA_REGISTRY` module-path strings.
- `rs_out_prompt` prefix line.
- Genealogy JSON and the hardened-prompt JSON cache.
- `_PHYSICS_CONSTRAINTS` and `_KNOWN_RESULTS` citation sentences.

## What may still be useful

Useful only where an operation and a comparison are already written down, and only after the verdict names are dropped. Diamond, Coal, Goo, and Sovereign are enum strings in this tree. They are not outcomes of a check between parties.

- `OmegaChecker`, as a small linter, if those checks are still wanted: bare `except`, mutable default, star import, `print`, `Any`, `random`, a fixed list of IO call names, missing docstring, magic number, a header string, the name `Result` in an annotation, and a path-layer substring. Drop the verdict tally, the unused `file_filter`, the first-file-only `scan`, and the Rust coboundary call. The rules are ordinary source checks. They are not a classifier of truth.

- One YAML reader, not both. `extract_formal_claims` is the smaller copy; `SovereignHeader.parse` also covers Rust `//!` headers. Either one copies declared fields. It does not verify the statement. A `confidence` number copied from the file is not a receipt.

- `ReactorHabit.observe` and `mark_hardened`, if the caller passes an explicit key. Do not keep `topology_from_hamiltonian_label` as a topology. Do not keep the `Diamond` short-circuit in `reactor_run_sync`.

- `cache_prompt` and `lookup_cached_prompt` as a JSON cache keyed by a hash. Drop the latch names and the lore in the `_meta` purpose string. Align strip-versus-raw hashing before use.

- The character-entropy function inside `_perceive_python`, if a later classifier needs that baseline. Do not keep the seven-axis object as a geometry.

`formal_claim_extraction.py` and `prompt_theoretic_translator.py` are the only non-stub modules that do not import `anomalon_kernel` at load time. `categorical_router.py`, `prompt_templates.py`, `reactor_habit.py`, `prompt_bridge.py`, `complexity.py`, and `engine171.py` also load without that package. `prompt_templates` still depends on `categorical_router`.

## Leave behind

- Every star-import shim and every empty package init: retinue, quantum, education, codegen, gateway, autoskill, and the lore names `azazello`, `behemoth`, `hella`, `koroviev`, `woland_gateway`. They are orchestration pointers. The character behavior is not in this tree.
- `prompt_templates.py` and `prompt_theoretic_translator.py`. They name constructions they do not run.
- `prompt_genealogy.py` as an engine. The forge types are missing, verdict updates are not saved, and the failure handler returns `Ok`.
- `self_audit.py` defect sum, autopoiesis gap, bootstrap sentences, and repair split. The split does not edit source. The region label can throw. Header parsing, if kept, should move out of this file.
- `sbe.py` until a local check exists. The live body copies Rust fields and sets `in_distribution` to true.
- `reactor_bridge.h1_z2_classify`. The local result is class 255.
- `Engine171`, `scan_complexity`, `sweep_prompts`, `see_manifold`, `publish_event`, `EpistemicTraceBridge.persist`, `measure_volume`.
- `_archive/`. The detector types were removed from live `sbe.py`. The audit stub cannot report stable. Coherence of one unit vector is 1.
- Using Diamond, Coal, Goo, or Sovereign as if a check had been performed.

## Source index

- `__init__.py` - leave - re-exports `scan` and a `publish_event` that does not publish.
- `bindings.py` - adapt - `OmegaChecker` matches concrete AST patterns; drop the verdict tally, the first-file `scan`, and the missing Rust coboundary.
- `categorical_router.py` - leave - four-row name table plus a substring map onto an external router.
- `prompt_bridge.py` - leave - `persist` is `pass`; `is_rust_prompt_available` is constant `True`; forge types are absent.
- `prompt_genealogy.py` - leave - JSON log and parent pointers; updates are not flushed; failure returns `Ok`.
- `prompt_geometry.py` - adapt - keep character Shannon entropy; the other six scores are regex weights, not a geometry.
- `prompt_templates.py` - leave - fills prompt strings; Kan and sheaf names are not called; `effectiveness_history` is unused.
- `prompt_theoretic_translator.py` - leave - fourteen phrase substitutions into a fixed template.
- `reactor_bridge.py` - leave - Rust call plus a fabricated `Diamond` short-circuit; local `h1_z2_classify` returns class 255.
- `reactor_habit.py` - adapt - consecutive-hit counter is specified; the label splitter is not a topology.
- `sbe.py` - leave - import-time Rust dependency; `process` copies fields and hardcodes `in_distribution`.
- `self_audit.py` - adapt - keep `SovereignHeader.parse` only; `compute_delta_norm` is a keyword sketch and its region index can throw.
- `sovereign_bridge.py` - adapt - JSON hash cache is a store; latch table and `measure_volume` (`pass`, then a product) are not checks.
- `omega_engine/__init__.py` - leave - re-exports `_core` under the old package path.
- `omega_engine/_core.py` - adapt - `classify` tallies `scan_legacy` and writes a log line; `sweep_prompts`, `see_manifold`, and repair do not change code.
- `omega_engine/complexity.py` - leave - returns a stub dict.
- `omega_engine/engine171.py` - leave - `process` raises `NotImplementedError`.
- `omega_engine/formal_claim_extraction.py` - adapt - smaller YAML claim reader; duplicate of the header parser; does not check statements.
- `omega_engine/codegen/__init__.py` - leave - docstring only.
- `omega_engine/codegen/ast_templates.py` - leave - star-import of a missing codegen module.
- `omega_engine/education/__init__.py` - leave - docstring only.
- `omega_engine/education/lesson_compiler.py` - leave - star-import of a missing education module.
- `omega_engine/gateway/__init__.py` - leave - docstring only.
- `omega_engine/gateway/woland_gateway.py` - leave - star-import of a missing gateway.
- `omega_engine/python/__init__.py` - leave - docstring only.
- `omega_engine/python/omega_engine.py` - leave - second re-export of `_core`.
- `omega_engine/python/sovereign_bridge.py` - leave - partial re-export; omits `lookup_cached_prompt`.
- `omega_engine/python/prompt_geometry.py` - leave - star-import of `prompt_geometry`.
- `omega_engine/python/autoskill.py` - leave - star-import of a missing meta-agent.
- `omega_engine/python/azazello.py` - leave - lore shim; no local body.
- `omega_engine/python/behemoth.py` - leave - lore shim; no local body.
- `omega_engine/python/hella.py` - leave - lore shim; no local body.
- `omega_engine/python/koroviev.py` - leave - lore shim; no local body.
- `omega_engine/python/education/__init__.py` - leave - docstring only.
- `omega_engine/python/education/lesson_factory.py` - leave - star-import of a missing lesson factory.
- `omega_engine/python/quantum/__init__.py` - leave - docstring only.
- `omega_engine/python/quantum/_fmt.py` - leave - star-import of a missing quantum helper.
- `omega_engine/python/quantum/circuit.py` - leave - star-import of a missing circuit module.
- `omega_engine/python/quantum/surface_code.py` - leave - star-import of a missing surface-code module.
- `omega_engine/python/retinue/__init__.py` - leave - star-import of missing retinue services.
- `omega_engine/python/retinue/character_invoker.py` - leave - orchestration shim; no character body.
- `omega_engine/python/retinue/model_router.py` - leave - orchestration shim.
- `omega_engine/python/retinue/orchestrator.py` - leave - orchestration shim.
- `omega_engine/python/retinue/scenarios.py` - leave - orchestration shim.
- `omega_engine/python/retinue/target_selector.py` - leave - orchestration shim.
- `omega_engine/python/retinue/types.py` - leave - orchestration shim.
- `retinue/__init__.py` - leave - duplicate star-import of missing retinue services.
- `retinue/character_invoker.py` - leave - duplicate orchestration shim.
- `retinue/model_router.py` - leave - duplicate orchestration shim.
- `retinue/orchestrator.py` - leave - duplicate orchestration shim.
- `retinue/scenarios.py` - leave - duplicate orchestration shim.
- `retinue/scene_converter.py` - leave - star-import only; no converter body in this tree.
- `retinue/target_selector.py` - leave - duplicate orchestration shim.
- `retinue/types.py` - leave - duplicate orchestration shim.
- `_archive/sbe_embedder.py` - leave - retired vector code; unit-vector coherence is the constant 1.
- `_archive/sbe_detector.py` - leave - Mahalanobis body is real, but it imports `CognitiveState` and `SBEConfig` that live `sbe.py` no longer defines.
- `_archive/sbe_audit.py` - leave - stub scores 0.5 and the author comment says the coherence check is absent.

Not run: imports, tests, and builds. `__pycache__` was not read. No archive was extracted. External modules named by imports (`anomalon_core`, `anomalon_kernel.domain`, `application.services`) were not opened; their absence is this tree layout, not a claim about another repository.