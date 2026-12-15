# Python application shell

## What this shell is

This folder is the application layer of a historical Omega Engine v0 tree. It wires an entrypoint, a dependency container, an event-bus protocol, LLM adapters, sprint workflow records, and a large `engines/hardened_lambdas` dump. Modules import the package name `anomalon_kernel`. This review did not import the tree and does not claim it loads on a current interpreter.

A result has force only on terms between the parties. A receipt records a check against those terms. Most files here either call code outside this folder, store a boolean the caller already chose, or print a verdict string. Formal distinction, a structural obstruction, an operational specification, and a performed witness are mixed together in the bounty files. They are separated below.

`application/services/` and `application/agents/` were not reviewed. `__pycache__` directories and `.pyc` files were not read. The `hardened_lambdas` listing reports 96 `.py` files and 21 `.pyc` files. Orphan bytecode, with no matching `.py` beside it in the listing, includes `yoneda_embedding` under `hardened_lambdas/__pycache__` and `partition_function` plus `harmonic_oscillator_engine` under `engines/__pycache__`.

## Wiring and entry

### bus.py: leave

`DomainEventBus` is a `Protocol`. `publish` has an ellipsis body. There is no subscriber list and no record of delivery.

### container.py: leave

`Container` is a cache of factories: `database_registry`, `settings`, `event_spine`, `llm_gateway`, `embedder`, `vector_search`, `blob_store`, `event_store`, `config_service`. Each method imports `anomalon_kernel` when called. `shutdown` disposes the database only when the `database_registry` cache already has a hit or a miss, then calls `cache_clear` on cached callables. This is wiring, not a check.

### omega_entrypoint.py: leave

`solve_problem` logs `meta10.start` with `hash(str(problem_spec))`, which is process-local, then calls `Meta10Axioms.evaluate`, `Meta9Rules.choose_pipeline`, and `scan` from modules outside this folder. `consume_result` logs `verdict` if the object has that attribute and returns the same object. No terms are stated. No receipt is stored.

### adapters: leave, except the shape of an allowlist

`CLAdjunction.lift` and `lower` copy metadata onto a `Morph`. `unit` and `counit` return the morphism unchanged. That is a wrapper. It does not check an adjunction.

`AnthropicInvoker` calls the Anthropic API. `_verify_protocol_compliance` builds an instance with `__new__` and asserts it matches `InvokerProtocol` at import. That is a class-shape check, not a check of a model answer. `OpenAIEmbedder` is the matching embedding client. `adapters/adapters/__init__.py` imports `backend.adapters.anthropic_invoker` and `backend.adapters.openai_embedder`, not the sibling files in that same directory.

`LlmToolAdapter.call` accepts target `SkillRepository` and then `getattr` for any method name, or target `list_skill_summaries`. Any other target raises `ValueError`. `repository_manifest.yaml` lists method names, and `call` never reads that file. The comment in `call` says manifest validation could be added. As written the method allowlist is not enforced. **leave** the current function. **adapt** only if a later slice checks the method name against an explicit list.

### press: leave

`DiamondPress.invoke(prompt, geometry)` logs `geometry.morphism_type`, builds a system string with `rs_out_prompt(prompt)` from outside this folder, and returns model text or the literal `[DIAMOND PRESS FAILED - NO VALID ORACLE]`. The geometry object is not otherwise used. If an Anthropic key is already set, the following line reads `os.environ` before `os` is imported. `press/__init__.py` imports `DIAMOND_PRESS_AGENTS`, `JESTER_SYSTEM_PROMPT`, and `MONKEY_SYSTEM_PROMPT` from `.prompts`. That module is not in the directory. The character names are lore. The only interface is an LLM call.

### meta_agents: leave

`AutoskillService.optimize_capability` returns `Err` at recursion depth 5 and when the injected `energy_auditor.check_fitness` returns false. The council is three local `SystemAgent` classes. The Sentinel branch always writes an approval sentence. `dry_run` returns `Ok` without writing a prompt. The success path logs a deploy and returns `Ok` without saving a prompt. Character names are lore. The recursion counter is a local integer, not a receipt.

### workflows: adapt the state machine, leave the runners

`WorkflowState` plus `SPRINT_WORKFLOW_TRANSITIONS` is a finite table. `WorkflowInstance.can_transition_to` and `transition_to` raise `InvalidStateTransition` when the next state is not in the table. `UnitOfWork.with_assignment`, `with_started`, and `with_completed` raise `WorkflowInvariantViolation` on the wrong status. `create_uow` rejects a duplicate `objective_key`. This is an operational state machine. It does not check that the work met any terms. **adapt**

`EvalSubmission.with_validation(is_valid, errors)` stores the boolean it is given. **leave**

`SprintNumber.__post_init__` rejects an empty string or a string longer than 10 characters. **adapt** as a small parser. `CapabilitySet.has_all` and `match_score` are set arithmetic. **adapt** only if a roster still uses them.

`run_sprint_planning`, `run_sprint_execution`, and `run_sprint_review` load a JSON file under `WORKFLOWS_ROOT` and return a dict of names and `steps_count`. A missing file becomes `{}`. They do not run steps and they do not call the gates. **leave**

`workflows/primitives.py` re-exports `select_lambda_kernel` from `anomalon_kernel.application.workflow.primitives`, which is a different package name from `application/workflows`. **leave**

`schemas.py` is Pydantic hydration with `extra="ignore"`. `is_valid` is a stored field. **leave**

`events.py` defines frozen event dataclasses and `DomainEvent.to_payload`. That is a record of a transition the aggregate already accepted. It is not a receipt that a term held. **leave**

## Gates that check something

All seven modules under `gates/` were read. `gates/__init__.py` exports the sprint checks, `ProfunctorGate`, `TestQualityGate`, `enforce_quality_gate`, and the two exception types. It does not export `DomainExpertGate`, `TransitionZone`, or `compute_unified_latch`.

### test_quality_gate.py: adapt

`TestQualityGate.check_file` parses the file with `ast` and records:

- `assert True` and `assert False`
- one `>=` comparison whose right side is the constant `0` or `1`
- `assert` of two equal constants

`check_story_tests` sets `passed` when that list is empty. `count_tests` counts functions whose names start with `test_`. `enforce_quality_gate` returns `(False, reason)` or `(True, "OK")`.

This looks at source text. It does not run the tests. It does not know whether `>= 0` is forced by a type. It misses assertions hidden in helpers. `TestQualityResult` is a receipt of those patterns only.

### sprint_gates.py: adapt the predicates, leave the missing-name pass

`check_sprint_planning_review_approved` requires `kickoff.md`, `quality_gates.md`, `review.md`, and at least one `*_plan.md`. It rejects `review.md` when the lowercased text does not contain `approved`. The success message says `APPROVED`. A file that says "not approved" still passes, because the substring is present.

`check_execution_complete` requires a non-empty `completion.md` whose text contains `summary`.

`check_environment_clean` runs `git status --porcelain` and rejects a non-empty stdout. It does not inspect the process exit code.

`check_branch_match` requires the current branch name to equal `sprint-{sprint_id}`.

`GateRegistry.check` returns `(True, "No gate registered")` when the name is absent. A missing gate is treated as a pass. **leave** that branch. **adapt** the four checkers only as file and git predicates. The substring `approved` is not a review.

### profunctor_gate.py: leave

`ProfunctorGate` stores a callable. `run` calls it. `dimap`, `lmap`, and `rmap` compose functions. Nothing is accepted or rejected unless the callable the caller passed does that.

### domain_expert_gate.py: leave

`create_domain_expert_gate` calls `detect_domains` from outside this folder. `add_expert_review` stores an `ExpertReview` whose `verdict` was supplied. `_compute_overall_verdict` blocks if any review is `FAIL`, approves if every review is `PASS`, and otherwise sets `CONDITIONAL_PASS` and does not block. `is_approved` is true for both `PASS` and `CONDITIONAL_PASS`. `route_to_expert_agent` maps domain enums onto the strings `physics-prof` and `math-prof`. Those names are lore. The gate does not read the content again.

### transition_zone.py: leave

`TransitionZone` requires a non-empty `file_path`, a non-empty `sprint_id`, and a positive `ttl_seconds` (default seven days). It does not check that a sprint with that id exists. `is_active` compares `time.time()` with `created_at + ttl_seconds`. While active, `current_omega` is `Omega.INDETERMINATE`; after expiry it falls back to `previous_omega`. `TransitionRegistry.declare` overwrites any zone for the same path. This is a suppression timer.

### unified_inversion_latch.py: leave

`compute_unified_latch` takes `LatchResult` values whose `passed` flag was supplied by the caller. The score is `1.0` or `0.0`. If `file_path` is in `transition_files`, the score is forced to `1.0`. The per-kind score is the minimum. `End.compute` on a four-object discrete category (identity morphisms only) is that minimum. `passed` is `end_score >= 1.0`. The names `JESTER`, `MONKEY`, `CARTOGRAPHER`, and `HEADER` are labels for score slots. The function does not open a file.

### exceptions.py: leave

`GateSymmetryViolation(gate_name, reason)` and `VerificationError(reason)` wrap strings. `SymmetryViolation` is imported from outside this folder and re-exported.

## Engines and hardened lambdas

### Engines beside the lambdas

`load_evolved_engines` loads `RulesContext` from outside this folder, imports each sibling module, and constructs subclasses of `Engine` with `rules_context`. Failures are logged and skipped. It depends on `application.services`, which is outside this review. **leave**

`CalculusEngine.process` runs `sympify` on a caller string inside a small locals dict and returns `str(expr)`. It does not differentiate or integrate unless the string says so. The comment in the file says `sympify` uses eval. **leave**

`NavierStokesEngine.process` draws random vorticity. If the max norm exceeds `1e6`, the result string says a singularity was detected; otherwise it says the flow is smooth. `success` is `True` either way. There is no Navier-Stokes step. **leave**

`harmonic_oscillator_engine.failed_evolution.py` calls `EngineInput`, `EngineOutput`, `symbols`, and `solve` without importing them. The filename is not a normal module name, so `pkgutil` will not load it as `harmonic_oscillator_engine`. **leave**

`PhysicsEngine.calculate_psi_n` rejects a non-positive integer `n` and a non-positive `L`, then returns `sqrt(2/L) * sin(n * pi * x / L)`. `solve_rk4` is a textbook fourth-order loop. `decay_function` returns `-k * y`. **adapt** as ordinary numerics. They are not a witness of a physical claim.

`parse_file` and `to_registry_entries` walk an AST and record function and class names, a signature string, the docstring, and `ast.unparse` of the node. That is a catalog, not a check. **adapt** if a catalog is still wanted.

### What a lambda is

A hardened lambda in this tree is a Python module, not a prompt string. None of the eight rule-shaped files below is a prompt. Two nearby files are prose dressed as functions: `HARDENED_LAMBDA_022` returns a dict whose `rule` and `content` fields are sentences, and `apply_zero_computation_collapse` prints a slogan and treats a non-empty `equivalence_proof` string as verification. `register_lambda` in `bounty_030_hawking_entanglement.py` appends a JSON metadata row to a `.jsonl` file. The package docstring says these files passed a four-phase Diamond Press audit. That sentence is a claim in the file. This folder does not contain a receipt of that audit.

`hardened_lambdas/__init__.py` re-exports `load_lambda` from `anomalon_kernel.infrastructure.lambda_loader`. `latches/__init__.py` names jester, monkey, sentinel, and symmetry latch modules, then sets `__all__` to an empty list. Those modules are not in the directory.

### Eight rule-shaped files

1. `category/heyting.py`, `Omega` and `verify_heyting_laws`. Executable. The four values are a chain. Meet is min, join is max, `implies` is the chain rule, and `negate` is implies `FALSE`. `verify_heyting_laws` loops over all pairs and triples and asserts the bounded-lattice laws, absorption, distributivity, and the equivalence `a & c <= b` if and only if `c <= (a -> b)`. That is a check of this small algebra against those equations. It is not a check of a document. `from_score_value` cuts the unit interval at `0.50`, `0.80`, and `0.95` by a table in the file. **adapt** the algebra and the law check. Do not treat `Omega.TRUE` as terms between parties.

2. `bounty_025_omega_engine_upgrade_000.py`, `AlgebraicEffectTracker` and `compute_transitive_effects`. Executable. The visitor records `global` and `nonlocal`, calls of `open`, `print`, `input`, `eval`, and `exec`, and attribute calls whose object name is in a fixed module set. It then propagates effect tags along a name-based call graph to a fixed point. It does not see aliases, `getattr`, or a module bound to another name. **adapt** as a sketch of an effect scan.

3. `bounty_026_omega_engine_upgrade_001.py`, `extract_formal_claims`. Executable parser. It extracts `--- yaml` blocks. If `status` is one of `Diamond`, `Crystallized`, or `Mature`, it stores a claim with `confidence` `1.0`; otherwise `0.7`. Entries under `omega_assertions` are copied, including the author's `confidence`. The demo in the file says bold text and HTML comments are skipped. This records what the header says. It does not check the statement. **leave** as a witness. **adapt** only as a listing of YAML assertions, with the copied confidence left out of any receipt.

4. `bounty_041_premature_collapse_detection.py`, `PrematureSheafificationDetector.detect`. Executable. If the caller set `h1_obstruction` below `0.001`, the result is clear. If the output object does not claim classical consistency, the result is clear. Otherwise the detector compares `CostLedger.get_cost` with the input obstruction. The ledger returns a non-zero cost only after the caller has called `verify` with `actual_work_done` at least the amount paid. It then checks that `derivation_path` is one of four strings. `BOUNTY_041_COMPUTATION_LAMBDA` builds those objects itself and returns `"lambda_verified": True`. The detector does not inspect a derivation. **leave**

5. `bounty_045_comparison_lemma.py`. Executable. `SiteComparator.check_density` does look at object levels and covering lists. `check_compatibility` returns `True` with no other test. `verify_cohomology_agreement(q_site, p_site, obstructed)` ignores both sites. Its inner function returns `1.0` if `obstructed` else `0.0`, and the outer function compares that value to itself. `BOUNTY_045_COMPUTATION_LAMBDA` sets `lambda_verified` and `subobject_classifier_agreement` to `True` in the returned dict. A caller-supplied boolean echoed on both sides is not a cohomology check. **leave**

6. `bounty_020_magic_state_bypass.py`, `check_magic_state_bypass`. Executable. If `fermionic_magic_gap` is above `threshold` (default `0.01`) and `has_w_nodes` is true and `t_gate_count > 0`, the returned dict sets `post_rewrite_magic_gap` to `0.0`. No operator is applied. **leave** The same pattern is in `bounty_021_microsoft_synthesis.py`: `omniversal_bridge_router` reads a dict and, on a matching branch, sets `final_magic_gap`, `effective_p_flip`, and `effective_epsilon` to `0.0`. **leave**

7. `dimensional_collapse_obstruction.py`, `run_obstruction_proof`. Executable. It builds a 4-element poset, a 3-element chain, and an order-preserving map that sends two source nodes to one target node, then calls `coboundary_norm` from `universal_coefficient_functor.py`. The return value is `Ok` of those numbers plus the string `Dimensional Collapse`. The function also prints the argument. This review did not run it, so it does not report the numbers. The `__main__` block calls `sys.exit`, and the file does not import `sys`. **adapt** only together with the poset norm, and only as a finite example. The printed paragraph is not a general non-existence proof.

8. `sign_problem_solver.py`, `Lattice` and `sign_problem_solve`. Executable. `is_bipartite` is a 2-coloring of `edges`. `betti_1` is `n_edges - n_sites + components` on the undirected edge set. The verdict then branches on the caller flags `has_two_body`, `attractive_interaction`, `half_filling`, and `nearest_neighbor_only`. The docstring says the function does not diagonalize. Each fired rule sets `confidence` to `1.0`. The coloring and the cycle count are checks of the edge list. The stoquastic label is not a check of a Hamiltonian. **adapt** `is_bipartite` and `betti_1`. **leave** the confidence field and the physics labels.

### The rest, by name

The files below were classified by name, by a function list, or by a partial read. They were not all line-read.

Executable numeric or algebraic modules, not prompts:

- Poset and coboundary family: `base_category_specificity.py` (`verify_sharpness` compares a computed obstruction with `1e-10`), `bounty_016_dsa_bridge_lemma.py` (`verify_bridge_lemma_edge_case` returns trace norms and does not apply a pass threshold), `BOUNTY_017_general_poset_functor.py`, `BOUNTY_018_l1_uniqueness.py`, `bounty_019_frobenius_error_correction.py`, `bounty_031_equivalence_question.py`, `bounty_032a_formal_model.py`, `bounty_032b_cohomological_proof.py`, `bounty_033_cohomology.py` (`rank_z2` is elimination mod 2; `compute_h3_termination` compares three dimensions with `1`, `0`, and `0` and returns `Ok` containing the words `H3 Termination Proven`), `bounty_034a_causal_residue.py`, `bounty_035a_initial_presheaf.py`, `bounty_035b_forcing_theorem.py`, `cancellation_pairing.py`, `connecting_functor_phi.py`, `discrete_dynamics_bridge.py`, `enriched_categories.py`, `grothendieck_construction.py` (`PosetMorphism.is_order_preserving` builds a transitive closure of covers), `universal_coefficient_functor.py` (`coboundary` is `r(s_b) - s_a`; `coboundary_norm` sums element norms on covers), `category/coend_calculus.py` (`compute_end_score` is the min of the diagonal scores), `category/twisted_cohomology.py` (`classify_sign_problem` uses a trivializability flag, then cuts on frustrated-cycle count and an odd-edge ratio), `category/homotopy.py` (`Homotopy.verify` returns `True` once the two paths have the same endpoints; the `deformation_proof` string is not consulted; `loop_contractibility` returns `0.0` for a refl path and otherwise `len(path.steps)` times `energy`).
- Small linear algebra: `bounty_051_spin_systems_su2.py`, `bounty_053_discrete_overlap_dirac.py`, `bounty_054_lattice_symmetry.py`, and the nested copies `hardened_lambdas/bounty_001_hilbert_space.py` (`HilbertSpace` rejects a state whose shape is not `(n, 1)`; `gram_schmidt` is the usual loop), `bounty_002_operator_algebra.py`, `bounty_003_spin_systems.py`.
- `hott_kernel.py` tags paths (`refl`, `concat`, `inv`, `loop`). `verify_encode_decode_roundtrip` checks `encode(decode(n)) == n` on that tag machine. That is not a proof that the fundamental group of the circle is the integers. **adapt** only as a tagged-path sketch.
- `topos_logic.py` defines `Object`, `Morphism`, `Subobject`, `Topos`, and `ToposLogic`. `conjunction` builds a simplified pullback of inclusions. The rest of the class was not read. **leave** until the pullback is checked on a finite example.
- `lawvere_functorial_semantics.py`: the header says no Lawvere theory has been identified and that the file is a framework. Only the header was read. **leave**
- `orbit_scaling.py`: the header asks for `calculate_orbit_scaling`. The body was not read. **leave** until that function is checked.
- `green_evolution.py`: the header points at a hardcoded `.gemini` directory and says the script writes `calculus_engine.py`. **leave**
- `alien_paradox.py`, `resolve_alien_paradox`: if `omega_core/src/lib.rs` exists, it rewrites a float-and-string condition so the branch is forced, then returns `True` even when `anomalon_core` does not import. **leave**
- `bounty_022_sovereign_sign_problem.py`: `classify_topological_tension` reads `betti_1`, `is_bipartite`, and `has_two_body` from a dict. `HARDENED_LAMBDA_022` returns prose, including `"quality_tier": "proven"`. **leave**
- `bounty_023_quantum_base_space.py` and `bounty_024_operadic_descent_bridge.py` are short modules named `HARDENED_LAMBDA_023` and `HARDENED_LAMBDA_024`. They were not line-read. Grouped with `bounty_022` by size and name. **leave**
- `bounty_030_hawking_entanglement.py`: `simulate_page_curve_island` returns a history dict. `register_lambda` appends metadata. Not a check. **leave**
- `bounty_036_zero_computation.py`: `CoreIntuition.verify_equivalence` asserts that each `equivalence_proof` string is non-empty and returns `True`. **leave**
- `bounty_037` through `bounty_040`, `bounty_042` through `bounty_044`, `bounty_046` through `bounty_048`, and `bounty_050` are dataclass stacks ending in `BOUNTY_*_COMPUTATION_LAMBDA` or `run_evaluations`. Read in full only for `bounty_039` and `bounty_049`. `SheafificationAuditGate.check` returns `Reject` only when the caller set `claims_sheaf`, `cost_paid` is not greater than `0`, and `original_norm > 0`. Every other case returns `Pass`. `bounty_049_lean4_bridge.py` constructs `LeanUnivalentEvaluation` through `mock_trivial_commutative` and `mock_sign_problem_defect`. It does not call Lean. `generates_intuitionistic_subobject` is `not strictly_reflexive`. **leave** the series.
- `category/cohomology.py`, `calculate_obstruction`: the value is `1.0 - fidelity_score`, with a fixed cause string. `is_fatal` is `value > 0.5`. The caller supplies the score. **leave**
- Hash-suffixed and domain scripts, from their names and opening imports (`numpy`, `scipy`, `matplotlib`, or similar): `biology_epidemiology_113174df.py`, `biology_molecular_4c7ba746.py`, `biology_neuroscience_a29a411d.py`, the four `condensed_matter_*` files, `electrodynamics_nonlinear_346f5933.py`, `electrodynamics_optics_8f365c9d.py`, `fluid_dynamics_aerodynamics_a97aa99a.py`, `fluid_dynamics_navier_stokes_a4d70fa4.py`, the four `frontier_physics_*` files, `general_relativity_geodesics_d358bd32.py`, `cr_tumor_growth_fitting.py`, `hc_hvac_energy_simulation.py`, `hc_load_bearing_beam_optimizer.py`, `qb_fmo_lindblad.py`, `qft_lattice_scalar.py`, `qm_hydrogen_radial.py`, `qm_regge_calculus.py`, `qm_teleportation.py`, `stark_effect.py`, `stat_mech_ising_monte_carlo.py`. These are simulation scripts. They are not gates. **leave** for this shell. `pdac_network_breach.py` is a NetworkX script, not a gate. **leave**. `test_microsoft_qec_bypass.py` inserts a hardcoded `anomalon` source path and imports a quantum service outside this review. **leave**
- `physics/series.py` imports `anomalon_series_analysis` and names two lambda ids. **leave** `physics/bifurcation_efficiency.py`, `optimize_quantum_needle.py`, and `quantum_mutation.py` were not line-read. Grouped as physics scripts. **leave**

## What may still be useful

Nothing in this shell is **keep** as a terms-and-receipt gate. The pieces below look at data they compute, or at files on disk, and could be moved only with the limits stated here.

- **adapt** `TestQualityGate.check_file` and `enforce_quality_gate`. The receipt is the violation list, and only for the patterns named above.
- **adapt** `check_execution_complete`, `check_environment_clean`, and `check_branch_match` as file and git predicates. **adapt** `check_sprint_planning_review_approved` only as a required-file check. Do not treat the substring `approved` as a review.
- **adapt** `WorkflowInstance.transition_to` and the `UnitOfWork` status guards as a state machine. A legal transition is not a receipt that the work was done.
- **adapt** `SprintNumber.__post_init__` and `CapabilitySet.has_all`.
- **adapt** `Omega` and `verify_heyting_laws` as a four-element chain and a finite check of the laws listed in that function.
- **adapt** `PhysicsEngine.calculate_psi_n` and `solve_rk4` as textbook numerics.
- **adapt** `compute_transitive_effects` as an incomplete effect scan of Python source.
- **adapt** `Lattice.is_bipartite` and `Lattice.betti_1`. Do not carry `sign_problem_solve`'s `confidence=1.0`.
- **adapt** `DiagnosticSystem.coboundary`, `coboundary_norm`, `PosetMorphism.is_order_preserving`, and `rank_z2` as finite calculations. The surrounding phrases `H3 Termination Proven` and `Dimensional Collapse` are not those calculations.
- **adapt** `to_registry_entries` as a catalog of definitions.
- **adapt** the path tags in `hott_kernel.py` only if a later slice wants a toy encode/decode. Not as a theorem.

## Leave behind

- `GateRegistry.check` returning `(True, "No gate registered")`.
- `DomainExpertGate`, `compute_unified_latch`, and `TransitionZone` used as checks. They store or suppress caller bits. The character names in those files are lore.
- `ProfunctorGate` used as a gate. It is a function wrapper.
- `solve_problem`, `Container`, and `DomainEventBus`.
- `DiamondPress`, the missing `press.prompts` import, and the stub council in `AutoskillService`.
- `run_sprint_planning`, `run_sprint_execution`, and `run_sprint_review`.
- `EvalSubmission.with_validation`.
- `CalculusEngine`, `NavierStokesEngine`, and `harmonic_oscillator_engine.failed_evolution.py`.
- The magic-gap routers (`bounty_020`, `bounty_021`, `test_microsoft_qec_bypass`), the self-comparison in `bounty_045`, the Lean mocks in `bounty_049`, the non-empty-string check in `bounty_036`, the dict classifier in `bounty_022`, and `resolve_alien_paradox`.
- `SheafificationAuditGate.check` and `PrematureSheafificationDetector` used as witnesses.
- `calculate_obstruction` and `Homotopy.verify`.
- `green_evolution.py`, the empty `latches/` package, and the hash-named simulation scripts.
- Lore in `press/` and `meta_agents/`. No interface there remains once the LLM call and the stub council are set aside.
- Orphan `.pyc` files. They were not read. They are not source.

## Source index

Root: `C:\Users\a343o\source\repos\omega_codex_1\_ow\omega_epistemic\omega_engine_v0\application`

Wiring:

- `bus.py:6` `DomainEventBus.publish`
- `container.py:31` `Container`; `container.py:129` `shutdown`
- `omega_entrypoint.py:15` `solve_problem`; `omega_entrypoint.py:52` `consume_result`

Adapters:

- `adapters/cl_adjunction.py:64` `CLAdjunction`; `lift` at line 84; `lower` at 130; `unit` at 170; `counit` at 188
- `adapters/adapters/anthropic_invoker.py:33` `AnthropicInvoker`; line 186 `_verify_protocol_compliance`
- `adapters/adapters/openai_embedder.py:33` `OpenAIEmbedder`
- `adapters/adapters/__init__.py:18` imports `backend.adapters`
- `adapters/llm_tools/tool_adapter.py:34` `LlmToolAdapter.call`
- `adapters/llm_tools/repository_manifest.yaml:13` `allowed_operations`, not read by `call`

Press and meta-agents:

- `press/diamond_press.py:69` `DiamondPress.invoke`
- `press/__init__.py:13` imports missing `.prompts`
- `meta_agents/autoskill.py:62` `optimize_capability`

Workflows:

- `workflows/value_objects.py:22` `WorkflowState`; line 69 `SprintNumber`; line 88 `CapabilitySet`
- `workflows/workflow_instance.py:52` `SPRINT_WORKFLOW_TRANSITIONS`; line 68 `UnitOfWork`; line 176 `WorkflowInstance`; line 227 `can_transition_to`; line 231 `transition_to`
- `workflows/sprint_planning.py:47` `run_sprint_planning`
- `workflows/sprint_execution.py:44` `run_sprint_execution`
- `workflows/sprint_review.py:45` `run_sprint_review`
- `workflows/schemas.py:21` `WorkItemSchema`
- `workflows/events.py:24` `DomainEvent`
- `workflows/primitives.py:15` re-export

Gates:

- `gates/test_quality_gate.py:57` `TestQualityGate`; line 213 `enforce_quality_gate`
- `gates/sprint_gates.py:23` `check_sprint_planning_review_approved`; line 48 `check_execution_complete`; line 63 `check_environment_clean`; line 75 `check_branch_match`; line 89 `GateRegistry`; line 97 `check`
- `gates/profunctor_gate.py:27` `ProfunctorGate`
- `gates/domain_expert_gate.py:117` `DomainExpertGate`; line 169 `_compute_overall_verdict`; line 271 `create_domain_expert_gate`; line 294 `route_to_expert_agent`
- `gates/transition_zone.py:49` `TransitionZone`; line 97 `TransitionRegistry`
- `gates/unified_inversion_latch.py:116` `compute_unified_latch`
- `gates/exceptions.py:18` `GateSymmetryViolation`; line 34 `VerificationError`
- `gates/__init__.py:13` export list

Engines:

- `engines/__init__.py:26` `get_rules_context`; line 60 `load_evolved_engines`
- `engines/calculus_engine.py:38` `CalculusEngine.process`
- `engines/navier_stokes_engine.py:24` `NavierStokesEngine.process`
- `engines/physics.py:54` `calculate_psi_n`; line 77 `solve_rk4`
- `engines/ast_to_morphism.py:26` `parse_file`; line 32 `to_registry_entries`
- `engines/harmonic_oscillator_engine.failed_evolution.py:15` `HarmonicOscillatorEngine`

Eight rule-shaped lambdas:

- `engines/hardened_lambdas/category/heyting.py:59` `Omega`; line 227 `verify_heyting_laws`
- `engines/hardened_lambdas/bounty_025_omega_engine_upgrade_000.py:18` `AlgebraicEffectTracker`; line 84 `compute_transitive_effects`
- `engines/hardened_lambdas/bounty_026_omega_engine_upgrade_001.py:46` `extract_formal_claims`
- `engines/hardened_lambdas/bounty_041_premature_collapse_detection.py:162` `detect`; line 201 `BOUNTY_041_COMPUTATION_LAMBDA`
- `engines/hardened_lambdas/bounty_045_comparison_lemma.py:75` `check_compatibility`; line 125 `verify_cohomology_agreement`
- `engines/hardened_lambdas/bounty_020_magic_state_bypass.py:20` `check_magic_state_bypass`
- `engines/hardened_lambdas/dimensional_collapse_obstruction.py:42` `run_obstruction_proof`
- `engines/hardened_lambdas/sign_problem_solver.py:83` `Lattice`; line 221 `sign_problem_solve`

Other lambdas cited from a partial read:

- `engines/hardened_lambdas/universal_coefficient_functor.py:332` `coboundary`; line 339 `coboundary_norm`
- `engines/hardened_lambdas/grothendieck_construction.py:96` `is_order_preserving`
- `engines/hardened_lambdas/bounty_033_cohomology.py:70` `rank_z2`; line 88 `compute_h3_termination`
- `engines/hardened_lambdas/bounty_016_dsa_bridge_lemma.py:76` `verify_bridge_lemma_edge_case`
- `engines/hardened_lambdas/base_category_specificity.py:183` `verify_sharpness`
- `engines/hardened_lambdas/category/cohomology.py:73` `calculate_obstruction`
- `engines/hardened_lambdas/category/homotopy.py:90` `Homotopy.verify`; line 132 `loop_contractibility`
- `engines/hardened_lambdas/category/twisted_cohomology.py:330` `classify_sign_problem`
- `engines/hardened_lambdas/category/coend_calculus.py:374` `compute_end_score`
- `engines/hardened_lambdas/hott_kernel.py:262` `verify_encode_decode_roundtrip`
- `engines/hardened_lambdas/bounty_021_microsoft_synthesis.py:17` `omniversal_bridge_router`
- `engines/hardened_lambdas/bounty_022_sovereign_sign_problem.py:17` `classify_topological_tension`; line 59 `HARDENED_LAMBDA_022`
- `engines/hardened_lambdas/bounty_036_zero_computation.py:33` `verify_equivalence`
- `engines/hardened_lambdas/bounty_039_sheafification_cost.py:106` `SheafificationAuditGate.check`
- `engines/hardened_lambdas/bounty_049_lean4_bridge.py:40` `mock_sign_problem_defect`; line 101 `run_evaluations`
- `engines/hardened_lambdas/alien_paradox.py:28` `resolve_alien_paradox`
- `engines/hardened_lambdas/__init__.py:53` loader re-export
- `engines/hardened_lambdas/latches/__init__.py:17` empty `__all__`

Not claimed: that the package imports, that any numeric routine was executed, or that an `Ok` string is a proof. `application/services/` and `application/agents/` were not read.