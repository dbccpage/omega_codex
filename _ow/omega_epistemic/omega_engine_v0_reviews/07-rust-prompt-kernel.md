# Rust prompt kernel

Reviewed only. No source file was changed. Cargo was not run. This note does not claim the crate compiles.

No `todo!` and no `unimplemented!` appear under `prompt\`, `arrows\`, `functors\`, `types\`, `governance_checker\`, `meta9_rules\`, `meta10_axioms\`, `anomalon_series_analysis\`, or `bin\`. One comment marks `EvolutionStrategy::Crossover` as TODO. `U::lift` says it returns a stub IR.

## What the pipeline is

`prompt` is an in-memory rewrite loop over prompt records. The LLM call is not in this tree. Nothing in non-test prompt code builds a `TrapAlert` from text. `TrapAlert {` occurs only in tests. The sieve decides on fields the caller already filled.

The diagram in `prompt/mod.rs` (lines 41-53) does not match the methods. There is no `EpistemicSieve::validate`, no `Curator::verdict`, no `FitnessVector::score`, and no `PromptForge::evolve_morphisms`. `ForgeAction::Graduate` is returned. `PromptForge` does not insert the morphism into `LambdaRegistry`. `PromptForge::new` calls `registry.load_all` and discards the error (`forge.rs:179`).

The live Rust order is:

1. `PromptMorphism::seed` stores domain, solution shape, a 5-round `RoundProtocol`, every `TrapDetector`, and optional `canonical_content`.
2. `PromptForge::select_morphism` keeps a candidate when the domain matches, `ConvergenceState.converged` is false, `FitnessVector::is_alive` is true, and `violates_anti_morphism_constraints` is false. Rank is `pareto_cmp`, with `composite_score` only when neither vector dominates.
3. `prepare_quip_measurement` then `render_prompt` can sample a fragment string. Sampling uses `rand`.
4. The caller supplies `MorphismOutcome` and, for the sieve, `RoundResult`.
5. `EpistemicSieve::record_round` stores the round, may call `attempt_sign_resolution_default`, and runs `DecoherenceDetector::check`.
6. `EpistemicSieve::verdict` returns `Constructed`, `Plausible`, `Falsified`, `SignObstruction`, `SovereignMirror`, or `GreenSchwarzCancellation`.
7. `PromptForge::observe_outcome` writes the outcome into `PromptGenealogy` (a `HashMap` only), updates fitness, backpropagates MCTS reward `sbe_score * 0.6 + purity * 0.4`, runs `Curator::judge`, and returns `ForgeAction`. It does not call `evolve`.
8. A caller that passes the returned constraints into `PromptForge::evolve` clones the parent through `PromptMorphism::evolve` and appends `active_antibodies`. `select_morphism` can later drop a candidate whose recent alerts repeat a stored FSP trap label.

`PyPromptForge::observe_outcome` returns that action as JSON. `PyPromptForge::evolve` and `PyPromptMorphism::evolve` both call `evolve` with an empty constraint list (`py_bridge.rs:116` and `py_bridge.rs:511`). The Python wrapper therefore drops the child constraints the Rust action just computed. System-wide `anti_morphisms` inserted inside `observe_outcome` still remain.

`lib.rs` declares `prompt`, `arrows`, `functors`, `types`, `meta9_rules`, `meta10_axioms`, and `anomalon_series_analysis`. `scan` (`lib.rs:144`) is a different path: `U::lift`, then `check_magic_numbers`. It does not run the forge. The bus step is a tracing event. The comment says dispatch can be added later.

`PromptGenealogy` comments name JSONL files under `.intelligence/`. The type stores a `PathBuf` and a `HashMap`. There is no save or load method.
## Mechanisms with a check

A check here is a stated rule applied to a record. That is an operational gate. It is not a structural obstruction of the candidate, and it is not a performed witness, unless the record was filled by a separate check and that check is what the receipt cites. Comments that call a gate fatal or a proof are not checks.

### Record, then block

`PromptForge::select_morphism` (`forge.rs:212`). Domain, not frozen, alive, and not blocked. Rank by `FitnessVector::pareto_cmp`.

`PromptForge::violates_anti_morphism_constraints` (`forge.rs:296`). Returns true when recent genealogy alerts contain one of eight FSP `TrapDetector` variants (`FixedNodeApproximation`, `ConstrainedPathMonteCarlo`, `ClassicalSignAnsatz`, `SignSmoothingRegression`, `CanonicalMCRegression`, `ExactDiagSaturationRegression`, `TopologicalBerryPhaseOmission`, `QuantumInterferenceErased`), or the morphism's own antibody list contains that detector and `immune_strength > 0.5`. The same trap on an `active_antibodies` signature blocks when `frequency > 0.5`. `morphism_uses_forbidden_topology` (`forge.rs:388`) blocks on substrings of `meta.name` or `canonical_content` ("smooth" and "sign", "trivial" and "bundle", "simply connected", "chern = 0", and similar). `morphism_satisfies_invariant` (`forge.rs:447`) returns true only if some `mandatory_outputs` string contains the invariant name. A missing substring blocks. `round_protocol_override` blocks when the stored outcome count reaches that limit.

`PromptForge::observe_outcome` (`forge.rs:605`). Records first. On `Reject`, after two consecutive rejections, `TrapSignature::extract` on the last three outcomes and `AntiMorphismConstraint::synthesize` supply the `Evolve` constraints. FSP alerts also call `HamiltonianAntibodyEngine::diagnose_from_alerts` with `h1_dim = None` and `frustrated_cycles = None` (`forge.rs:890`), then `synthesize_batch`, and insert the `AntiMorphism` into `self.anti_morphisms`. A later `select_morphism` can exclude a candidate that still carries that trap label. The match is the label or a substring, not a recomputation of the failed candidate.

`PromptForge::anti_morphism_constraint_prompt_text` (`forge.rs:997`) turns stored forbids into lines a caller can paste. It does not reject text by itself.

`Curator::judge` (`curator.rs:249`), the part before the synthetic graph. Severe alerts with `severity >= 0.8` above `max_severe_alerts` (default 0) reject at once, except `SignSmoothingRegression`, `ClassicalSignAnsatz`, and `QuantumInterferenceErased`. The verdict must be `Constructed`. `sbe_score` must be at least `sbe_threshold` (default 0.6). `fitness.is_alive` must hold. `death_threshold` is 3 consecutive rejects. `promote_to_registry` is true when `epistemic_value > 0.5`, `quality > 0.5`, and `conceptual_loop_count == 0`. The cohomological branch above those gates is not this check. See sketches.

`TrapSignature::extract` (`trace.rs:579`) counts detectors across outcomes. `AntiMorphismConstraint::synthesize` (`trace.rs:647`) maps the dominant detector to mandatory-output strings, a `forbidden_topology` tag, or an `AffineResourceCost`. The `_` arm leaves the other detectors unchanged. The strings are not compared to later output except by the substring rules above.

### Sieve thresholds

`EpistemicSieve::must_terminate` (`sieve.rs:992`). Empty history does not terminate. Any alert with `severity >= 0.9` does. `InvariantPreservationConstraint::has_violation` does. A decoherence alert with `severity >= 0.9` does. Sterility waits for two rounds: every round has `new_invariant_structures == 0`, or no `testable_proposals`, or purity in `(0, 0.3)` after round 1. Those sterility clauses are skipped when `sign_tracker.swap_flips() >= 2`, when `has_cancellation_pattern` is true, or when the last `ManifoldAssessment::is_novelty_candidate` is true. `detect_conceptual_loop` and `ManifoldAssessment::has_limit_violation` also terminate.

`EpistemicSieve::detect_conceptual_loop` (`sieve.rs:1087`). Needs three rounds and two edit distances. True when the last distance is smaller than the previous and below 0.1, the last two rounds add no invariants and no tests, SBE did not rise by more than 0.05 across three scores, and the sign trace has no cancellation pattern.

`EpistemicSieve::verdict` (`sieve.rs:1159`). Order on the terminate path: invariant violation, severe decoherence, failed limiting case, then a primary trap of `GravitationalAnomaly` mapped to `GreenSchwarzCancellation`, then sign-obstruction routing, else `Falsified` with the fixed reason "Epistemic Termination: Insufficient grounding for further reliable reasoning." If not terminating, purity in `(0, 0.3)` is `Falsified` unless a sign bypass holds. `Constructed` requires total `new_invariant_structures > 0` and at least one test string. If a constraint's `minimum_resource_burn.computation_cycles` exceeds the sum of `resources_burned`, the verdict is `Plausible` instead. Confidence is `Conditional` or `Low` when `assumed_count > 0` or `PhaseContext::is_incomplete`. Decoherence alerts or an incomplete novelty anchor demote `High` to `Medium`. `High` otherwise needs `manifold_confidence > 0.7` and more than two tests.
`DecoherenceDetector::check` (`sieve.rs:605`). A purity rise above 0.3, or an entropy drop above 0.5 bits, without new invariants or tests. `record_round` calls this. `check_hypothesis_coherence` (`sieve.rs:659`) flags a coherence drop above 0.35 without evidence. Only tests call it.

`RoundResult.text` is stored (`sieve.rs:698`) and not read by `verdict`. `new_invariant_structures`, `alerts`, `limiting_cases.passed`, `resources_burned`, and `ConservationCheck::Violated` are caller fields. The gate is a receipt of that form, not of the prose.

`ConvergenceState::check_convergence` (`forge.rs:100`) sets `converged` when the last three edit distances are all below 0.05 and the last three SBE variances are all below 0.01. `observe_outcome` never calls `record_edit_distance` or `record_sbe_variance`. Those calls are in the forge tests. On the observe path the flag stays false unless some other caller records the series. Graduation from convergence therefore does not fire by itself. `Accept` can still return `Graduate` when `promote_to_registry` is true or the QUIP phase is `Crystallizing`.

### Scores with a stated rule

`FitnessVector::pareto_dominates` and `pareto_cmp` (`fitness.rs:109`, `fitness.rs:134`). Nine positive fields, four anti-fields. Incomparable vectors use `composite_score`.

`FitnessVector::composite_score` (`fitness.rs:180`). Weights in the function: `epistemic_value` 5, `quality` 4, `sbe_yield` 3, `genealogical_influence` 3, `morphism_productivity` 2, `pagerank_centrality` 2, `epistemic_exploration_value` 2, `phase_coherence` 2, `domain_novelty` 1, minus `trap_trigger_rate` 4, `conceptual_loop_count` capped at 5 times 2, `textbook_regression_rate` 1.5, and `epistemic_cost` 3.

`FitnessVector::is_alive` (`fitness.rs:210`). False when `epistemic_value < 0.05`, or `trap_trigger_rate > quality`, or `conceptual_loop_count >= 3`. If `phase_coherence < 0` it returns true first. `update` sets `phase_coherence` by EMA from fidelity, so ordinary fidelity in `[0, 1]` never takes that bypass.

`FitnessVector::update` (`fitness.rs:228`). EMA with alpha 0.3. `trap_trigger_rate` uses `alerts / (alerts + 1)`, not alerts per round.

`MorphismOutcome::to_fitness_observation` (`genealogy.rs:73`) turns a verdict into `epistemic_value_estimate`: `Constructed` High 0.9, Medium 0.6, Low 0.3, Conditional 0.4, `SovereignMirror` 0.9, `GreenSchwarzCancellation` 0.7, `Plausible` 0.2, `Falsified` 0.0, `SignObstruction` 0.0. That float is not a separate measurement.

`MCTSNode::ucb1` (`mcts.rs:118`). Unvisited nodes score as infinity. Otherwise `total_reward / visit_count + exploration_constant * sqrt(ln(parent_visits) / visit_count) + 0.5 * (sign_detections / visit_count)`. `MCTSTree::new` sets `exploration_constant` to `sqrt(2)` (`mcts.rs:181`) and builds four roots: `Standard`, `ConstraintInjection`, `OrthonormalRotation`, `Refinement`. `select` descends by UCB1. `best_strategy` uses mean reward only. `MCTSForgeState::select_strategy` stores the node id. `record_outcome` backpropagates only if that id is pending. `observe_outcome` uses this on `Reject` and records the reward above. It never calls `MCTSTree::expand`. `expand` is referenced from `mcts.rs` tests only. The live search is a choice among those four roots.

`EntropyTracker::detect_phase` (`quip.rs:745`). Last absolute entropy step above 0.5 is `Disrupted`. At least four recent deltas with at least three sign changes is `SignOscillating`. Five-point variance below 0.05 is a plateau: `Crystallizing` if the end is below the start, else `Exploring`. Three negative deltas in a row are `Crystallizing`. The forge treats `Crystallizing` plus `Accept` as `Graduate`, and `SignOscillating` as `OrthonormalRotation`.

### Shape rules that can be checked

`meta10_axioms::assert_signature_shape` (`meta10_axioms/lib.rs:130`). Empty id, `tier < 1`, or no outputs is `ShapeError`. `LawRef.name` is not checked. A law is a string.

`meta10_axioms::assert_intent_dual_header` (`meta10_axioms/lib.rs:143`). Both `analyst_header` and `sovereign_header` must be non-empty after trim.

`meta9_rules::validate_rule_004` (`meta9_rules/lib.rs:50`). After the shape check, `embodiment.mode` must equal `tier_to_mode[tier]`. A missing policy is `WARN`. A mismatch is `ERROR`.

`meta9_rules::validate_rule_009` (`meta9_rules/lib.rs:96`). A dual-header failure is `ERROR`. `validate_signature` calls rule 004 only, not rule 009.

`governance_checker` `main` (`governance_checker/main.rs:187`) loads a signature JSONL and an adjacency JSON, runs `validate_signature`, `check_adjacency`, and `check_tier_monotonicity`, and writes a JSON report. It returns `Ok` even when the report contains `ERROR`. `check_adjacency` (`main.rs:84`) flags an unknown node, an unknown edge, and a self-loop (`WARN`). `check_tier_monotonicity` (`main.rs:125`) warns when an edge goes from a higher tier to a lower tier. The bin imports `anomalon_core::`.

`arrows::omega006::check_magic_numbers` (`arrows/omega006.rs:14`) walks an `IR`. An integer or float literal whose text is not `"0"`, `"1"`, `"-1"`, `"0.0"`, or `"1.0"` becomes a `Violation` with `rule_id` `"Omega006"`. `Ctx.common_constants` and `Ctx.threshold` are not read. The walk is a real check of the IR it is given. `lib.rs::scan` does not give it a parse of the file.

`ViolationPresheaf::compute_coboundary_norm` (`code_presheaf.rs:101`) sums, over import edges, the absolute difference of defect counts. `restriction_map` ignores `_weight` and copies counts. Nothing in the sieve or the forge calls it.
`anomalon_series_analysis::lambda_001_power_series` (`anomalon_series_analysis/lib.rs:49`) requires at least two coefficients and returns the mean of `|a_n / a_{n+1}|` over nonzero successors. That is an average of ratios, not a limit. `lambda_002_integral_test` (`lib.rs:92`) fails if any term increases, otherwise returns a trapezoid sum. The loop is `0..terms.len() - 1` with no empty-input guard, so an empty `Vec` underflows `usize`. Neither function is on the prompt path.

`bin/run_conformal.rs` states a Myrheim-Meyer fraction `mm_fraction_theory` (`run_conformal.rs:145`): `Gamma(d+1) * Gamma(d/2) / (4 * Gamma(3d/2))`, inverts it by binary search, and in `conformal_volume_check` (`run_conformal.rs:564`) averages interval size over `longest_chain^dimension`. The ratio is called geometric when it lies in `[0.2, 5.0]`. That is a causal-set numeric check. It does not score prompts.

### Predicates on a filled form

These read tags the caller set. They do not derive the physics they name.

`InvariantPreservationConstraint::has_violation`, `all_proven`, `assumed_count` (`physics.rs:492-519`) read `ConservationCheck`: `Analytical`, `Numerical`, `Assumed`, `Violated`, `Unchecked`.

`PhaseContext::is_incomplete` (`physics.rs:649`) is true when coupling or lattice size is `Unspecified`, the Hamiltonian family is empty, or nodal structure is `Unspecified`.

`BaselineNoveltyAnchor::is_complete` (`physics.rs:688`) requires a non-empty baseline method, a non-empty claimed addition, and `is_falsifiable`.

`ManifoldAssessment::has_limit_violation` (`physics.rs:882`) is any limiting case with `passed == false`. `is_novelty_candidate` (`physics.rs:914`) requires out of distribution, a non-empty limiting-case list, no failed limit, and `confidence > 0.7`.

`PhysicsDomain::in_manifold` (`physics.rs:359`) is false for `Unknown` and for every `QuantumGravity`, and true otherwise (`Hybrid` only if every part is). `EpistemicSieve::new` sets `manifold_confidence` to 0.8 or 0.2 from that flag. It is not a distance to a solution set.

## Sketches and stubs

Prompt-scoring sketches name a failure or a formula and do not inspect the candidate.

`TrapDetector` and `severity_weight` (`sieve.rs:54-311`). Thirty-two names and hand-set weights, from `ConceptualAttractorLoop` at 1.0 down to `HiddenBoundaryCondition` at 0.4, with several later names also set to 1.0 or 0.95. No non-test function scans text for them.

`t_duality_invariant` (`sieve.rs:754`) parses `euler=` and `betti=` from a string. `momentum_spectrum` and `winding_spectrum` are fixed at `[1.0, 2.0]`, so the spectra sums in `check_t_duality_equivalence` always agree. It does not compute Betti numbers.

`detect_gravitational_anomaly` (`sieve.rs:1517`) compares `ProblemVector.constraints` with `GeneratedCode.variables`. `apply_constraint` decrements `variables` when `ConstraintType::ProjectOut`. That is an integer difference, not an anomaly computation.

`Curator::extract_interaction_graph` (`curator.rs:458`). No sign alerts yields `(0, empty)`. Otherwise `n_patches = max(4, 3 * alert_count)` and edges are index cycles, with a cross edge when `severity >= 0.7`. `analyze_cohomology` classifies that graph. `MAGIC_GAP_THRESHOLD` is 0.3 (`curator.rs:66`). `TopologicallyIrreducible` then returns four fixed approach strings (tensor networks, Lefschetz, complex Langevin, reformulation). The H^1 label is not the cohomology of the candidate.

`sign_resolution::attempt_sign_resolution_default` (`sign_resolution.rs:268`). If the sign trace reports a cancellation pattern, it deforms the fixed action `z^2/2 + i*coupling*z^4/4`. `record_round` calls it with coupling 1.0 (`sieve.rs:961`). `attempt_sign_resolution` returns `not_triggered` when there is no cancellation pattern, otherwise calls `lefschetz_deform`. That function lives in `engines/lefschetz_thimble.rs`, which this review does not assess. The numeric result, if the engine runs, is a result about that fixed action. `apply_to_manifold_assessment` adds at most 0.2 to `assessment.fidelity` and does not set `in_distribution`.

`HamiltonianAntibodyEngine::diagnose_from_alerts` (`hamiltonian_antibody.rs:158`). With the `None` cycle data the forge passes, fixed-node and sign-smoothing arms emit nothing. `ClassicalSignAnsatz` and `TopologicalBerryPhaseOmission` emit `BasisIndependentObstruction { bases_tried: 1, h1_dim: 1, ... }`. `QuantumInterferenceErased` emits `LargeStabilizerEntropy { m_gap: 1.0, h1_dim: 1, threshold: 0.3 }`. `ParityPathViolation` is constructed in tests (`hamiltonian_antibody.rs:743`), not by `diagnose_from_alerts`. `synthesize` then attaches forbid-strings such as "perturbative expansion" or "basis rotation solves sign". Those strings are a constraint payload, not a measured cycle.
`CohomologicalObstruction::complexity_in_context` (`topos.rs:106`) ignores the context and returns `HeytingValue::Top`. `complexity_score` is a fixed integer per variant.

`QuipState::measure` (`quip.rs:322`) draws each fragment independently from its diagonal mass and forces at least one fragment. `render_prompt` is therefore not repeatable. `apply_verdict_evolution` discards `theta` (`quip.rs:590`, `let _ = theta`) and rescales the diagonal by `sqrt(1+boost)` and `sqrt(1-boost)`. `decoherence_channel` (`quip.rs:684`) ignores `mix_rate` and returns the identity. The comment says the mix is not a CPTP map. `apply_decoherence` does the affine mix `(1 - mix) * rho + mix * I/d`. `verdict_to_unitary` on `Superposition` calls `decoherence_channel`, so that arm is the identity. The forge's `Superposition` arm calls `apply_decoherence` instead (`forge.rs:672`).

`EpistemicTrace` and the round, hypothesis, constructor, and ensemble structs in `trace.rs` are a serde schema. The forge does not fill them. `observe_trace` (`py_bridge.rs:685`) deserializes the JSON and returns a summary string. The comment says persistence is later. Deserialization is a shape check of the JSON. It does not judge the trace.

`EvolutionStrategy::Crossover(String)` (`forge.rs:1081`) is a TODO variant. No match arm uses it.

`code_presheaf.rs` is unused by the loop. The coboundary sum is a real integer. The file's presheaf and gluing wording is not a gluing argument.

Stubs:

`functors::u::U::lift` (`functors/u.rs:17`) ignores `_source_code`. It returns `Node::Module` named `"stub"` whose body is the integer literal `"42"`.

`lib.rs::scan` composes that stub with `check_magic_numbers`. On this path every file yields the same IR, so the only literal the arrow can see is `"42"`.

`bin/categorical_z.rs` calls `anomalon_core::categorical_z::run_categorical_z_analysis`. The body is under `engines/`, which this review does not cover. The bin is a one-call driver.

`bin/run_reactor.rs` `include!`s `engines/reactor.rs` and prints a bipartite-coloring table and a Jordan-Wigner versus Marshall comparison. The metric functions are in the included engine file, not assessed here.

## What may still be useful

Keep means the type is a record or a stated rule worth retaining. Adapt means the function is usable once labels are not treated as physics or as a witness. Leave means do not carry it forward as a check.

Adapt the record-then-block path, and keep the names: `PromptForge::select_morphism`, `violates_anti_morphism_constraints`, `observe_outcome`, `evolve`, `kill`, `register_anti_morphism`, `anti_morphism_constraint_prompt_text`, `TrapSignature::extract`, `AntiMorphismConstraint::synthesize`, `AntiMorphism::new`, `AntiMorphism::boost`, `AntiMorphism::forbid`. A failed outcome is stored. After two rejects a constraint is built. A later candidate with the same FSP trap label in its recent alerts is dropped from selection. That is useful as a label block. It is not a structural obstruction until the match stops being a substring of the name or of `canonical_content`. The Python `evolve` methods must pass the constraints or this path stops at the JSON action.

Adapt the gates on a filled round record: `EpistemicSieve::must_terminate`, `detect_conceptual_loop`, `verdict`, `DecoherenceDetector::check`, and the non-graph part of `Curator::judge`. They are useful when alerts, invariant counts, resource burn, limit passes, and `ConservationCheck` are produced by a named check, and the receipt cites that check. They are not useful as a reading of `RoundResult.text`.

Adapt the scores whose rule is written down: `FitnessVector::pareto_cmp`, `composite_score`, `is_alive`, `update`. Do not read `composite_score` or the field `epistemic_value` as knowledge. The field is an EMA of the verdict table in `to_fitness_observation`.

Adapt `MCTSNode::ucb1`, `MCTSTree::select`, `MCTSTree::best_strategy`, `MCTSForgeState::select_strategy`, and `record_outcome` as a four-way strategy pick. The selection rule and the reward are stated. Do not describe it as a search of constraint space until `expand` is called with the constraints that were applied.

Adapt `EntropyTracker::detect_phase` and the diagonal reweight in `apply_verdict_evolution` and `apply_verdict_penalization` if the fragments are the actual prompt pieces from `fragment_basis_from_morphism`. Do not use `QuipState::measure` as a score.

Keep as the operational form, and adapt only the predicates: `PromptMorphism`, `RoundProtocol`, `PhysicsDomain`, `SolutionShape`, `PhysicalInvariant`, `ConservationCheck`, `InvariantPreservationConstraint`, `PhaseContext`, `BaselineNoveltyAnchor`, `ManifoldAssessment`, `LimitingCaseResult`, `MorphismOutcome`, `PromptLineage`, `ForgeAction`, `EvolutionStrategy` except `Crossover`. The predicates `in_manifold`, `has_violation`, `is_incomplete`, `is_complete`, `is_novelty_candidate`, and `has_limit_violation` check the form. `default_invariants` is a name list per domain.

Adapt the shape rules: `assert_signature_shape`, `assert_intent_dual_header`, `validate_rule_004`, `validate_rule_009`, `check_adjacency`, `check_tier_monotonicity`. They state a rule a caller can fail. `LawRef` is not such a rule. If the checker is a gate, `main` should not return success when the report contains `ERROR`.

Adapt `arrows::kit::{arr, compose, tell}` and `check_magic_numbers` once the `IR` is a parse of the file. Keep `types::ir::{Node, IR, LiteralKind}` as the value that walk expects. Leave `U::lift`.

Adapt `ViolationPresheaf::compute_coboundary_norm` only if the counts are real rule hits. Adapt `lambda_001_power_series` as a mean of ratios, with the limit claim dropped. Adapt `mm_fraction_theory` and `conformal_volume_check` only if a causal-set check is in scope. They are not prompt machinery.

`ConvergenceState::check_convergence` is a stated fixed-point rule. It is useful only if something records edit distance and SBE variance. The observe path does not.

`HilbertBridge::measure` (`sieve.rs:503`) copies `CognitiveState` scalars into a log and sets `post_entropy` to 0.0. Keep it as a log of a measurement some other code performed. It does not measure the prompt.
## Leave behind

Leave the module comment that the loop closes through `LambdaRegistry::graduate`. `Graduate` is an enum variant. The registry load error is discarded. Genealogy is not written.

Leave `TrapDetector` as a detector. It is a label list. `severity_weight` is a prior, not evidence from a candidate.

Leave `Curator::extract_interaction_graph`, `SignProblemClass` built from that graph, and the four suggested-approach strings.

Leave `attempt_sign_resolution_default` as a witness of the candidate. The action is fixed. A mitigation string that cites that run is not a receipt for the prompt.

Leave `GeometricFailureMode` values filled with constants when no cycle data is passed, and leave `ParityPathViolation` until some non-test caller constructs a path.

Leave `t_duality_invariant`, `SovereignMirror`, `detect_gravitational_anomaly`, and `GreenSchwarzCancellation` as physics. The spectra are constants. The anomaly is an integer difference of two caller counts.

Leave `CohomologicalObstruction::complexity_in_context`. It does not read the context. Keep the enum only as a tag stored on a constraint.

Leave `QuipState::measure`, `decoherence_channel`, `verdict_to_unitary` for the `Superposition` arm, and `FragmentImportance` as a check that a fragment mattered. The importance cutoffs are 0.1 and 0.05 on an entropy delta (`quip.rs:832`). Ablation drops a row and column and renormalizes. That is not a witness that the fragment was used in an answer.

Leave `EvolutionStrategy::Crossover`.

Leave `U::lift` and the current `scan` result. The arrow never sees the file.

Leave `EpistemicTrace` constructor, ensemble, and fingerprint fields as evidence. `observe_trace` accepts any JSON of that shape and does not store it.

Leave `LawRef`, the `CognitionMode` names by themselves, and comments that say a rule is fatal, non-negotiable, or a proof. The executable rules are the shape and adjacency checks above.

Leave `bin/categorical_z.rs` and `bin/run_reactor.rs` as prompt-kernel material. Their behavior is in `engines/`, which this review did not read.

Leave `PyPromptMorphism::evolve` and `PyPromptForge::evolve` until they pass constraints. Leave `code_presheaf`'s sheaf claim. The unused weight is a stub argument.

Formal distinction, structural obstruction, operational specification, and performed witnessing stay separate in this tree. The operational specification is the round form, the fitness weights, the sieve thresholds, and the meta9 shape rules. The obstruction types are names, a caller-built or synthetic graph, or a fixed quartic. The performed numeric work inside this scope is the magic-number walk on whatever `IR` it is given, the adjacency and header checks, the coboundary sum, the ratio average, and the causal-set estimator in `run_conformal.rs`. None of those witness a prompt. The antibody path is a record of labels. That record can still stop a later candidate that repeats the label.

## Source index

Marks name the function or type. Class is real pipeline, prompt-scoring sketch, or stub.

`prompt/mod.rs`. Real pipeline wiring. Adapt the module list. Leave the comment loop that names `validate`, `verdict`, `score`, `evolve_morphisms`, and `LambdaRegistry::graduate`.

`prompt/morphism.rs`. Real pipeline record. Adapt `PromptMorphism::seed` and `PromptMorphism::evolve`. Keep `RoundProtocol`, `Round`, `RoundPhase`, `EpistemicPriority`, `IntentClassification`. `SkillMorphism` is a struct with no methods.

`prompt/sieve.rs`. Real pipeline for the decision, sketch for detection. Adapt `EpistemicSieve::record_round`, `must_terminate`, `detect_conceptual_loop`, `verdict`, `DecoherenceDetector::check`. Keep `TrapAlert`, `EpistemicVerdict`, `EpistemicConfidence`, `RoundResult`, `HilbertBridge` as the receipt form. Leave `TrapDetector::severity_weight` as a detector, `t_duality_invariant`, `check_t_duality_equivalence`, `detect_gravitational_anomaly`, `ProblemVector`, `GeneratedCode`. `check_hypothesis_coherence` is test-only.

`prompt/genealogy.rs`. Real in-memory record. Adapt `PromptGenealogy::record_outcome`, `get_recent_outcomes`, `compute_pagerank`, `ranked_by_fitness`, `MorphismOutcome::to_fitness_observation`. Leave the JSONL claim. There is no write function. `store_path` is only handed to `LambdaRegistry::load_all`.

`prompt/fitness.rs`. Real scoring. Adapt `FitnessVector::pareto_cmp`, `composite_score`, `is_alive`, `update`. Keep `FitnessObservation`.

`prompt/forge.rs`. Real pipeline. Adapt `PromptForge::select_morphism`, `observe_outcome`, `evolve`, `kill`, `violates_anti_morphism_constraints`, `synthesize_fsp_antibody`, `anti_morphism_constraint_prompt_text`, `ConvergenceState::check_convergence`. Leave `ForgeAction::Graduate` as a registry write, and `EvolutionStrategy::Crossover`. `prepare_quip_measurement` and `render_prompt` are pipeline steps whose sample is random.

`prompt/curator.rs`. Mixed. Adapt `Curator::judge` for the SBE, severe-alert, and death thresholds. Leave `extract_interaction_graph` and any `TopologicallyIrreducible` or `Superposition` result that depends on it. `CoendObstructionResult::from_coend` is a threshold on a supplied `CoendObstruction`. Adapt it only when that value is not the synthetic graph.

`prompt/immune.rs`. Real record used by the forge. Keep `AntiMorphism` and `EscapeStrategy`.

`prompt/trace.rs`. Mixed. Adapt `TrapSignature::extract` and `AntiMorphismConstraint::synthesize`. Keep `AntiMorphismConstraint` and `ConstraintType` as the constraint record. Leave `EpistemicTrace`, `PhaseLog`, `EnsembleDynamics`, `ConstructorTask`, `ExactThermodynamicBoundary`, `TraceFingerprint` as an unchecked schema.

`prompt/physics.rs`. Operational specification. Keep `PhysicsDomain`, `PhysicalInvariant`, `ConservedQuantity`, `SymmetryGroup`, `ScaleRegime`, `SolutionShape`, `TestCase`, `ConservationCheck`, `InvariantPreservationConstraint`, `PhaseContext`, `BaselineNoveltyAnchor`, `ManifoldAssessment`, `LimitingCaseResult`. Adapt `in_manifold`, `has_violation`, `is_incomplete`, `is_complete`, `is_novelty_candidate`, `has_limit_violation`. They do not derive the quantities they name.
`prompt/topos.rs`. Sketch. Keep `CohomologicalObstruction` and `AffineResourceCost` as tags. Leave `complexity_in_context`. `complexity_score` is a fixed table.

`prompt/mcts.rs`. Real selection rule. Expansion is unused by the forge. Adapt `MCTSNode::ucb1`, `MCTSTree::select`, `MCTSTree::best_strategy`, `MCTSForgeState::select_strategy`, `record_outcome`. Leave `MCTSTree::expand` and `MCTSForgeState::expand` until the forge calls them.

`prompt/quip.rs`. Sketch with real matrix updates. Adapt `EntropyTracker::detect_phase`, `apply_verdict_evolution`, `apply_verdict_penalization`, `fragment_basis_from_morphism` as a fragment list. Leave `QuipState::measure`, `decoherence_channel`, and the identity arm of `verdict_to_unitary`. `ablation_study` is a row-column drop, not a check of prompt use.

`prompt/hamiltonian_antibody.rs`. Sketch wired into `observe_outcome`. Leave `GeometricFailureMode` values produced with missing cycle data. Adapt `HamiltonianAntibody.constraint` only as another `AntiMorphismConstraint` payload. `synthesize_batch` deduplicates by failure-mode type.

`prompt/sign_resolution.rs`. Numeric wrapper on a fixed action. Leave `attempt_sign_resolution_default` as a witness of the candidate. `attempt_sign_resolution` is `not_triggered` or a call to `lefschetz_deform`, which this review did not assess. `SignResolutionAttempt::is_fully_resolved` and `provided_improvement` only read that result.

`prompt/code_presheaf.rs`. Small numeric sketch, not in the loop. Adapt `ViolationPresheaf::compute_coboundary_norm` if counts are real rule hits. Leave the presheaf wording and the unused weight. Keep `DefectVector` and `ModuleDependencyGraph` as plain maps.

`prompt/py_bridge.rs`. Real pipeline entry. Adapt `PyEpistemicSieve::record_round`, `PyCurator::judge`, `PyPromptForge::select_morphism`, `PyPromptForge::observe_outcome`, `score_fitness`. Leave `PyPromptMorphism::evolve` and `PyPromptForge::evolve` until they pass constraints. Leave `observe_trace` as persistence. It only deserializes and returns a string. `compute_quantum_metrics` forwards embeddings to `DensityMatrix`, which is outside `prompt/`. `list_trap_detectors` prints the label list.

`arrows/mod.rs`, `arrows/kit.rs`. Real arrow types. Adapt `arr`, `compose`, `tell`. Keep `Ctx`, `St`, `Violation`, `Arrow`.

`arrows/omega006.rs`. Real walk. Adapt `check_magic_numbers` on a parsed `IR`. Leave its use through `scan` while `U::lift` is a stub.

`functors/mod.rs`, `functors/u.rs`. Stub. Leave `U::lift`.

`types/mod.rs`, `types/ir.rs`. Keep `Node`, `LiteralKind`, `IR`. There is no parser in this directory.

`meta10_axioms/lib.rs`. Shape checks, not axioms that are enforced by name. Adapt `assert_signature_shape` and `assert_intent_dual_header`. Keep `Signature`, `Intent`, `KernelCall`, `KernelResult` as the form. Leave `LawRef` as a checked law.

`meta9_rules/lib.rs`. Real rules, two of them. Adapt `validate_rule_004`, `validate_rule_009`, `validate_signature`. `validate_signature` does not call rule 009. Keep `Issue` and `Severity`.

`governance_checker/main.rs`. Real checker. Adapt `check_adjacency`, `check_tier_monotonicity`, and the JSONL load. Leave `main` as a failing gate until a non-empty `ERROR` count changes the exit status.

`anomalon_series_analysis/lib.rs`. Small numeric functions, not the prompt loop. Adapt `lambda_001_power_series` as a mean ratio. Leave `lambda_002_integral_test` until the empty-input underflow is gone, and leave the symmetry and energy wording. Keep `HardenedLambdaResult` as a success, value, and error wrapper.

`bin/categorical_z.rs`. Stub driver. Leave. Body is in `engines/`.

`bin/run_reactor.rs`. Driver. Leave for this review. Definitions come from `include!` of `engines/reactor.rs`.

`bin/run_conformal.rs`. Real causal-set numeric driver, not a prompt scorer. Adapt `mm_fraction_theory`, `mm_fraction_to_dimension`, `conformal_volume_check` only for that separate check.

`lib.rs` lines 11-80 and `scan` at line 144. The module list is the wiring. Leave `scan` as a witness of source until `U::lift` parses it.